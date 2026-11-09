#!/usr/bin/env python3
"""Audit inherited process counters against live-thread sums on complete checked proofs."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import difflib
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROFILE = runpy.run_path(str(ROOT / "scripts/profile-ntt.py"))
GENERATOR = runpy.run_path(str(ROOT / "tests/rust/generate-prover.py"))
GATE = PROFILE["GATE"]
REVISION = GENERATOR["REVISION"]


def sha(path):
    """Identify an executable or counter source by its complete bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inherited_worker_control():
    """Count a worker created before a phase and compare inheritance with all live TIDs."""
    code = '''import sys, threading
sys.stdin.readline()
go, done, release = threading.Event(), threading.Event(), threading.Event()
def work():
    go.wait()
    value = 1
    for i in range(250000): value = (value * 1664525 + i) & 0xffffffff
    done.set()
    release.wait()
thread = threading.Thread(target=work, name="counter-worker")
thread.start()
print("ready", flush=True)
sys.stdin.readline()
go.set()
done.wait()
print("done", flush=True)
sys.stdin.readline()
release.set()
thread.join()
'''
    child = subprocess.Popen([sys.executable, "-c", code], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True)
    counter = GATE["counter"](child.pid, GATE["PERF_COUNT_HW_INSTRUCTIONS"])
    tasks = PROFILE["ThreadCounters"](child.pid)
    try:
        # The child waits before creating its worker; enable inheritance first.
        fcntl.ioctl(counter, 0x2400, 0)  # PERF_EVENT_IOC_ENABLE
        child.stdin.write("start\n"); child.stdin.flush()
        assert child.stdout.readline().strip() == "ready"
        before_tasks = tasks.snapshot()
        before = GATE["read_counter"](counter)
        child.stdin.write("go\n"); child.stdin.flush()
        assert child.stdout.readline().strip() == "done"
        after_tasks = tasks.snapshot()
        inherited = GATE["read_counter"](counter) - before
        counts = {str(t): after_tasks[t] - before_tasks[t] for t in before_tasks}
        worker = sum(v for t, v in counts.items() if int(t) != child.pid)
        assert worker > 100 * counts[str(child.pid)], counts
        assert abs(sum(counts.values()) / inherited - 1) < 0.001, (counts, inherited)
        return dict(inherited=inherited, per_thread=counts, main_tid=child.pid,
                    worker_instructions=worker, worker_started_before_phase=True)
    finally:
        child.stdin.write("release\n"); child.stdin.flush()
        child.wait()
        tasks.close()
        os.close(counter)
        if child.returncode:
            raise RuntimeError("counter worker control failed")


def instrument_pcs(source):
    """Add acknowledged tracing spans around unchanged grinding and OOD calls."""
    path = source / "crates/pcs/src/whir.rs"
    original = path.read_text()
    text, grinds = re.subn(r'(?m)^(\s*)(ps\.grind\(config\.grinding_bits\[[^\n]+;)$',
        r'\1{ let _counter_span = tracing::info_span!("Counter audit grind").entered(); \2 }', original)
    assert grinds == 3, grinds
    header = "fn send_ood(sc: &mut SumcheckProver, ps: &mut ProverState, n_vars: usize, count: usize) {"
    assert text.count(header) == 1
    text = text.replace(header, header + '\n    let _counter_span = tracing::info_span!("Counter audit OOD").entered();')
    path.write_text(text)
    changes = {str(path.relative_to(source)): "".join(difflib.unified_diff(
        original.splitlines(True), text.splitlines(True), fromfile="pinned", tofile="observed"))}
    path = source / "crates/fiat_shamir/src/lib.rs"
    original = path.read_text()
    target = "        self.absorb_nonce(F192::new(nonce, 0, 0));"
    assert original.count(target) == 1
    text = original.replace(target,
        '        eprintln!("counter_audit_nonce bits={bits} nonce={nonce}");\n' + target)
    path.write_text(text)
    changes[str(path.relative_to(source))] = "".join(difflib.unified_diff(
        original.splitlines(True), text.splitlines(True), fromfile="pinned", tofile="observed"))
    return changes


def build_grinding_reference(source, target, output, native):
    """Reproduce the component builder with explicit dependency CPU flags."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(target),
               RUSTFLAGS="-C target-cpu=native" if native else "")
    subprocess.run(["cargo", "build", "--release", "--locked", "-p", "pcs", "-p",
                    "fiat_shamir", "-j", "3"], cwd=source, env=env, check=True)
    deps = target / "release/deps"
    command = ["rustc", "--edition=2024", "-D", "warnings", "-C", "opt-level=3",
               "-C", "target-cpu=native", "-L", f"dependency={deps}"]
    for name in ["pcs", "primitives", "fiat_shamir"]:
        libraries = list(deps.glob(f"lib{name}-*.rlib"))
        assert len(libraries) == 1, libraries
        command += ["--extern", f"{name}={libraries[0]}"]
    subprocess.run([*command, str(ROOT / ".lake/packages/CompStark/tests/rust/keccak-merkle.rs"),
                    "-o", str(output)], check=True, env=env)
    probe = target / "backend.rs"
    probe.write_text('fn main() { println!("{}", primitives::hash::LANES); }\n')
    subprocess.run([*command, str(probe), "-o", str(target / "backend")], check=True, env=env)
    return int(subprocess.check_output([target / "backend"], text=True))


def main():
    """Build observed native references and collect three matched one-worker repetitions."""
    if len(sys.argv) != 3:
        raise SystemExit("usage: audit-prover-counters.py PINNED_RUST_CHECKOUT OUTPUT.json")
    os.chdir(ROOT)
    source, output = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() == REVISION
    assert not subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=source)
    os.environ["RAYON_NUM_THREADS"] = "1"
    os.environ["LEANVM_NUM_THREADS"] = "1"
    report = dict(metadata=dict(recorded_at=datetime.now(timezone.utc).isoformat(),
        revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        rust_revision=REVISION, workers=1, rayon_num_threads=1, repetitions=3, affinity_cpu=5,
        rust_flags="-C target-cpu=native on complete prover and every dependency",
        rustc=subprocess.check_output(["rustc", "--version"], text=True).strip(),
        perf=subprocess.check_output(["perf", "--version"], text=True).strip(),
        cpu=subprocess.check_output(["lscpu"], text=True),
        process_counters="inherit + enable_on_exec, installed before exec; always enabled; difference at acknowledged marks",
        cross_check="independent non-inherited instructions:u on every live TID; stable TID coverage per interval",
        phase_accounting="outermost interval per label, accumulated over levels; PCS includes its children",
        manifest=json.loads((ROOT / "lake-manifest.json").read_text()),
        sources={str(p.relative_to(ROOT)): sha(p) for p in [Path(__file__).resolve(),
            ROOT / "scripts/perf-gate", ROOT / "scripts/profile-ntt.py",
            ROOT / "tests/rust/prover-profile.rs", ROOT / "tests/rust/generate-prover.py",
            ROOT / ".lake/packages/CompStark/scripts/check-keccak-merkle-reference",
            ROOT / ".lake/packages/CompStark/tests/rust/keccak-merkle.rs"]}),
        worker_control=inherited_worker_control(), runs=[], grinding=[])
    with tempfile.TemporaryDirectory(prefix="counter-audit-", dir=ROOT / ".lake") as temporary:
        temporary = Path(temporary).resolve()
        observed = temporary / "rust"
        observed.mkdir()
        archive = temporary / "source.tar"
        with archive.open("wb") as stream:
            subprocess.run(["git", "archive", REVISION], cwd=source, stdout=stream, check=True)
        with tarfile.open(archive) as tar:
            tar.extractall(observed, filter="data")
        control, diagnostic = temporary / "control-native", temporary / "observed-native"
        GENERATOR["build_reference"](source, control)
        report["metadata"]["instrumentation_diff"] = instrument_pcs(observed)
        GENERATOR["build_reference"](observed, diagnostic)
        report["metadata"]["binaries"] = {"lean": sha(ROOT / ".lake/build/bin/proverStages"),
                                                   "rust_control": sha(control), "rust": sha(diagnostic)}
        with open("/tmp/compstark-bench.lock", "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for repetition in range(3):
                for fixture in ["set", "fibonacci"]:
                    for engine, binary in [("rust_control", control), ("rust", diagnostic),
                                           ("lean", ROOT / ".lake/build/bin/proverStages")]:
                        directory = temporary / f"{repetition}-{fixture}-{engine}"
                        directory.mkdir()
                        record = PROFILE["sample"](binary, "lean" if engine == "lean" else "rust",
                                                   fixture, directory, 1)
                        record.update(engine=engine, repetition=repetition)
                        for phase, intervals in record["thread_coverage"].items():
                            for interval in intervals:
                                assert not interval["threads_created_inside_interval"], (phase, interval)
                                assert abs(interval["counted_thread_instructions"] /
                                    interval["inherited_instructions"] - 1) < 0.001, (phase, interval)
                        report["runs"].append(record)
                        output.write_text(json.dumps(report, indent=2) + "\n")
                        print(engine, fixture, repetition, record["phases"]["pcs"],
                              record["thread_names"], flush=True)
            for native in [False, True]:
                name = "native" if native else "portable-dependencies"
                binary = temporary / f"grind-{name}"
                lanes = build_grinding_reference(source, temporary / name, binary, native)
                for repetition in range(3):
                    phases = {}
                    for workload in ["keccak-merkle", "keccak-grind"]:
                        phases.update(GATE["run_workload"](workload, str(binary)))
                    row = dict(build=name, repetition=repetition, binary_sha256=sha(binary),
                               compiled_hash_lanes=lanes, phases=phases)
                    report["grinding"].append(row)
                    output.write_text(json.dumps(report, indent=2) + "\n")
                    print(name, repetition, row["phases"], flush=True)
    assert not subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=source)


if __name__ == "__main__":
    main()
