#!/usr/bin/env python3
"""Compare complete byte-checked NTT commitment phases and thread scaling against native Rust.

Build the binaries first. Acknowledged nested boundaries use always-on user-space
counters; each complete proof must match the pinned fixture after measurement.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import runpy
import select
import sys
import subprocess
from datetime import datetime, timezone
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
COMMON = {"initial-commit", "bus", "tables", "keccak", "pcs", "ring", "basis", "lanes",
          "commit", "open", "induce", "introduce", "folds", "final"}
GATE = runpy.run_path(str(ROOT / "scripts/perf-gate"))


def sample(binary, engine, fixture, directory, threads):
    control, ack = directory / "control", directory / "ack"
    os.mkfifo(control)
    os.mkfifo(ack)
    control_fd = os.open(control, os.O_RDWR | os.O_NONBLOCK)
    ack_fd = os.open(ack, os.O_RDWR | os.O_NONBLOCK)
    log = directory / "stdout.log"
    go_r, go_w = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(go_w)
        os.read(go_r, 1)
        os.chdir(ROOT)
        os.sched_setaffinity(0, {5} if threads == 1 else set(range(8)))
        with log.open("wb") as output:
            os.dup2(output.fileno(), 1)
            os.dup2(output.fileno(), 2)
        args = [fixture, "all", str(control), str(ack)]
        if engine == "rust":
            args.insert(0, str(directory / "rust"))
        os.execve(binary, [str(binary), *args],
                  dict(os.environ, LEAN_NUM_THREADS=str(threads), LEANVM_NUM_THREADS=str(threads)))
    os.close(go_r)
    fds, status = [], None
    starts, phases = {}, {}
    pending = ""
    load_before = os.getloadavg()
    try:
        for event in (1, 0):
            fds.append(GATE["counter"](pid, event))
        os.write(go_w, b"x")
        os.close(go_w)
        go_w = None
        while status is None:
            ready, _, _ = select.select([control_fd], [], [], 1)
            if ready:
                pending += os.read(control_fd, 4096).decode()
                while "\n" in pending:
                    message, pending = pending.split("\n", 1)
                    action, phase = message.split(" ", 1)
                    values = [GATE["read_counter"](fd) for fd in fds]
                    now = time.monotonic_ns()
                    if action == "begin":
                        starts.setdefault(phase, []).append((*values, now))
                    elif action == "end":
                        start = starts[phase].pop()
                        if not starts[phase]:
                            total = phases.setdefault(phase, [0, 0, 0])
                            for i, value in enumerate((*values, now)):
                                total[i] += value - start[i]
                    else:
                        raise RuntimeError(f"unexpected phase boundary: {message}")
                    os.write(ack_fd, b"ack\n")
            done, result = os.waitpid(pid, os.WNOHANG)
            if done:
                status = result
        if status != 0 or any(starts.values()) or not COMMON <= phases.keys():
            raise RuntimeError(f"incomplete {engine} {fixture}: {phases}\n{log.read_text()}")
        output = log.read_text()
        if engine == "rust":
            for expected in (ROOT / f"tests/fixtures/prover/{fixture}").glob("*.bin"):
                actual = directory / "rust" / fixture / expected.name
                if expected.read_bytes() != actual.read_bytes():
                    raise RuntimeError(f"Rust fixture differs: {expected.name}")
        elif "complete proof bytes identical to Rust" not in output:
            raise RuntimeError(f"missing Lean conformance: {output}")
        return dict(engine=engine, fixture=fixture, phases=phases, output=output,
                    load_before=load_before, load_after=os.getloadavg())
    finally:
        if go_w is not None:
            os.close(go_w)
        for fd in [control_fd, ack_fd, *fds]:
            os.close(fd)
        if status is None:
            os.kill(pid, 9)
            os.waitpid(pid, 0)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: profile-ntt.py OUTPUT.json")
    binaries = {"lean": ROOT / ".lake/build/bin/proverStages",
                "rust": ROOT / ".lake/prover-reference"}
    output = Path(sys.argv[1])
    report = dict(metadata=dict(recorded_at=datetime.now(timezone.utc).isoformat(),
        revision=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        manifest=json.loads((ROOT / "lake-manifest.json").read_text()),
        rust_revision="9d8bce818aa7c7e18e67026e522a9b1539d0a57d",
        rust_flags="-C target-cpu=native", single_cpu=5, parallel_cpus=list(range(8)),
        thread_counts=[1, 2, 4, 8], rounds=1,
        phase_columns=["instructions:u", "cycles:u", "boundary_elapsed_ns"],
        phase_accounting="inclusive outermost interval per label; extension commitments summed",
        binaries={k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in binaries.items()},
        sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                 for p in [ROOT / "lake-manifest.json", ROOT / "bench/ProverStages.lean",
                           ROOT / "LeanVmSecurity/Prover/Commitment.lean",
                           ROOT / "tests/LeanVmSecurityTests/ProverStages.lean",
                           ROOT / "tests/rust/prover-profile.rs"]}), runs=[])
    with open("/tmp/compstark-bench.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix="ntt-phases-", dir=ROOT / ".lake") as scratch:
            for repetition in range(1):
                for threads in [1, 2, 4, 8]:
                    for fixture in ["set", "fibonacci"]:
                        engines = list(binaries) if repetition % 2 == 0 else list(reversed(binaries))
                        for engine in engines:
                            directory = Path(scratch) / f"{repetition}-{threads}-{fixture}-{engine}"
                            directory.mkdir()
                            row = dict(repetition=repetition, threads=threads,
                                **sample(binaries[engine], engine, fixture, directory, threads))
                            report["runs"].append(row)
                            output.write_text(json.dumps(report, indent=2) + "\n")
                            print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
