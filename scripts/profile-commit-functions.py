#!/usr/bin/env python3
"""Collect function instruction profiles inside complete, byte-checked commitments.

Build proverStages and the native Rust reference first. Callgrind instrumentation
is enabled only at acknowledged commitment boundaries; every other prover phase
runs with instrumentation disabled. The raw profiles accompany the JSON record.
"""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import select
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    valgrind = shutil.which("valgrind")
    control = shutil.which("callgrind_control")
    annotate = shutil.which("callgrind_annotate")
    if not all((valgrind, control, annotate)):
        raise SystemExit("valgrind, callgrind_control and callgrind_annotate must be on PATH")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    binaries = {"lean": ROOT / ".lake/build/bin/proverStages",
                "rust": ROOT / ".lake/prover-reference"}
    record = {"revision": subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "manifest": json.loads((ROOT / "lake-manifest.json").read_text()),
        "binary_sha256": {k: hashlib.sha256(p.read_bytes()).hexdigest()
                          for k, p in binaries.items()},
        "threads": 1, "cpus": list(range(8)),
        "counter": subprocess.check_output([valgrind, "--version"], text=True).strip() +
            " Ir; inclusive functions and recursive contexts overlap; instruction-only", "runs": []}
    for engine, binary in binaries.items():
        directory = output / engine
        directory.mkdir()
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
            scratch = Path(temporary)
            ctl, ack = scratch / "ctl", scratch / "ack"
            os.mkfifo(ctl)
            os.mkfifo(ack)
            ctl_fd = os.open(ctl, os.O_RDWR | os.O_NONBLOCK)
            ack_fd = os.open(ack, os.O_RDWR | os.O_NONBLOCK)
            workload = ["set", "all", str(ctl), str(ack)]
            if engine == "rust":
                workload.insert(0, str(scratch / "rust"))
            profile = directory / "callgrind"
            command = ["taskset", "-c", "0-7", valgrind, "--tool=callgrind",
                       "--instr-atstart=no", f"--callgrind-out-file={profile}",
                       str(binary), *workload]
            with (directory / "stdout.log").open("w") as stdout, \
                    (directory / "stderr.log").open("w") as stderr:
                child = subprocess.Popen(command, cwd=ROOT, stdout=stdout, stderr=stderr,
                    env=dict(os.environ, LEAN_NUM_THREADS="1", LEANVM_NUM_THREADS="1"))
                pending, active, samples = "", None, []
                try:
                    while child.poll() is None:
                        if not select.select([ctl_fd], [], [], 1)[0]:
                            continue
                        pending += os.read(ctl_fd, 4096).decode()
                        while "\n" in pending:
                            line, pending = pending.split("\n", 1)
                            action, phase = line.split(" ", 1)
                            if phase in {"initial-commit", "commit"}:
                                if action == "begin":
                                    if active is not None:
                                        raise RuntimeError("nested commitment interval")
                                    subprocess.run([control, "--zero", str(child.pid)],
                                                   check=True, stdout=subprocess.DEVNULL)
                                    subprocess.run([control, "--instr=on", str(child.pid)],
                                                   check=True, stdout=subprocess.DEVNULL)
                                    active = phase
                                elif action == "end":
                                    if active != phase:
                                        raise RuntimeError("unmatched commitment boundary")
                                    subprocess.run([control, f"--dump={phase}", str(child.pid)],
                                                   check=True, stdout=subprocess.DEVNULL)
                                    subprocess.run([control, "--instr=off", str(child.pid)],
                                                   check=True, stdout=subprocess.DEVNULL)
                                    samples.append(phase)
                                    active = None
                                else:
                                    raise RuntimeError(f"unknown boundary {line}")
                            os.write(ack_fd, b"ack\n")
                    if child.returncode or active is not None:
                        raise RuntimeError(f"incomplete {engine} proof; see {directory}")
                finally:
                    if child.poll() is None:
                        child.kill()
                        child.wait()
                    os.close(ctl_fd)
                    os.close(ack_fd)
            stdout = (directory / "stdout.log").read_text()
            if engine == "lean":
                if "complete proof bytes identical to Rust" not in stdout:
                    raise RuntimeError("missing Lean proof conformance")
            else:
                for fixture in (ROOT / "tests/fixtures/prover/set").glob("*.bin"):
                    if fixture.read_bytes() != (scratch / "rust/set" / fixture.name).read_bytes():
                        raise RuntimeError(f"Rust fixture differs: {fixture.name}")
            profiles = []
            paths = sorted(p for p in directory.glob("callgrind.*") if p.suffix[1:].isdigit())
            for phase, path in zip(samples, paths, strict=True):
                listing = subprocess.check_output(
                    [annotate, "--inclusive=yes", "--threshold=100", str(path)], text=True)
                path.with_suffix(path.suffix + ".txt").write_text(listing)
                profiles.append({"file": str(path.relative_to(output)),
                    "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                    "phase": phase, "functions": [
                        {"name": match[2], "instructions": int(match[1].replace(",", ""))}
                        for line in listing.splitlines()
                        if (match := re.match(r"\s*([\d,]+)\s+\([^)]*\)\s+.*?:(.*?) \[", line))],
                    "total": int(re.search(
                        r"([\d,]+)\s+\(100\.0%\)\s+PROGRAM TOTALS", listing)[1].replace(",", ""))})
            record["runs"].append({"engine": engine, "samples": samples,
                                   "profiles": profiles, "output": stdout})
            (output / "record.json").write_text(json.dumps(record, indent=2) + "\n")

if __name__ == "__main__":
    main()
