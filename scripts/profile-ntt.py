#!/usr/bin/env python3
"""Compare complete byte-checked NTT commitment phases and thread scaling against native Rust.

Build the binaries first. Acknowledged nested boundaries use always-on user-space
counters; each complete proof must match the pinned fixture after measurement.
"""
import ctypes
import fcntl
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import select
import sys
import subprocess
import struct
from datetime import datetime, timezone
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
COMMON = {"initial-commit", "bus", "tables", "keccak", "pcs", "ring", "basis", "lanes",
          "commit", "open", "induce", "introduce", "folds", "final"}
GATE = runpy.run_path(str(ROOT / "scripts/perf-gate"))


class ThreadCounters:
    """Non-inherited counters on every live task, retained until the process exits."""

    def __init__(self, pid):
        self.pid = pid
        self.fds = {}
        self.names = {}
        self.cpu_fds = {}
        self.cpu_values = {}

    def snapshot(self):
        for task in (Path("/proc") / str(self.pid) / "task").iterdir():
            tid = int(task.name)
            if tid in self.fds:
                continue
            attr = ctypes.create_string_buffer(128)
            struct.pack_into("IIQ", attr, 0, GATE["PERF_TYPE_HARDWARE"], 128,
                             GATE["PERF_COUNT_HW_INSTRUCTIONS"])
            # enabled immediately; count only this thread's user-space instructions.
            struct.pack_into("QQ", attr, 32, GATE["READ_FORMAT"], (1 << 5) | (1 << 6))
            fd = GATE["libc"].syscall(GATE["SYS_PERF_EVENT_OPEN"], attr, tid, -1, -1,
                                     GATE["PERF_FLAG_FD_CLOEXEC"])
            if fd < 0:
                raise OSError(ctypes.get_errno(), f"perf_event_open thread {tid}")
            self.fds[tid] = fd
            struct.pack_into("IIQ", attr, 0, 1, 128, 1)  # task-clock, user space only
            cpu_fd = GATE["libc"].syscall(GATE["SYS_PERF_EVENT_OPEN"], attr, tid, -1, -1,
                                         GATE["PERF_FLAG_FD_CLOEXEC"])
            if cpu_fd < 0:
                raise OSError(ctypes.get_errno(), f"task-clock thread {tid}")
            self.cpu_fds[tid] = cpu_fd
            self.names[tid] = (task / "comm").read_text().strip()
        self.cpu_values = {tid: GATE["read_counter"](fd) for tid, fd in self.cpu_fds.items()}
        return {tid: GATE["read_counter"](fd) for tid, fd in self.fds.items()}

    def close(self):
        for fd in [*self.fds.values(), *self.cpu_fds.values()]:
            os.close(fd)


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
    thread_counters = ThreadCounters(pid)
    thread_phases, thread_cpu, coverage = {}, {}, {}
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
                    thread_values = thread_counters.snapshot()
                    cpu_values = dict(thread_counters.cpu_values)
                    values = [GATE["read_counter"](fd) for fd in fds]
                    now = time.monotonic_ns()
                    if action == "begin":
                        starts.setdefault(phase, []).append(((*values, now), thread_values, cpu_values))
                    elif action == "end":
                        start, thread_start, cpu_start = starts[phase].pop()
                        if not starts[phase]:
                            total = phases.setdefault(phase, [0, 0, 0])
                            for i, value in enumerate((*values, now)):
                                total[i] += value - start[i]
                            by_thread = thread_phases.setdefault(phase, {})
                            by_cpu = thread_cpu.setdefault(phase, {})
                            new_threads = sorted(thread_values.keys() - thread_start.keys())
                            coverage.setdefault(phase, []).append(dict(
                                threads_created_inside_interval=new_threads,
                                inherited_instructions=values[0] - start[0],
                                counted_thread_instructions=sum(
                                    value - thread_start.get(tid, 0)
                                    for tid, value in thread_values.items())))
                            for tid, value in thread_values.items():
                                key = str(tid)
                                by_cpu[key] = by_cpu.get(key, 0) + cpu_values[tid] - cpu_start.get(tid, 0)
                                by_thread[key] = by_thread.get(key, 0) + value - thread_start.get(tid, 0)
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
        internal_wall = {}
        for phase, elapsed in re.findall(r"^phase_wall_ns (\S+) (\d+)$", output, re.MULTILINE):
            internal_wall[phase] = internal_wall.get(phase, 0) + int(elapsed)
        if not COMMON <= internal_wall.keys():
            raise RuntimeError(f"missing internal wall timers: {engine} {fixture}")
        for phase in ("initial-commit", "commit"):
            for interval in coverage[phase]:
                inherited = interval["inherited_instructions"]
                counted = interval["counted_thread_instructions"]
                if interval["threads_created_inside_interval"] or abs(counted / inherited - 1) > 0.001:
                    raise RuntimeError(f"incomplete per-thread accounting: {phase}: {interval}")
        return dict(engine=engine, fixture=fixture, main_tid=pid, phases=phases, output=output,
                    phase_wall_ns=internal_wall, thread_cpu_ns=thread_cpu,
                    load_before=load_before, load_after=os.getloadavg(),
                    thread_instructions=thread_phases, thread_coverage=coverage,
                    thread_names={str(k): v for k, v in thread_counters.names.items()})
    finally:
        thread_counters.close()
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
        thread_counts=[1, 2, 4, 8], rounds=3,
        thread_accounting="non-inherited instructions:u per live TID at acknowledged boundaries; "
            "coverage compares their sum with the independent inherited counter; per-TID task-clock retained",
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
            for repetition in range(3):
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
