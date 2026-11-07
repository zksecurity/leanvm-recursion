#!/usr/bin/env python3
"""Compare the certified Lean byte verifier with .lake/rust-verifier on identical fixtures."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import datetime
import fcntl
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def compare():
    os.chdir(ROOT)
    reference = ROOT / ".lake/rust-verifier"
    if not reference.is_file():
        raise SystemExit("Run tests/rust/generate-verifier.py PINNED_SOURCE first")
    gate = runpy.run_path(str(ROOT / "scripts/perf-gate"))
    gate["build"]()
    workload = gate["run_workload"]
    lean = workload.__globals__["BENCH"]
    results = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "host": platform.node(), "machine": platform.machine(),
        "cpu": next(line.split(":", 1)[1].strip() for line in
            Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "threads": 1, "cpu_affinity": sorted(os.sched_getaffinity(0)),
        "rustflags": "-C target-cpu=native; thin LTO; codegen-units=1",
        "rust_revision": "9d8bce818aa7c7e18e67026e522a9b1539d0a57d",
        "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "runs": []}
    for _ in range(3):
        for implementation, executable in [("lean", lean), ("rust", str(reference))]:
            workload.__globals__["BENCH"] = executable
            before = os.getloadavg()
            counts = {name: workload(name) for name in gate["WORKLOADS"]}
            results["runs"].append({"implementation": implementation, "load_before": before,
                "load_after": os.getloadavg(), "peak_rss_kib": gate["LAST_RSS"].copy(), "counts": counts})
    path = ROOT / ".lake/verifier-comparison.json"
    path.write_text(json.dumps(results, indent=2) + "\n")
    print("workload/phase | Lean instructions | Rust instructions | ratio | Lean ms | Rust ms")
    for name in gate["WORKLOADS"]:
        for phase in ["proof", "merkle-sibling", "zero-count-root"]:
            medians = {}
            for implementation in ["lean", "rust"]:
                counts = [run["counts"][name][f"{name}/{phase}"] for run in results["runs"]
                    if run["implementation"] == implementation]
                medians[implementation] = [statistics.median(column) for column in zip(*counts)]
            l, r = medians["lean"], medians["rust"]
            print(f"{name}/{phase} | {l[0]:,.0f} | {r[0]:,.0f} | {l[0]/r[0]:.2f} | "
                f"{l[2]/1e6:.3f} | {r[2]/1e6:.3f}")
    print(f"Raw counters and load averages: {path}")


def main():
    """Serialize comparisons with this checkout's instruction gate."""
    with open(ROOT / ".lake/verifier-perf.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        compare()


if __name__ == "__main__":
    main()
