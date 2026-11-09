#!/usr/bin/env python3
"""Check that baseline updates cannot relax published instruction or tolerance ceilings."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
UPDATE = runpy.run_path(str(ROOT / "scripts/perf-gate"))["update"]


class BaselinePolicy(unittest.TestCase):
    """Exercise the update entry point with deterministic hardware-counter samples."""

    def update(self, local, published, measured):
        """Return the written baseline, preserving failed updates for the caller to inspect."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "baseline.json"
            path.write_text(json.dumps({"entries": {"phase": local}}))
            before = path.read_bytes()
            samples = iter(measured if isinstance(measured, list) else [measured] * 3)
            with patch.dict(UPDATE.__globals__, BASELINE=str(path), UPDATE_RUNS=3,
                            main_baseline=lambda: {"phase": published},
                            run_suite=lambda: {"phase": [next(samples), 0, 0]}), \
                    contextlib.redirect_stderr(io.StringIO()):
                try:
                    UPDATE()
                except SystemExit:
                    self.assertEqual(path.read_bytes(), before)
                    raise
            return json.loads(path.read_text())["entries"]["phase"]

    def test_equal_counts_keep_stricter_local_tolerance(self):
        """A permissive published tolerance cannot replace an equally low local ceiling."""
        result = self.update(dict(instructions=100, tolerance=0.005),
                             dict(instructions=100, tolerance=0.5), [98, 99, 100])
        self.assertEqual(result["instructions"], 99)
        self.assertEqual(result["tolerance"], 0.005)

    def test_tolerated_noise_does_not_raise_count(self):
        """Noise within tolerance preserves the existing instruction ceiling."""
        result = self.update(dict(instructions=1000, tolerance=0.005),
                             dict(instructions=1000, tolerance=0.005), 1001)
        self.assertEqual(result["instructions"], 1000)

    def test_stricter_local_and_published_counts_reject_regressions(self):
        """Either stricter baseline rejects a regression without changing the file."""
        for local, published in [(1000, 1100), (1100, 1000)]:
            with self.subTest(local=local, published=published), self.assertRaises(SystemExit):
                self.update(dict(instructions=local, tolerance=0.005),
                            dict(instructions=published, tolerance=0.005), 1020)


if __name__ == "__main__":
    unittest.main()
