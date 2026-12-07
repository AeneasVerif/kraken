#!/usr/bin/env python3
"""Unit tests for scripts/eval_opt_delta.py and bench/compiler_ledger.jsonl."""

from __future__ import annotations

import json
import math
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import eval_opt_delta as eod


def _write_synthetic_panel(run_dir: Path, strata_path: Path, cand_scale: float = 0.98) -> None:
    strata: dict[str, dict] = {}
    trials: list[dict] = []
    # 4 core + 4 fresh across 2 cells + 1 sentinel
    for i in range(8):
        cid = f"cnf_{i}"
        cell = "short_s1" if i < 4 else "med_s3"
        split = "core" if i % 2 == 0 else "fresh"
        strata[cid] = {
            "cell": cell,
            "weight_union": 2.0 if i < 4 else 1.0,
            "split": split,
            "regime": "short" if i < 4 else "medium",
            "corpus": "stage1",
            "verdict": "UNSAT",
        }
        base_ms = 100.0 + 10.0 * i
        for rep in range(3):
            trials.append({
                "id": cid,
                "solver": "base",
                "wall_ms": base_ms + rep * 0.2,
                "status": "UNSAT",
                "conflicts": 500 + i * 10,
                "insns": 1000000,
                "cycles": 500000,
            })
            trials.append({
                "id": cid,
                "solver": "cand",
                "wall_ms": (base_ms + rep * 0.2) * cand_scale,
                "status": "UNSAT",
                "conflicts": 500 + i * 10,
                "insns": 980000,
                "cycles": 490000,
            })

    strata["sent_0"] = {
        "cell": "sentinel",
        "weight_union": 1.0,
        "split": "sentinel",
        "regime": "short",
        "corpus": "sentinel",
        "verdict": "SAT",
    }
    trials.append({"id": "sent_0", "solver": "base", "wall_ms": 50.0, "status": "SAT", "conflicts": 20})
    trials.append({"id": "sent_0", "solver": "cand", "wall_ms": 51.0, "status": "SAT", "conflicts": 20})

    strata_path.write_text(json.dumps(strata), encoding="utf-8")
    (run_dir / "raw_trials.jsonl").write_text(
        "\n".join(json.dumps(t) for t in trials) + "\n", encoding="utf-8"
    )


class EvalOptDeltaTest(unittest.TestCase):
    def test_baseline_ledger_valid(self) -> None:
        ledger = ROOT / "bench" / "compiler_ledger.jsonl"
        rows = eod.load_jsonl(ledger)
        self.assertGreaterEqual(len(rows), 3)
        self.assertEqual(rows[0]["kind"], "prior_baseline")
        self.assertEqual(rows[1]["verdict"], "PENDING")
        self.assertIsNone(rows[1]["meas"])

    def test_win_rho_and_ledger_append(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            run_dir = tmp / "run"
            run_dir.mkdir()
            strata_path = tmp / "strata.json"
            ledger_path = tmp / "ledger.jsonl"
            _write_synthetic_panel(run_dir, strata_path, cand_scale=0.98)

            args = eod.build_parser().parse_args([
                "--run-dir", str(run_dir),
                "--strata", str(strata_path),
                "--base", "base",
                "--cand", "cand",
                "--arch", "x86_64",
                "--item", "opt_test_1",
                "--class", "K-ALU",
                "--pred-gm-lo", "1.0",
                "--pred-gm", "2.0",
                "--pred-am-lo", "0.8",
                "--pred-am", "1.5",
                "--activation", "xorl_ratio=0.95",
                "--ledger", str(ledger_path),
                "--boot", "200",
                "--seed", "7",
            ])
            row, diag = eod.evaluate_delta(args)
            self.assertEqual(row["verdict"], "WIN")
            self.assertTrue(row["meas"]["cfl_identical"])
            self.assertEqual(row["meas"]["sentinels"], "pass")
            self.assertAlmostEqual(row["meas"]["gm"], 0.98, places=4)
            expected_rho = math.log(0.98) / math.log(0.98)
            self.assertAlmostEqual(row["rho_gm"], expected_rho, places=3)
            self.assertEqual(len(eod.load_jsonl(ledger_path)), 1)
            self.assertEqual(diag["kappa_state"]["n_obs"], 1)

    def test_semantic_diff_and_sentinel_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            run_dir = tmp / "run"
            run_dir.mkdir()
            strata_path = tmp / "strata.json"
            ledger_path = tmp / "ledger.jsonl"
            _write_synthetic_panel(run_dir, strata_path, cand_scale=0.99)
            # Inject a conflict discrepancy on cnf_0
            raw = (run_dir / "raw_trials.jsonl").read_text(encoding="utf-8").splitlines()
            updated = []
            for line in raw:
                rec = json.loads(line)
                if rec["id"] == "cnf_0" and rec["solver"] == "cand":
                    rec["conflicts"] += 1
                updated.append(json.dumps(rec))
            (run_dir / "raw_trials.jsonl").write_text("\n".join(updated) + "\n", encoding="utf-8")

            args = eod.build_parser().parse_args([
                "--run-dir", str(run_dir),
                "--strata", str(strata_path),
                "--item", "opt_bug",
                "--ledger", str(ledger_path),
                "--boot", "50",
                "--dry-run",
            ])
            row, _ = eod.evaluate_delta(args)
            self.assertEqual(row["verdict"], "SEMANTIC-DIFF")
            self.assertFalse(row["meas"]["cfl_identical"])
            self.assertEqual(eod.load_jsonl(ledger_path), [])

    def test_kappa_model_broken_flag(self) -> None:
        rows = [
            {"kind": "eval", "class": "K-SPILL", "isa": "x86_64", "rho_gm": 0.2, "pred": {"kappa": 0.5}}
            for _ in range(5)
        ]
        st = eod.compute_kappa_state(rows, "K-SPILL", "x86_64")
        self.assertTrue(st["model_broken"])
        self.assertFalse(st["under_funded"])
        expected_k = (5 * (0.2 * 0.5) + 3 * 0.50) / 8.0
        self.assertAlmostEqual(st["updated"], expected_k, places=4)


if __name__ == "__main__":
    unittest.main()
