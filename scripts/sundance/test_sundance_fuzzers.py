#!/usr/bin/env python3
"""Offline deterministic unit tests for Sundance theory/adversarial fuzzers & ddmin (`SUN-ROAD-3`)."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
  sys.path.insert(0, str(_THIS_DIR))

import ddmin_smt2  # noqa: E402
import diff_oracle  # noqa: E402
import fuzz_bv  # noqa: E402
import fuzz_cert_adversarial as fuzz_cert  # noqa: E402
import fuzz_dt_quant  # noqa: E402
import fuzz_lira  # noqa: E402
import fuzz_nelson_oppen  # noqa: E402
import model_checker  # noqa: E402


class TheoryFuzzerTests(unittest.TestCase):
  """Validate determinism, parsing, and planted SAT models across all 4 theory fuzzers."""

  def _verify_fuzzer(self, mod: object, seed: int, count: int) -> list[diff_oracle.FuzzCase]:
    s1 = mod.generate_suite(seed=seed, count=count)
    s2 = mod.generate_suite(seed=seed, count=count)
    self.assertEqual(s1, s2, f"{mod.__name__} must be deterministic for seed={seed}")
    self.assertEqual(len(s1), count)

    sat_checked = 0
    for c in s1:
      model_checker.parse_smt2_script(c.smt2)
      if c.planted_model is not None:
        res = model_checker.evaluate_script_against_model(c.smt2, c.planted_model)
        self.assertTrue(
            res.ok, f"{mod.__name__} case {c.case_id} planted model failed: {res.errors}"
        )
        sat_checked += 1
    self.assertGreater(sat_checked, 0)

    suite_items = [(c.case_id, Path(f"{c.case_id}.smt2"), c.smt2, c.expected_status) for c in s1]
    rep = diff_oracle.run_suite(suite_items, offline=True)
    self.assertEqual(rep["failed"], 0, rep)
    self.assertEqual(rep["contradictions"], 0, rep)
    return s1

  def test_fuzz_bv_edge_cases(self) -> None:
    cases = self._verify_fuzzer(fuzz_bv, seed=202601, count=60)
    joined = "\n".join(c.smt2 for c in cases)
    for w in (1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 96, 128):
      self.assertIn(f"(_ BitVec {w})", joined)
    for pred in (
        "bvuaddo",
        "bvsaddo",
        "bvusubo",
        "bvssubo",
        "bvumulo",
        "bvsmulo",
        "bvsdivo",
        "bvnego",
    ):
      self.assertIn(pred, joined)
    cats = {c.category for c in cases}
    self.assertIn("bvpoly_boundary", cats)

  def test_fuzz_lira_edge_cases(self) -> None:
    cases = self._verify_fuzzer(fuzz_lira, seed=202602, count=50)
    cats = {c.category for c in cases}
    for req in (
        "qdelta_strict",
        "bignum_multilimb",
        "bignum_decimal",
        "bland_cycling",
        "bb_infeasible",
        "ord_neg_cycle",
        "euclidean_div_mod",
    ):
      self.assertIn(req, cats)
    joined = "\n".join(c.smt2 for c in cases)
    self.assertIn("(_ divisible", joined)
    self.assertIn("to_int", joined)
    self.assertIn("is_int", joined)

  def test_fuzz_dt_quant_edge_cases(self) -> None:
    cases = self._verify_fuzzer(fuzz_dt_quant, seed=202603, count=45)
    cats = {c.category for c in cases}
    for req in (
        "mutual_dt_selector",
        "parametric_dt",
        "occurs_check_cycle",
        "finite_dt_card",
        "wrong_ctor_selector",
        "polarity_flips",
        "shadowed_binders",
        "multitrigger_ematch",
    ):
      self.assertIn(req, cats)
    joined = "\n".join(c.smt2 for c in cases)
    self.assertIn("(par ", joined)
    self.assertIn(":pattern", joined)

  def test_fuzz_nelson_oppen_edge_cases(self) -> None:
    cases = self._verify_fuzzer(fuzz_nelson_oppen, seed=202604, count=40)
    cats = {c.category for c in cases}
    for req in (
        "convex_eq_prop",
        "nonconvex_lia_split",
        "mixed_usort_distinct",
        "incremental_push_pop",
    ):
      self.assertIn(req, cats)
    joined = "\n".join(c.smt2 for c in cases)
    self.assertIn("(push 1)", joined)
    self.assertIn("(pop 1)", joined)


class CertAdversarialAndDdminTests(unittest.TestCase):
  """Tests for adversarial CPCP certificate fuzzer and `ddmin_smt2.py`."""

  def test_cert_seeds_mutants_and_mock_checker(self) -> None:
    seeds = fuzz_cert.build_valid_seeds()
    self.assertEqual(len(seeds), 8)
    for seed in seeds:
      ok_p, rp = fuzz_cert.validate_prob_bytes(seed.prob)
      self.assertTrue(ok_p, f"{seed.name}: {rp}")
      ok_c, rc = fuzz_cert.validate_cert_bytes(seed.prob, seed.cert)
      self.assertTrue(ok_c, f"{seed.name}: {rc}")
      ok_s, rs = fuzz_cert.validate_cert_semantics(seed.prob, seed.cert)
      self.assertTrue(ok_s, f"{seed.name}: {rs}")

    sat_probs = fuzz_cert.build_sat_probs()
    self.assertEqual(len(sat_probs), 2)
    for sp in sat_probs:
      self.assertTrue(sp.is_sat_prob)
      ok_p, rp = fuzz_cert.validate_prob_bytes(sp.prob)
      self.assertTrue(ok_p, f"{sp.name}: {rp}")

    mutants = fuzz_cert.generate_mutants(seed=202605, count=88)
    self.assertEqual(len(mutants), 88)
    seen_ops = {m.op for m in mutants}
    self.assertEqual(len(seen_ops), 11, f"expected all 11 mutation ops, got {seen_ops}")

    # Checker Python command emulating cpc_check_sundance_core_bytes rc (1=accept, 0=reject).
    chk_code = (
        "import sys; sys.path.insert(0, 'scripts/sundance'); "
        "import fuzz_cert_adversarial as fc; from pathlib import Path; "
        "ok, _ = fc.validate_cert_semantics(Path(sys.argv[1]).read_bytes(), Path(sys.argv[2]).read_bytes()); "
        "sys.exit(1 if ok else 0)"
    )
    res = fuzz_cert.run_checker_on_mutants(
        mutants, checker_cmd=f"{sys.executable} -B -c {chk_code!r} {{prob}} {{cert}}"
    )
    self.assertEqual(res["struct_rejected"], 88)
    self.assertEqual(res["accepted_mutants"], 0)
    self.assertEqual(res["accepted_sat"], 0)
    self.assertEqual(res["crashes"], 0)

  def test_ddmin_shrinks_over_50_lines_and_emits_lean_stub(self) -> None:
    lines = ["(set-logic QF_BV)"] + [f"(declare-const noise_{i} (_ BitVec 8))" for i in range(45)]
    lines += [f"(assert (bvugt noise_{i} (_ bv0 8)))" for i in range(45)]
    lines += [
        "(declare-const a (_ BitVec 8))",
        "(declare-const b (_ BitVec 8))",
        "(assert (and (= a (_ bv3 8)) (= b (_ bv0 8)) (not (= (bvudiv a b) (_ bv255 8)))))",
        "(check-sat)",
    ]
    big_smt2 = "\n".join(lines) + "\n"
    self.assertGreater(len(big_smt2.splitlines()), 50)

    def _triggers_bug(candidate: str) -> bool:
      try:
        sc = model_checker.parse_smt2_script(candidate)
      except Exception:
        return False
      return (
          "bvudiv" in candidate
          and "(_ bv255 8)" in candidate
          and len(sc.assertions) >= 1
          and ("a" in sc.funs or "noise_0" in sc.funs)
          and "check-sat" in candidate
      )

    res = ddmin_smt2.minimize_smt2(
        big_smt2, _triggers_bug, max_lines=29, case_name="bvUdivZeroRepro", theory="QF_BV"
    )
    self.assertLess(res.final_lines, 30, res.smt2)
    self.assertTrue(_triggers_bug(res.smt2))
    self.assertIn("def bvUdivZeroReproSmt2 : String :=", res.lean_skeleton)
    self.assertIn("QF_BV", res.lean_skeleton)

    # Verify CLI invocation via --cmd with temporary files.
    with tempfile.TemporaryDirectory() as tmp:
      in_p = Path(tmp) / "repro.smt2"
      out_p = Path(tmp) / "min.smt2"
      lean_p = Path(tmp) / "Repro.lean"
      in_p.write_text(big_smt2, encoding="utf-8")
      cmd_py = (
          "import sys; s = open(sys.argv[1]).read(); "
          "sys.exit(2 if ('bvudiv' in s and '(_ bv255 8)' in s and '(check-sat)' in s) else 0)"
      )
      proc = subprocess.run(
          [
              sys.executable,
              "-B",
              str(_THIS_DIR / "ddmin_smt2.py"),
              str(in_p),
              "--cmd",
              f"{sys.executable} -c {cmd_py!r} {{file}}",
              "-o",
              str(out_p),
              "--lean-out",
              str(lean_p),
          ],
          capture_output=True,
          text=True,
          check=True,
      )
      stats = json.loads(proc.stderr.strip())
      self.assertLess(stats["final_lines"], 30)
      self.assertLess(len(out_p.read_text(encoding="utf-8").splitlines()), 30)
      self.assertIn("String :=", lean_p.read_text(encoding="utf-8"))


if __name__ == "__main__":
  unittest.main()
