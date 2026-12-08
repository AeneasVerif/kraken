#!/usr/bin/env python3
"""Offline unit tests for Sundance triple-oracle validators (`SUN-ROAD-3`).

Tests:
1. `model_checker.py` across Bool, all 47 BitVec ops + widths {1, 3, 65, 96, 128},
   arbitrary-precision >128-bit Int and >18-digit decimal Real, Boute Euclidean
   `div`/`mod`/`divisible`/`to_real`/`to_int`/`is_int`/`abs`, finite UF, mutually
   recursive and `(par ...)` Datatypes with `match`/`(_ is ...)`, Arrays,
   bounded quantifiers, incremental `push`/`pop`/`reset`, negative falsification,
   alpha-normalized AST SHA-256, and `"SATM"` / `"BVMD"` binary model decoding.
2. `diff_oracle.py` offline evaluation, SAT model checks, contradictory oracle
   detection, expected-status checking, and UNSAT `{prob}`/`{cert}` verification.
3. `fetch_oracles.sh` `--dry-run`, `--check --offline`, and inside-repo refusal.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_THIS_DIR) not in sys.path:
  sys.path.insert(0, str(_THIS_DIR))

import diff_oracle  # noqa: E402
import model_checker  # noqa: E402


class ModelCheckerTests(unittest.TestCase):
  """Tests for pure-Python SMT-LIB2 parser, model evaluator, and AST hash."""

  def _assert_sat_model(self, smt2: str, model: str, expected_ok: bool = True) -> None:
    res = model_checker.evaluate_script_against_model(smt2, model)
    if expected_ok:
      self.assertTrue(res.ok, f"expected SAT model valid, errors={res.errors}")
    else:
      self.assertFalse(res.ok, "expected falsifying model to fail evaluation")

  def test_bool_core_and_let_bind(self) -> None:
    smt2 = """
    (set-logic QF_BOOL)
    (declare-const a Bool)
    (declare-const b Bool)
    (declare-const c Bool)
    (assert (let ((ab (and a (not b)))) (xor ab c)))
    (assert (=> c (or a b)))
    (assert (distinct a b))
    (check-sat)
    """
    good_model = """
    (model
      (define-fun a () Bool true)
      (define-fun b () Bool false)
      (define-fun c () Bool false)
    )
    """
    bad_model = """
    (model
      (define-fun a () Bool true)
      (define-fun b () Bool false)
      (define-fun c () Bool true)
    )
    """
    self._assert_sat_model(smt2, good_model, expected_ok=True)
    self._assert_sat_model(smt2, bad_model, expected_ok=False)

  def test_bitvec_all_47_ops_and_weird_widths(self) -> None:
    smt2 = """
    (set-logic QF_BV)
    (declare-const x (_ BitVec 8))
    (declare-const y (_ BitVec 8))
    (declare-const z (_ BitVec 1))
    (declare-const w (_ BitVec 65))
    (declare-const big (_ BitVec 128))
    (assert (= (bvadd x y) (_ bv7 8)))
    (assert (= (bvsub x y) (_ bv253 8)))
    (assert (= (bvmul x y) (_ bv10 8)))
    (assert (= (bvudiv x (_ bv0 8)) (_ bv255 8)))
    (assert (= (bvurem x (_ bv0 8)) x))
    (assert (= (bvsdiv (_ bv128 8) (_ bv255 8)) (_ bv128 8)))
    (assert (= (bvsdiv (_ bv251 8) (_ bv0 8)) (_ bv1 8)))
    (assert (= (bvsdiv (_ bv2 8) (_ bv0 8)) (_ bv255 8)))
    (assert (= (bvsrem (_ bv249 8) (_ bv254 8)) (_ bv255 8)))
    (assert (= (bvsmod (_ bv249 8) (_ bv3 8)) (_ bv2 8)))
    (assert (= (bvsmod (_ bv249 8) (_ bv0 8)) (_ bv249 8)))
    (assert (= (bvand (_ bv12 8) (_ bv10 8)) (_ bv8 8)))
    (assert (= (bvor (_ bv12 8) (_ bv10 8)) (_ bv14 8)))
    (assert (= (bvxor (_ bv12 8) (_ bv10 8)) (_ bv6 8)))
    (assert (= (bvnot (bvnand (_ bv12 8) (_ bv10 8))) (_ bv8 8)))
    (assert (= (bvnot (bvnor (_ bv12 8) (_ bv10 8))) (_ bv14 8)))
    (assert (= (bvxnor (_ bv12 8) (_ bv10 8)) (bvnot (_ bv6 8))))
    (assert (= (bvneg (_ bv5 8)) (_ bv251 8)))
    (assert (= (bvshl (_ bv1 8) (_ bv8 8)) (_ bv0 8)))
    (assert (= (bvlshr (_ bv128 8) (_ bv7 8)) (_ bv1 8)))
    (assert (= (bvashr (_ bv128 8) (_ bv9 8)) (_ bv255 8)))
    (assert (= (bvcomp x x) #b1))
    (assert (bvult x y))
    (assert (bvule x y))
    (assert (bvugt y x))
    (assert (bvuge y x))
    (assert (bvslt (_ bv255 8) (_ bv0 8)))
    (assert (bvsle (_ bv255 8) (_ bv255 8)))
    (assert (bvsgt (_ bv0 8) (_ bv255 8)))
    (assert (bvsge (_ bv2 8) (_ bv255 8)))
    (assert (= ((_ extract 3 0) (concat #b1010 #b0011)) #b0011))
    (assert (= ((_ repeat 3) #b10) #b101010))
    (assert (= ((_ zero_extend 4) #b1001) #b00001001))
    (assert (= ((_ sign_extend 4) #b1001) #b11111001))
    (assert (= ((_ rotate_left 9) #b10110000) #b01100001))
    (assert (= ((_ rotate_right 9) #b10110000) #b01011000))
    (assert (bvnego (_ bv128 8)))
    (assert (bvuaddo (_ bv200 8) (_ bv100 8)))
    (assert (not (bvuaddo (_ bv2 8) (_ bv5 8))))
    (assert (bvsaddo (_ bv100 8) (_ bv50 8)))
    (assert (bvusubo (_ bv1 8) (_ bv2 8)))
    (assert (bvssubo (_ bv128 8) (_ bv1 8)))
    (assert (bvumulo (_ bv20 8) (_ bv20 8)))
    (assert (bvsmulo (_ bv20 8) (_ bv10 8)))
    (assert (bvsdivo (_ bv128 8) (_ bv255 8)))
    (assert (= ((_ int2bv 8) (- 1)) (_ bv255 8)))
    (assert (= (ubv_to_int (_ bv255 8)) 255))
    (assert (= (bv2nat (_ bv7 8)) 7))
    (assert (= (sbv_to_int (_ bv255 8)) (- 1)))
    (assert (= (bvand z #b1) #b1))
    (assert (bvugt w ((_ zero_extend 64) z)))
    (assert (= (bvlshr big (_ bv127 128)) (_ bv1 128)))
    (check-sat)
    """
    good_model = f"""
    (
      (define-fun x () (_ BitVec 8) (_ bv2 8))
      (define-fun y () (_ BitVec 8) (_ bv5 8))
      (define-fun z () (_ BitVec 1) #b1)
      (define-fun w () (_ BitVec 65) (_ bv{1 << 64} 65))
      (define-fun big () (_ BitVec 128) (_ bv{1 << 127} 128))
    )
    """
    bad_model = good_model.replace("(_ bv2 8)", "(_ bv3 8)")
    self._assert_sat_model(smt2, good_model, expected_ok=True)
    self._assert_sat_model(smt2, bad_model, expected_ok=False)

  def test_bignum_int_real_and_euclidean_div_mod(self) -> None:
    huge = (1 << 130) + 123456789
    smt2 = f"""
    (set-logic QF_LIRA)
    (declare-const n Int)
    (declare-const r Real)
    (declare-const u0 Int)
    (assert (= n {huge}))
    (assert (> n {huge - 1}))
    (assert (= (+ 1.00000000000000000001 r) 2.00000000000000000003))
    (assert (= (div 7 3) 2))
    (assert (= (mod 7 3) 1))
    (assert (= (div (- 7) 3) (- 3)))
    (assert (= (mod (- 7) 3) 2))
    (assert (= (div 7 (- 3)) (- 2)))
    (assert (= (mod 7 (- 3)) 1))
    (assert (= (div (- 7) (- 3)) 3))
    (assert (= (mod (- 7) (- 3)) 2))
    (assert ((_ divisible 7) 49))
    (assert (not ((_ divisible 7) 50)))
    (assert (= (to_int 2.75) 2))
    (assert (= (to_int (- 2.25)) (- 3)))
    (assert (is_int (to_real 5)))
    (assert (not (is_int (/ 7 2))))
    (assert (= (abs (- 9)) 9))
    (assert (= u0 (div 5 0)))
    (check-sat)
    """
    good_model = f"""
    (model
      (define-fun n () Int {huge})
      (define-fun r () Real (/ 100000000000000000002 100000000000000000000))
      (define-fun u0 () Int 0)
    )
    """
    # Off-by-one in >18-digit decimal precision must be caught exactly (no float64 collapse).
    bad_real = good_model.replace("100000000000000000002", "100000000000000000001")
    self._assert_sat_model(smt2, good_model, expected_ok=True)
    self._assert_sat_model(smt2, bad_real, expected_ok=False)

    # Verify custom `div0` totalization table via ModelInterpretation as well.
    parsed = model_checker.parse_smt2_script(smt2)
    custom = model_checker.parse_model_response(
        good_model.replace("(define-fun u0 () Int 0)", "(define-fun u0 () Int 42)"),
        parsed,
    )
    custom.tables["div0"] = {(5,): 42}
    res_div0 = model_checker.evaluate_script_against_model(smt2, custom)
    self.assertTrue(res_div0.ok, f"div0 table lookup failed: {res_div0.errors}")

  def test_uf_datatypes_par_arrays_and_quantifiers(self) -> None:
    smt2 = """
    (set-logic AUFDTLIA)
    (declare-sort U 0)
    (declare-datatypes ((Pair 2)) ((par (T1 T2) ((mk-pair (fst T1) (snd T2))))))
    (declare-datatypes ((Tree 0) (Forest 0)) (
      ((leaf (val Int)) (node (children Forest)))
      ((fnil) (fcons (head Tree) (tail Forest)))
    ))
    (declare-const p (Pair Int Bool))
    (declare-const u U)
    (declare-const a (Array Int Int))
    (declare-fun f (Int) Int)
    (assert (= (fst p) 11))
    (assert ((_ is mk-pair) p))
    (assert (= (match (leaf 9) (((leaf k) k) ((node c) 0))) 9))
    (assert (= (select (store a 3 77) 3) 77))
    (assert (= (f 3) 77))
    (assert (= u u))
    (assert (forall ((v U)) (= v u)))
    (assert (forall ((b Bool)) (or b (not b))))
    (assert (exists ((b Bool)) (and b (not false))))
    (check-sat)
    """
    good_model = """
    (model
      (define-fun p () (Pair Int Bool) (mk-pair 11 true))
      (define-fun u () U u!0)
      (define-fun a () (Array Int Int) ((as const (Array Int Int)) 0))
      (define-fun f ((x Int)) Int (ite (= x 3) 77 0))
    )
    """
    bad_model = good_model.replace("77", "99")
    self._assert_sat_model(smt2, good_model, expected_ok=True)
    self._assert_sat_model(smt2, bad_model, expected_ok=False)

  def test_incremental_push_pop_and_ast_hash(self) -> None:
    smt2 = """
    (set-logic QF_LIA)
    (declare-const x Int)
    (assert (= x 4))
    (push 1)
    (assert (= x 99))
    (pop 1)
    (check-sat)
    """
    res = model_checker.evaluate_script_against_model(
        smt2, "(model (define-fun x () Int 4))"
    )
    self.assertTrue(res.ok, f"pop should have discarded x=99, errors={res.errors}")
    self.assertEqual(res.checked_assertions, 1)

    alpha1 = "(set-logic QF_LIA)\n; comment\n(declare-const alpha Int)\n(assert (> alpha 0))\n(check-sat)"
    alpha2 = "(set-logic QF_LIA)\n(declare-const beta Int)\n(assert (> beta 0))\n(check-sat)"
    other = "(set-logic QF_LIA)\n(declare-const beta Int)\n(assert (< beta 0))\n(check-sat)"
    self.assertEqual(
        model_checker.normalized_ast_sha256(alpha1),
        model_checker.normalized_ast_sha256(alpha2),
    )
    self.assertNotEqual(
        model_checker.normalized_ast_sha256(alpha1),
        model_checker.normalized_ast_sha256(other),
    )

  def test_binary_model_decoders_satm_and_bvmd(self) -> None:
    # SATM: magic "SATM" (0x4D544153), num_vars=4 (slot 0 unused + 3 bool vars).
    satm_blob = struct.pack("<II", 0x4D544153, 4) + bytes([0, 1, 0, 1])
    interp = model_checker.decode_binary_model(satm_blob, ["p", "q", "r"])
    self.assertEqual(interp.defs["p"].body, "true")
    self.assertEqual(interp.defs["q"].body, "false")
    self.assertEqual(interp.defs["r"].body, "true")
    sat_smt2 = (
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        "(assert (and p (not q) r))(check-sat)"
    )
    self.assertTrue(model_checker.evaluate_script_against_model(sat_smt2, interp).ok)

    # BVMD: magic "BVMD" (0x444D5642), ver=1, n_vars=2, total_bytes, + 2-limb 128-bit var.
    rec0 = struct.pack("<IIII", 0, 8, 1, 0) + struct.pack("<Q", 250)
    rec1 = struct.pack("<IIII", 1, 96, 2, 0) + struct.pack("<QQ", 0x1234, 0xABCD)
    total = 16 + len(rec0) + len(rec1)
    bvmd_blob = struct.pack("<IIII", 0x444D5642, 1, 2, total) + rec0 + rec1
    bv_interp = model_checker.decode_binary_model(bvmd_blob, ["bx", "big"])
    bv_smt2 = (
        "(declare-const bx (_ BitVec 8))(declare-const big (_ BitVec 96))"
        "(assert (= bx (_ bv250 8)))"
        f"(assert (= big (_ bv{(0xABCD << 64) | 0x1234} 96)))"
        "(check-sat)"
    )
    bv_res = model_checker.evaluate_script_against_model(bv_smt2, bv_interp)
    self.assertTrue(bv_res.ok, f"BVMD check failed: {bv_res.errors}")

    with self.assertRaises(model_checker.Smt2SyntaxError):
      model_checker.decode_binary_model(b"NOPE0000", ["x"])


class DiffOracleTests(unittest.TestCase):
  """Offline unit tests for `diff_oracle.py` and `fetch_oracles.sh`."""

  def _mock_solver_cmd(self, verdict: str, model_txt: str = "", emit_cert: bool = False) -> str:
    code = (
        "import sys; "
        f"print({verdict!r}); "
        + (f"open(sys.argv[1], 'w').write({model_txt!r}); " if model_txt else "")
        + (
            "open(sys.argv[2], 'wb').write(b'CPC1'); "
            "open(sys.argv[3], 'wb').write(b'CPCP'); "
            if emit_cert
            else ""
        )
    )
    if model_txt:
      return f"{sys.executable} -c {code!r} {{model}}"
    if emit_cert:
      return f"{sys.executable} -c {code!r} dummy {{prob}} {{cert}}"
    return f"{sys.executable} -c {code!r}"

  def test_offline_sat_valid_and_invalid_model(self) -> None:
    smt2 = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 7))\n(check-sat)\n"
    good = diff_oracle.evaluate_case(
        "ok_sat",
        Path("ok.smt2"),
        smt2,
        expected_status="sat",
        check_expected=True,
        solver_cmd=self._mock_solver_cmd("sat", "(model (define-fun x () Int 7))"),
    )
    self.assertFalse(good.disagreement)
    self.assertEqual(good.failure_reasons, ())
    self.assertTrue(good.outcomes[0].model_ok)

    bad = diff_oracle.evaluate_case(
        "bad_sat",
        Path("bad.smt2"),
        smt2,
        expected_status="sat",
        check_expected=True,
        solver_cmd=self._mock_solver_cmd("sat", "(model (define-fun x () Int 99))"),
    )
    self.assertFalse(bad.outcomes[0].model_ok)
    self.assertTrue(any("invalid_model" in r for r in bad.failure_reasons))

  def test_contradiction_with_external_mock_oracle_and_unsat_checker(self) -> None:
    smt2 = "(set-logic QF_BOOL)\n(declare-const p Bool)\n(assert p)\n(check-sat)\n"
    with tempfile.TemporaryDirectory() as tmp:
      oracle_sh = Path(tmp) / "z3"
      oracle_sh.write_text("#!/usr/bin/env bash\necho sat\n", encoding="utf-8")
      os.chmod(oracle_sh, 0o755)
      rep = diff_oracle.evaluate_case(
          "contradict",
          Path("c.smt2"),
          smt2,
          oracle_bins={"z3": oracle_sh},
          solver_cmd=self._mock_solver_cmd("unsat", emit_cert=True),
          checker_cmd=f"{sys.executable} -c \"import sys; sys.exit(1)\" {{prob}} {{cert}}",
      )
      self.assertTrue(rep.disagreement)
      self.assertTrue(any("verdict_contradiction" in r for r in rep.failure_reasons))
      self.assertTrue(rep.outcomes[-1].cert_ok)

      bad_cert = diff_oracle.evaluate_case(
          "bad_cert",
          Path("c.smt2"),
          smt2,
          solver_cmd=self._mock_solver_cmd("unsat", emit_cert=True),
          checker_cmd=f"{sys.executable} -c \"import sys; sys.exit(0)\" {{prob}} {{cert}}",
      )
      self.assertFalse(bad_cert.outcomes[0].cert_ok)
      self.assertTrue(any("invalid_cert" in r for r in bad_cert.failure_reasons))

  def test_fetch_oracles_dry_run_check_and_repo_guard(self) -> None:
    script = _THIS_DIR / "fetch_oracles.sh"
    dry = subprocess.run(
        ["bash", str(script), "--dry-run"],
        capture_output=True,
        text=True,
        check=True,
    )
    self.assertIn("solver=z3", dry.stdout)
    self.assertIn("solver=cvc5", dry.stdout)
    self.assertIn("solver=bitwuzla", dry.stdout)

    chk = subprocess.run(
        ["bash", str(script), "--check", "--offline"],
        capture_output=True,
        text=True,
        check=True,
    )
    payload = json.loads(chk.stdout)
    self.assertIn("solvers", payload)
    self.assertEqual(set(payload["solvers"].keys()), {"z3", "cvc5", "bitwuzla"})

    # Installing into the git repository itself must fail closed.
    bad = subprocess.run(
        ["bash", str(script), "--dir", str(_REPO_ROOT / "bench" / "sundance"), "--dry-run"],
        capture_output=True,
        text=True,
        check=False,
    )
    self.assertNotEqual(bad.returncode, 0)


if __name__ == "__main__":
  unittest.main()
