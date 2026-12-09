#!/usr/bin/env python3
"""Unit tests for Sundance benchmark curation, VCs, micro suite & disjoint split (`SUN-ROAD-3`)."""

from __future__ import annotations

from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import contextlib
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SCRIPTS_DIR = _REPO_ROOT / "scripts" / "sundance"
for _p in (str(_THIS_DIR), str(_SCRIPTS_DIR)):
  if _p not in sys.path:
    sys.path.insert(0, _p)

import curate_smtlib  # noqa: E402
import diff_oracle  # noqa: E402
import export_leanqbe_vcs as vcs  # noqa: E402
import fuzz_cert_adversarial as fca  # noqa: E402
import gen_micro_suite  # noqa: E402
import model_checker  # noqa: E402
import plot_sundance_survival as plot_surv  # noqa: E402


class SuiteCurationTests(unittest.TestCase):
  """Verify manifest integrity, anti-overfitting disjointness, VCs, and microbenchmarks."""

  def test_manifest_dev_size_counts_and_bit_exact_materialization(self) -> None:
    manifest_path = _THIS_DIR / "manifest_dev.json"
    raw = manifest_path.read_bytes()
    self.assertLess(len(raw), 102400, "manifest_dev.json must stay < 100 KB for preflight.sh")

    data = json.loads(raw.decode("utf-8"))
    self.assertEqual(data["split"], "dev")
    self.assertEqual(data["total"], 320)
    self.assertEqual(data["smtlib_count"], 240)
    self.assertEqual(data["vc_count"], 80)
    entries = data["entries"]
    self.assertEqual(len(entries), 320)

    smt_entries = [e for e in entries if e["s"] == "smt"]
    by_theory = Counter(e["theory"] for e in smt_entries)
    for th in curate_smtlib.THEORIES:
      self.assertEqual(by_theory[th], 20, f"expected 20 dev entries for {th}")
      th_rows = [e for e in smt_entries if e["theory"] == th]
      self.assertEqual(sum(1 for r in th_rows if r["expected_status"] == "sat"), 10)
      self.assertEqual(sum(1 for r in th_rows if r["expected_status"] == "unsat"), 10)
      self.assertEqual(Counter(r["t"] for r in th_rows), {t: 5 for t in curate_smtlib.TIERS})

    for ent in entries:
      src = curate_smtlib.materialize_entry(ent)
      self.assertEqual(hashlib.sha256(src.encode("utf-8")).hexdigest(), ent["smt2_sha256"])
      self.assertEqual(model_checker.normalized_ast_sha256(src), ent["ast_sha256"])
      model_checker.parse_smt2_script(src)

  def test_commring_bv_vcs_are_algebraically_unsat_and_labeled_unsat(self) -> None:
    dev_data = json.loads((_THIS_DIR / "manifest_dev.json").read_text(encoding="utf-8"))
    entries = dev_data["entries"]
    self.assertEqual(sum(1 for e in entries if e["expected_status"] == "sat"), 141)
    self.assertEqual(sum(1 for e in entries if e["expected_status"] == "unsat"), 179)

    by_id = {e["id"]: e for e in entries}
    for cid, c_val in (("grind_commring_bv_d_001", 6), ("grind_commring_bv_d_004", 15)):
      ent = by_id[cid]
      self.assertEqual(ent["expected_status"], "unsat")
      src = curate_smtlib.materialize_entry(ent)
      self.assertIn(f"(bvadd (bvmul (bvadd r0 (_ bv{c_val} 32)) (bvadd r1 (_ bv1 32))) (_ bv1 32))", src)
      # Algebraic check in ZMod(2^32): lhs = (r0 + c)*(r1 + 1) == rhs = r0*r1 + r0 + c*r1 + c,
      # so `lhs + 1 == rhs` simplifies identically to `1 == 0` (UNSAT).
      mod = 1 << 32
      for r0, r1 in ((0, 0), (1, 1), (0xFFFFFFFF, 0x12345678), (0x80000001, 0xCAFEBABE)):
        lhs = ((r0 + c_val) * (r1 + 1)) % mod
        rhs = (r0 * r1 + r0 + (c_val * r1) + c_val) % mod
        self.assertEqual(lhs, rhs)
        self.assertNotEqual((lhs + 1) % mod, rhs)

    for sp in ("dev", "held-out", "full"):
      comm = [c for c in vcs.export_split(sp) if c.family == "grind_commring_bv"]
      self.assertTrue(comm)
      self.assertTrue(all(c.expected_status == "unsat" for c in comm), f"{sp} commring_bv must all be unsat")

  def test_heldout_and_full_multi_tier_curation_and_array_strata(self) -> None:
    dev_data = json.loads((_THIS_DIR / "manifest_dev.json").read_text(encoding="utf-8"))
    dev_entries = dev_data["entries"]
    ho_entries = curate_smtlib.build_split_manifest("held-out")
    full_entries = curate_smtlib.build_split_manifest("full")

    self.assertEqual(len(ho_entries), 2400)
    smt_ho = [e for e in ho_entries if e["s"] == "smt"]
    self.assertEqual(len(smt_ho), 2100)
    self.assertEqual(len(ho_entries) - len(smt_ho), 300)
    for th in curate_smtlib.THEORIES:
      rows = [e for e in smt_ho if e["theory"] == th]
      self.assertEqual(len(rows), 150)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "sat"), 75)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "unsat"), 75)
    for th in curate_smtlib.ARRAY_THEORIES:
      rows = [e for e in smt_ho if e["theory"] == th]
      self.assertEqual(len(rows), 100)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "sat"), 50)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "unsat"), 50)

    self.assertEqual(len(full_entries), 5200)
    self.assertGreaterEqual(len(full_entries), 5000)
    smt_full = [e for e in full_entries if e["s"] == "smt"]
    self.assertEqual(len(smt_full), 4800)
    self.assertEqual(len(full_entries) - len(smt_full), 400)
    for th in curate_smtlib.ALL_THEORIES:
      rows = [e for e in smt_full if e["theory"] == th]
      self.assertEqual(len(rows), 320)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "sat"), 160)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "unsat"), 160)

    curate_smtlib.verify_pairwise_disjoint(
        {"dev": dev_entries, "held-out": ho_entries, "full": full_entries}
    )

    for sample in (
        next(e for e in ho_entries if e["theory"] == "QF_AX"),
        next(e for e in ho_entries if e["theory"] == "QF_ABV"),
        next(e for e in ho_entries if e["theory"] == "QF_AUFLIA"),
        next(e for e in full_entries if e["s"] != "smt"),
    ):
      src = curate_smtlib.materialize_entry(sample)
      self.assertEqual(hashlib.sha256(src.encode("utf-8")).hexdigest(), sample["smt2_sha256"])
      self.assertEqual(model_checker.normalized_ast_sha256(src), sample["ast_sha256"])
      model_checker.parse_smt2_script(src)

  def test_array_strata_sat_models_verify_cleanly(self) -> None:
    for split, k in (("held-out", 0), ("held-out", 6), ("full", 2)):
      tier = curate_smtlib.TIERS[k % len(curate_smtlib.TIERS)]

      ax_src = curate_smtlib._synth_qf_ax(split, k, tier, "sat")
      m = 3 + (k % 4)
      ax_defs = "\n".join(
          [f"(define-fun i{j} () I (as idx{j} I))\n(define-fun v{j} () E (as val0 E))" for j in range(m)]
      )
      ax_model = f"(model\n(define-fun a0 () (Array I E) ((as const (Array I E)) (as val0 E)))\n{ax_defs})"
      res_ax = model_checker.evaluate_script_against_model(ax_src, ax_model)
      self.assertTrue(res_ax.ok, res_ax.errors)

      abv_src = curate_smtlib._synth_qf_abv(split, k, tier, "sat")
      w = (16, 24, 32, 64)[curate_smtlib.TIERS.index(tier)] if split == "held-out" else (20, 28, 40, 48)[curate_smtlib.TIERS.index(tier)]
      mask = (1 << w) - 1
      s_abv = curate_smtlib._salt(split, 13, k)
      c1, c2, c3 = s_abv & mask, (s_abv * 17 + 3) & mask, (s_abv * 31 + 7) & mask
      abv_model = (
          f"(model (define-fun mem () (Array (_ BitVec {w}) (_ BitVec {w})) ((as const (Array (_ BitVec {w}) (_ BitVec {w}))) (_ bv0 {w}))) "
          f"(define-fun idx () (_ BitVec {w}) (_ bv{c1} {w})) "
          f"(define-fun val () (_ BitVec {w}) (_ bv{c2} {w})) "
          f"(define-fun alt () (_ BitVec {w}) (_ bv{c3} {w})))"
      )
      res_abv = model_checker.evaluate_script_against_model(abv_src, abv_model)
      self.assertTrue(res_abv.ok, res_abv.errors)

      auflia_src = curate_smtlib._synth_qf_auflia(split, k, tier, "sat")
      n = curate_smtlib._chain_len(tier, split)
      lo = curate_smtlib._salt(split, 14, k)
      auflia_model = (
          f"(model (define-fun h ((x Int)) Int (+ x {n})) "
          f"(define-fun a () (Array Int Int) ((as const (Array Int Int)) 0)) "
          f"(define-fun i () Int {lo}) "
          f"(define-fun j () Int {lo + 1}))"
      )
      res_auflia = model_checker.evaluate_script_against_model(auflia_src, auflia_model)
      self.assertTrue(res_auflia.ok, res_auflia.errors)

  def test_external_dir_blocks_exact_and_alpha_renamed_duplicates(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      orig = "(set-logic QF_LIA)\n(declare-const alpha Int)\n(assert (> alpha 5))\n(check-sat)\n"
      exact_dup = orig
      alpha_clone = (
          "(set-logic QF_LIA)\n; renamed variable\n(declare-const renamed_z Int)\n"
          "(assert (> renamed_z 5))\n(check-sat)\n"
      )
      other = "(set-logic QF_LIA)\n(declare-const k Int)\n(assert (< k 3))\n(check-sat)\n"
      (root / "a.smt2").write_text(orig, encoding="utf-8")
      (root / "b_copy.smt2").write_text(exact_dup, encoding="utf-8")
      (root / "c_alpha.smt2").write_text(alpha_clone, encoding="utf-8")
      (root / "d_other.smt2").write_text(other, encoding="utf-8")

      dev_i, ho_i, stats = curate_smtlib.ingest_external_dir(root, dev_ratio=0.5)
      self.assertEqual(stats["scanned"], 4)
      self.assertEqual(stats["unique"], 2)
      self.assertEqual(stats["dups_exact_dropped"], 1)
      self.assertEqual(stats["dups_alpha_norm_dropped"], 1)
      self.assertEqual(len(dev_i), 1)
      self.assertEqual(len(ho_i), 1)
      self.assertNotEqual(dev_i[0]["norm_ast_sha256"], ho_i[0]["norm_ast_sha256"])

      (root / "e_ax.smt2").write_text("(set-logic QF_AX)\n(declare-sort I 0)\n(declare-const x I)\n(assert (= x x))\n(check-sat)\n", encoding="utf-8")
      (root / "f_abv.smt2").write_text("(set-logic QF_AUFBV)\n(declare-const m (Array (_ BitVec 8) (_ BitVec 8)))\n(assert (= m m))\n(check-sat)\n", encoding="utf-8")
      (root / "g_alia.smt2").write_text("(set-logic QF_ALIA)\n(declare-const a (Array Int Int))\n(assert (= a a))\n(check-sat)\n", encoding="utf-8")
      tiers = curate_smtlib.curate_external_tiers(root, dev_ratio=0.2, heldout_ratio=0.4)
      self.assertEqual(tiers["stats"]["unique"], 5)
      curate_smtlib.verify_pairwise_disjoint(
          {"dev": tiers["dev"], "held-out": tiers["held-out"], "full": tiers["full"]}
      )
      all_th = {e["theory"] for sp in ("dev", "held-out", "full") for e in tiers[sp]}
      self.assertTrue({"QF_LIA", "QF_AX", "QF_ABV", "QF_AUFLIA"} <= all_th)

  def test_plot_sundance_survival_check_invariants_and_6solver_svg_budget(self) -> None:
    ds = plot_surv.build_synthetic_invariant_dataset(n_instances=2400)
    self.assertEqual(len(ds["x64_solvers"]), 6)
    self.assertEqual(len(ds["arm64_solvers"]), 6)
    for mode in ("overall", "per-theory"):
      svg, rep = plot_surv.verify_plot_invariants(ds, mode=mode)
      self.assertTrue(rep["invariants_ok"])
      self.assertTrue(rep["deterministic"])
      self.assertLessEqual(rep["bytes"], plot_surv.MAX_SVG_BYTES)
      self.assertLessEqual(rep["max_curve_vertices"], plot_surv.DEFAULT_MAX_VERTICES)
      self.assertLessEqual(rep["csv_xz_bytes"], plot_surv.MAX_DATASET_BYTES)
      self.assertIn("W-GM", svg)
      with contextlib.redirect_stdout(io.StringIO()):
        self.assertEqual(plot_surv.main(["--mode", mode, "--check-invariants"]), 0)

  def test_export_leanqbe_vcs_and_gen_micro_suite(self) -> None:
    dev_vcs = vcs.export_split("dev")
    ho_vcs = vcs.export_split("held-out")
    full_vcs = vcs.export_split("full")
    self.assertEqual(len(dev_vcs), 80)
    self.assertEqual(len(ho_vcs), 300)
    self.assertEqual(len(full_vcs), 400)
    for c in (*dev_vcs[:20], *ho_vcs[:20]):
      ok, reason = fca.validate_prob_bytes(c.prob_bytes)
      self.assertTrue(ok, f"{c.case_id}: {reason}")
    adder_fams = {c.family for c in dev_vcs if c.family.startswith("hw_adder_")}
    self.assertEqual(
        adder_fams,
        {
            "hw_adder_cla",
            "hw_adder_brentkung",
            "hw_adder_koggestone",
            "hw_adder_sklansky",
            "hw_adder_csa",
        },
    )

    micro = gen_micro_suite.generate_micro_suite()
    self.assertEqual(len(micro), 45)
    self.assertEqual(sum(1 for m in micro if m.prob_bytes is None), 31)
    chk = [m for m in micro if m.prob_bytes is not None and m.cert_bytes is not None]
    self.assertEqual(len(chk), 14)
    for m in chk:
      assert m.prob_bytes is not None and m.cert_bytes is not None
      self.assertTrue(fca.validate_prob_bytes(m.prob_bytes)[0], m.case_id)
      self.assertTrue(fca.validate_cert_bytes(m.prob_bytes, m.cert_bytes)[0], m.case_id)
      self.assertTrue(fca.validate_cert_semantics(m.prob_bytes, m.cert_bytes)[0], m.case_id)

  def test_diff_oracle_offline_on_manifest_dev(self) -> None:
    cases = diff_oracle.load_suite_cases(_THIS_DIR / "manifest_dev.json", limit=50)
    self.assertEqual(len(cases), 50)
    rep = diff_oracle.run_suite(cases, offline=True)
    self.assertEqual(rep["passed"], 50)
    self.assertEqual(rep["failed"], 0)
    self.assertEqual(rep["contradictions"], 0)


if __name__ == "__main__":
  unittest.main()
