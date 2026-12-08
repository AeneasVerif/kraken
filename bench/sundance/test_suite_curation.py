#!/usr/bin/env python3
"""Unit tests for Sundance benchmark curation, VCs, micro suite & disjoint split (`SUN-ROAD-3`)."""

from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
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

  def test_heldout_disjointness_exact_and_alpha_normalized(self) -> None:
    dev_data = json.loads((_THIS_DIR / "manifest_dev.json").read_text(encoding="utf-8"))
    dev_entries = dev_data["entries"]
    ho_entries = curate_smtlib.build_split_manifest("held-out")
    self.assertEqual(len(ho_entries), 2100)
    smt_ho = [e for e in ho_entries if e["s"] == "smt"]
    self.assertEqual(len(smt_ho), 1800)
    self.assertEqual(len(ho_entries) - len(smt_ho), 300)
    for th in curate_smtlib.THEORIES:
      rows = [e for e in smt_ho if e["theory"] == th]
      self.assertEqual(len(rows), 150)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "sat"), 75)
      self.assertEqual(sum(1 for r in rows if r["expected_status"] == "unsat"), 75)
    curate_smtlib.verify_disjoint(dev_entries, ho_entries)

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

  def test_export_leanqbe_vcs_and_gen_micro_suite(self) -> None:
    dev_vcs = vcs.export_split("dev")
    ho_vcs = vcs.export_split("held-out")
    self.assertEqual(len(dev_vcs), 80)
    self.assertEqual(len(ho_vcs), 300)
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
