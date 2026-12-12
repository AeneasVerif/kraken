#!/usr/bin/env python3
"""Unit tests for `scripts/dup_private_lemmas.py`."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import dup_private_lemmas as dpl  # noqa: E402


class TestDupPrivateLemmas(unittest.TestCase):
    """Covers parsing, alpha-renaming, purity filtering, and >= 3 file clustering."""

    def test_alpha_renaming_and_binder_normalization(self) -> None:
        src_a = """
private theorem add_ok_1 (a b : Nat) (h1 : a < b) (h2 : b < 10) : a < 10 := by omega
"""
        src_b = """
private lemma add_ok_2 {x : Nat} {y : Nat} : x < y → y < 10 → x < 10 := by omega
"""
        src_c = """
@[simp] private theorem add_ok_3 : ∀ (m n : Nat), m < n → n < 10 → m < 10 := by
  intro m n hm hn; omega
"""
        _, occ_a = dpl.analyze_source(src_a, "A.lean")
        _, occ_b = dpl.analyze_source(src_b, "B.lean")
        _, occ_c = dpl.analyze_source(src_c, "C.lean")
        self.assertEqual(len(occ_a), 1)
        self.assertEqual(len(occ_b), 1)
        self.assertEqual(len(occ_c), 1)
        self.assertEqual(occ_a[0].stmt_hash, occ_b[0].stmt_hash)
        self.assertEqual(occ_b[0].stmt_hash, occ_c[0].stmt_hash)
        self.assertEqual(occ_a[0].canonical, occ_b[0].canonical)

    def test_nested_quantifier_and_unused_vs_used_binder(self) -> None:
        src_1 = """
private theorem bv_list_1 (xs : List (BitVec 32)) :
    ∀ i, i < xs.length → (xs.getD i 0#32).toNat < 2 ^ 32 := by trivial
"""
        src_2 = """
private theorem bv_list_2 (ys : List (BitVec 32)) :
    ∀ k, k < ys.length -> (ys.getD k 0#32).toNat < 2 ^ 32 := by trivial
"""
        _, o1 = dpl.analyze_source(src_1, "F1.lean")
        _, o2 = dpl.analyze_source(src_2, "F2.lean")
        self.assertEqual(len(o1), 1)
        self.assertEqual(o1[0].stmt_hash, o2[0].stmt_hash)

    def test_distinct_statements_differ(self) -> None:
        src = """
private theorem lt_ab (a b : Nat) : a < b → a ≤ b := by omega
private theorem lt_ba (a b : Nat) : b < a → a ≤ b := by omega
private theorem bv32_eq (x : BitVec 32) : x.toNat < 2 ^ 32 := by omega
private theorem bv64_eq (x : BitVec 64) : x.toNat < 2 ^ 64 := by omega
"""
        _, occs = dpl.analyze_source(src, "Diff.lean")
        hashes = [o.stmt_hash for o in occs]
        self.assertEqual(len(hashes), 4)
        self.assertEqual(len(set(hashes)), 4)

    def test_purity_filter_rejects_domain_types_and_helpers(self) -> None:
        src = """
private theorem domain_mem (m : Mem 64) (a : BitVec 64) : read64 m a = 0#64 := by rfl
private theorem domain_helper (x : BitVec 32) : customHelper x = x := by rfl
private theorem domain_hdr (s : FullHdr) : s.oom = 0#32 := by rfl
private theorem pure_opt (o : Option Nat) (d : Nat) :
    o.isSome = true → o.getD d < o.getD d + 1 := by omega
private theorem pure_bv (x : BitVec 64) : (x + 1#64).toNat = (x.toNat + 1) % 2 ^ 64 := by
  exact BitVec.toNat_add x 1#64
"""
        raw_cnt, pure = dpl.analyze_source(src, "Filter.lean")
        self.assertEqual(raw_cnt, 5)
        self.assertEqual([o.name for o in pure], ["pure_opt", "pure_bv"])

    def test_comment_and_string_stripping(self) -> None:
        src = '''
/- nested /-
private theorem fake_nested (x : Nat) : x = x := rfl
-/ -/
-- private theorem fake_line (x : Nat) : x = x := rfl
private def s : String := "private theorem fake_str (x : Nat) : x = x := rfl"
private def rs : String := r#"private theorem fake_raw (x : Nat) : x = x := rfl"#
private def is (k : Nat) : String := s!"private theorem fake_interp {k} : Nat"
private theorem «real_one?» (n : Nat) : n + 0 = n := Nat.add_zero n
'''
        raw_cnt, pure = dpl.analyze_source(src, "Comments.lean")
        self.assertEqual(raw_cnt, 1)
        self.assertEqual([o.name for o in pure], ["real_one?"])

    def test_all_proofs_flag_parsing(self) -> None:
        args = dpl._parse_args(["--all-proofs"])
        self.assertTrue(args.all_proofs)
        self.assertIsNone(args.roots)
        self.assertIn("LeanQbe/T/Examples/Cpc", dpl.ALL_PROOF_ROOTS)
        self.assertIn("LeanQbe/T/Examples/GrindCheckers", dpl.ALL_PROOF_ROOTS)
        self.assertIn("LeanQbe/T/Examples/NumOpt", dpl.ALL_PROOF_ROOTS)

    def test_clustering_min_files_threshold_and_missing_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pdir = root / "ProofsA"
            pdir.mkdir(parents=True)
            # 3 occurrences in ONLY 2 distinct files (should NOT meet min_files=3).
            (pdir / "F1.lean").write_text(
                "private theorem t1 (x : Nat) : x + 0 = x := by omega\n"
                "private theorem t2 (y : Nat) : y + 0 = y := by omega\n",
                encoding="utf-8",
            )
            (pdir / "F2.lean").write_text(
                "private theorem t3 (z : Nat) : z + 0 = z := by omega\n"
                "private theorem only2 (n : Nat) : n * 1 = n := by omega\n",
                encoding="utf-8",
            )
            (pdir / "F3.lean").write_text(
                "private theorem only2b (m : Nat) : m * 1 = m := by omega\n"
                "private theorem c3 (a b : BitVec 32) : a.toNat < 2 ^ 32 := a.isLt\n",
                encoding="utf-8",
            )
            # Only 2 files for add_zero and mul_one so far -> 0 clusters at min_files=3.
            res2 = dpl.find_duplicate_clusters(root, ("ProofsA", "MissingProofs"), min_files=3)
            self.assertEqual(res2["cluster_count"], 0)
            self.assertEqual(res2["active_roots"], ["ProofsA"])

            # Add 3rd file matching add_zero -> 1 cluster!
            (pdir / "F4.lean").write_text(
                "private theorem t4 (k : Nat) : k + 0 = k := by omega\n",
                encoding="utf-8",
            )
            res3 = dpl.find_duplicate_clusters(root, ("ProofsA", "MissingProofs"), min_files=3)
            self.assertEqual(res3["cluster_count"], 1)
            cl = res3["clusters"][0]
            self.assertEqual(cl.file_count, 3)
            self.assertEqual(cl.occurrence_count, 4)

    def test_cli_json_on_tempdir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for idx in range(3):
                p = root / "R" / f"M{idx}.lean"
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(
                    f"private theorem p{idx} (v{idx} : Nat) : v{idx} < v{idx} + 1 := by omega\n",
                    encoding="utf-8",
                )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "dup_private_lemmas.py"),
                    "--root",
                    str(root),
                    "--roots",
                    "R",
                    "--json",
                ],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            data = json.loads(proc.stdout)
            self.assertEqual(data["cluster_count"], 1)
            self.assertEqual(data["clusters"][0]["file_count"], 3)


if __name__ == "__main__":
    unittest.main()
