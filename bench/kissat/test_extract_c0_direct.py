#!/usr/bin/env python3
"""Unit tests for Step-7 C0-direct split-TU extraction, fn-hash diffs, and canary ordering."""

import json
import os
import pathlib
import subprocess
import tempfile
import unittest

import sys

sys.dont_write_bytecode = True

THIS_DIR = pathlib.Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
KDIR = ROOT / "LeanQbe/T/Examples/Kissat"
sys.path.insert(0, str(THIS_DIR))

import check_canaries
import extract_c0_direct as ext


class ExtractC0DirectTest(unittest.TestCase):
    def test_target_resolution_and_defaults(self):
        self.assertEqual(
            ext.resolve_target_spec(KDIR, "fidelity"),
            ("Src.Full", "Src.Full", "kissatFns"),
        )
        self.assertEqual(
            ext.resolve_target_spec(KDIR, "fid"),
            ("Src.Full", "Src.Full", "kissatFns"),
        )
        with tempfile.TemporaryDirectory() as td:
            empty = pathlib.Path(td)
            self.assertEqual(ext.default_target_for_kdir(empty), "plain")
        with tempfile.TemporaryDirectory() as td:
            fake_src = pathlib.Path(td)
            (fake_src / "Src").mkdir()
            (fake_src / "Src" / "Full.lean").write_text("", encoding="utf-8")
            self.assertEqual(
                ext.resolve_target_spec(fake_src, "fidelity"),
                ("Src.Full", "Src.Full", "kissatFns"),
            )
            self.assertEqual(ext.default_target_for_kdir(fake_src), "fidelity")
        for obsolete in ("fidelity-step12", "fidelity-step6", "m8opt"):
            self.assertNotIn(obsolete, ext.ALL_TARGET_CHOICES)
            with self.assertRaises(KeyError):
                ext.resolve_target_spec(KDIR, obsolete)

    def test_fidelity_and_plain_fn_counts(self):
        fid_fns, _, _, sym = ext.load_fns_for_target(KDIR, "fidelity")
        self.assertEqual(sym, "kissatFns")
        self.assertEqual(len(fid_fns), 418)
        src_fns, src_mod, src_ns, src_sym = ext.load_fns_for_target(KDIR, "src-full")
        self.assertEqual((src_mod, src_ns, src_sym), ("Src.Full", "Src.Full", "kissatFns"))
        self.assertEqual(len(src_fns), 418)
        self.assertEqual(src_fns[0]["name"], "f64u_msb64")
        self.assertEqual(src_fns[-1]["name"], "kissat_solve_bytes")
        plain_fns, plain_mod, plain_ns, plain_sym = ext.load_fns_for_target(KDIR, "plain")
        self.assertEqual(
            (plain_mod, plain_ns, plain_sym),
            ("Src.PlainMode", "Src.PlainMode", "kissatCfgFns"),
        )
        self.assertEqual(len(plain_fns), 462)
        self.assertEqual(plain_fns[-2]["name"], "kissat_solve_bytes_plain")
        self.assertEqual(plain_fns[-1]["name"], "kissat_solve_bytes_cfg")

    def test_split_dir_stability_mtime_and_stale_cleanup(self):
        fns, _, _, sym = ext.load_fns_for_target(KDIR, "src-full")
        with tempfile.TemporaryDirectory() as td:
            sdir = pathlib.Path(td)
            stale = sdir / "src_ObsoleteLegacy.c"
            stale.write_text("/* stale */\n", encoding="utf-8")

            info1 = ext.emit_split_dir(fns, sdir, "src-full", sym)
            self.assertTrue(info1["written_hdr"])
            self.assertEqual(info1["tu_count"], 41)
            self.assertEqual(info1["removed_tus"], ["src_ObsoleteLegacy.c"])
            self.assertFalse(stale.exists())
            self.assertTrue((sdir / "kissat_common.h").is_file())
            self.assertTrue((sdir / "src_Src_Float64.c").is_file())
            self.assertTrue((sdir / "src_Src_Factor.c").is_file())
            self.assertTrue((sdir / "src_Src_Watch.c").is_file())

            hdoc = json.loads((sdir / "c0_fn_hashes.json").read_text(encoding="utf-8"))
            self.assertEqual(hdoc["fn_count"], 418)
            self.assertEqual(hdoc["tu_count"], info1["tu_count"])
            self.assertIn("kissat_factor_commit", hdoc["functions"])
            self.assertIn("kissat_sort_binary_watches", hdoc["functions"])

            hdr_ns = (sdir / "kissat_common.h").stat().st_mtime_ns
            fac_ns = (sdir / "src_Src_Factor.c").stat().st_mtime_ns

            # Second identical emit must preserve mtimes on all untouched files.
            info2 = ext.emit_split_dir(fns, sdir, "src-full", sym)
            self.assertFalse(info2["written_hdr"])
            self.assertEqual(info2["written_tus"], [])
            self.assertEqual((sdir / "kissat_common.h").stat().st_mtime_ns, hdr_ns)
            self.assertEqual((sdir / "src_Src_Factor.c").stat().st_mtime_ns, fac_ns)

            # Mutating one body inside Watch leaves kissat_common.h and Factor untouched.
            edited = [dict(f) for f in fns]
            for f in edited:
                if f["name"] == "kissat_sort_binary_watches":
                    f["text"] = f["text"].replace("{", "{ /* noop edit */ ", 1)
                    break
            info3 = ext.emit_split_dir(edited, sdir, "src-full", sym)
            self.assertFalse(info3["written_hdr"])
            self.assertEqual(info3["written_tus"], ["src_Src_Watch.c"])
            self.assertEqual((sdir / "kissat_common.h").stat().st_mtime_ns, hdr_ns)
            self.assertEqual((sdir / "src_Src_Factor.c").stat().st_mtime_ns, fac_ns)
            self.assertNotEqual(info3["c0_sha256"], info1["c0_sha256"])

    def test_diff_against_base_unchanged_and_single_fn_change(self):
        fns, _, _, _ = ext.load_fns_for_target(KDIR, "src-full")
        r = subprocess.run(
            ["git", "-C", str(ROOT), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
        )
        head_rev = r.stdout.strip()
        diff_same = ext.diff_against_base(fns, ROOT, "src-full", head_rev)
        self.assertTrue(diff_same["unchanged"])
        self.assertEqual(diff_same["changed_fns"], [])

        mutated = [dict(f) for f in fns]
        for f in mutated:
            if f["name"] == "kissat_factor_commit":
                f["text"] = f["text"].replace(";", "; /* delta */", 1)
                break
        diff_one = ext.diff_against_base(mutated, ROOT, "src-full", head_rev)
        self.assertFalse(diff_one["unchanged"])
        self.assertEqual(diff_one["changed_fns"], ["kissat_factor_commit"])
        self.assertEqual(diff_one["modified_fns"], ["kissat_factor_commit"])
        self.assertEqual(diff_one["added_fns"], [])
        self.assertEqual(diff_one["removed_fns"], [])
        self.assertIn("src_Src_Factor.c", diff_one["changed_tus"])

    def test_canary_priority_and_baseline_c0d_lookup(self):
        manifest = [
            {"file": "c08_walk.cnf", "family": "08_long_horizon"},
            {"file": "c02_miter.cnf", "family": "02_deep_miter"},
            {"file": "c01_php.cnf", "family": "01_php_bva"},
            {"file": "c11_bva.cnf", "family": "11_c11_regressions"},
        ]
        ordered_bva, fams_bva = check_canaries.prioritize_manifest(
            manifest, ["kissat_factor_commit"]
        )
        self.assertEqual(fams_bva, ["01_php_bva", "11_c11_regressions"])
        self.assertEqual([e["file"] for e in ordered_bva[:2]], ["c01_php.cnf", "c11_bva.cnf"])

        ordered_walk, fams_walk = check_canaries.prioritize_manifest(
            manifest, ["kissat_walk_effort"],
        )
        self.assertEqual(fams_walk[0], "08_long_horizon")
        self.assertEqual(ordered_walk[0]["file"], "c08_walk.cnf")

        base_runs = {
            "KissatFidelity_C4": {"status": 20, "conflicts": 42},
            "Plain_C3b": {"status": 20, "conflicts": 77},
        }
        self.assertEqual(
            check_canaries.lookup_baseline_run(base_runs, "KissatFidelity_C0d"),
            {"status": 20, "conflicts": 42},
        )
        self.assertEqual(
            check_canaries.lookup_baseline_run(base_runs, "Plain_C0d"),
            {"status": 20, "conflicts": 77},
        )
        self.assertIsNone(
            check_canaries.lookup_baseline_run({"KissatFidelity_C4": {}}, "Plain_C0d")
        )

    def test_optional_baseline_and_merge_schema(self):
        self.assertFalse(os.path.exists(os.path.join(ROOT, "bench", "kissat", "canary_baseline.json")))
        ns = type("Args", (), {
            "fuel": 1000, "work_bytes": 4096, "per_timeout": 5, "commit": "abc",
            "c11_only": False, "include_c11": False,
        })()
        doc = check_canaries.merge_baseline_doc(
            None,
            {
                "c01_php.cnf": {
                    "family": "01_php_bva",
                    "expected_gap": "",
                    "runs": {"KissatFidelity_C4": {"status": 20, "conflicts": 10}},
                }
            },
            [("KissatFidelity_C4", "/bin/true", True)],
            ns,
        )
        self.assertEqual(
            doc["canaries"]["c01_php.cnf"]["runs"]["KissatFidelity_C4"],
            {"status": 20, "conflicts": 10},
        )
        res = subprocess.run(
            ["timeout", "30", sys.executable, "-B", os.path.join(ROOT, "bench", "kissat", "check_canaries.py"), "--help"],
            capture_output=True, text=True, check=True,
        )
        self.assertIn("--baseline", res.stdout)


if __name__ == "__main__":
    unittest.main()
