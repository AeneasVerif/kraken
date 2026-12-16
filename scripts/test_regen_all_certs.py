#!/usr/bin/env python3
"""Unit and live-repo parity tests for `scripts/regen_all_certs.py` (`P0-07`)."""

from __future__ import annotations

import json
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import regen_all_certs as rac  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent


def _stage_minimal_kissat_repo(dst: Path) -> None:
    """Copy the lightweight Kissat metadata/Oracle/Build/DetReloc files needed for `--check`."""
    rel_dirs = [
        "LeanQbe/T/Examples/Kissat/Build/Oracle",
        "LeanQbe/T/Examples/Kissat/Build/Amd64",
        "LeanQbe/T/Examples/Kissat/Build/Arm64",
    ]
    for rd in rel_dirs:
        shutil.copytree(REPO_ROOT / rd, dst / rd)
    inl_dst = dst / "LeanQbe/T/Examples/Kissat/Build/Inl"
    inl_dst.mkdir(parents=True, exist_ok=True)
    for sp in (REPO_ROOT / "LeanQbe/T/Examples/Kissat/Build/Inl").glob("CrossOracleS*.lean"):
        shutil.copy2(sp, inl_dst / sp.name)

    single_files = [
        "LeanQbe/T/Examples/Kissat/Src/Full.lean",
        "LeanQbe/T/Examples/Kissat/BaseHub.lean",
        "LeanQbe/T/Examples/Kissat/DetReloc/Cfg.lean",
        "LeanQbe/T/Examples/Kissat/DetReloc/All.lean",
        *[
            str(sp.relative_to(REPO_ROOT))
            for sp in sorted(
                (REPO_ROOT / "LeanQbe/T/Examples/Kissat/DetReloc").glob("Check*.lean")
            )
        ],
        "LeanQbe/T/Amd64/KissatFidelityObj.lean",
        "LeanQbe/T/Arm64/KissatFidelityObj.lean",
        *[f"LeanQbe/T/Amd64/KissatFidelityObjS{i}.lean" for i in range(8)],
        *[f"LeanQbe/T/Arm64/KissatFidelityObjS{i}.lean" for i in range(8)],
    ]
    for sf in single_files:
        p = dst / sf
        p.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_ROOT / sf, p)


class RegenAllCertsTest(unittest.TestCase):
    """Covers live-repo byte identity, dual-arch parity guards, drift detection, and regen."""

    def test_live_repo_check_and_20_file_byte_identity(self) -> None:
        self.assertEqual(rac.main(["--root", str(REPO_ROOT), "--check"]), 0)
        planned = rac.plan_fidelity_obj_files(REPO_ROOT)
        self.assertEqual(len(planned), 20)
        for rel, content in planned:
            disk = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(content, disk, msg=f"byte mismatch on {rel}")

    def test_detects_oracle_build_cross_and_hub_parity_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            _stage_minimal_kissat_repo(tdir)
            self.assertEqual(rac.run_all_checks(tdir), 0)

            # 1. Dual-arch heavy_fns `exclude` mismatch between Amd64 and Arm64
            arm_deduce = tdir / "LeanQbe/T/Examples/Kissat/Build/Arm64/Deduce.lean"
            orig_deduce = arm_deduce.read_text(encoding="utf-8")
            mut_deduce = re.sub(r"\(exclude\s*:=\s*\[.*?\]\)", "", orig_deduce, count=1, flags=re.S)
            self.assertNotEqual(mut_deduce, orig_deduce)
            arm_deduce.write_text(mut_deduce, encoding="utf-8")
            errs = rac.check_kissat_dual_oracle_and_build_parity(tdir)
            self.assertTrue(any("heavy_fns `exclude` mismatch" in e for e in errs), errs)
            arm_deduce.write_text(orig_deduce, encoding="utf-8")

            # 2. Stale orphan fn_cert! leaf on disk + clean_stale_heavy_fn_files auto-pruning
            orphan = (
                tdir
                / "LeanQbe/T/Examples/Kissat/Build/Amd64/Deduce/KissatObsoleteHeavyFn.lean"
            )
            orphan.write_text("module\n", encoding="utf-8")
            errs = rac.check_kissat_dual_oracle_and_build_parity(tdir)
            self.assertTrue(any("on-disk fn_cert! leaves" in e for e in errs), errs)
            pruned = rac.clean_stale_heavy_fn_files(tdir, dry_run=False)
            self.assertEqual(pruned, 1)
            self.assertFalse(orphan.exists())

            # 3. Dead unused `cd_*` definition in CrossOracleS00.lean
            s00 = tdir / "LeanQbe/T/Examples/Kissat/Build/Inl/CrossOracleS00.lean"
            orig_s00 = s00.read_text(encoding="utf-8")
            s00.write_text(
                orig_s00.replace(
                    "end LeanQbe.T.CrossOracleS00",
                    "@[expose] def cd_x64_kissat_ghost_unused : List Nat := [6, 0]\n\n"
                    "end LeanQbe.T.CrossOracleS00",
                ),
                encoding="utf-8",
            )
            errs = rac.check_kissat_dual_oracle_and_build_parity(tdir)
            self.assertTrue(any("unused dead definition" in e for e in errs), errs)
            s00.write_text(orig_s00, encoding="utf-8")

            # 4. BaseHub.lean missing a CrossOracle shard import
            hub = tdir / "LeanQbe/T/Examples/Kissat/BaseHub.lean"
            orig_hub = hub.read_text(encoding="utf-8")
            hub.write_text(
                orig_hub.replace(
                    "public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS62\n", ""
                ),
                encoding="utf-8",
            )
            errs = rac.check_kissat_dual_oracle_and_build_parity(tdir)
            self.assertTrue(any("BaseHub.lean CrossOracle imports" in e for e in errs), errs)
            hub.write_text(orig_hub, encoding="utf-8")

    def test_detects_fidelity_obj_drift_and_regenerates_shifted_heavy_splits(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            _stage_minimal_kissat_repo(tdir)

            # Mutate KissatFidelityObjS1 -> caught by --check, repaired by --stage kissat-fidelity-obj
            s1 = tdir / "LeanQbe/T/Amd64/KissatFidelityObjS1.lean"
            s1.write_text(s1.read_text(encoding="utf-8") + "-- drift\n", encoding="utf-8")
            self.assertEqual(rac.main(["--root", str(tdir), "--check"]), 1)
            self.assertEqual(
                rac.main(
                    [
                        "--root",
                        str(tdir),
                        "--out-dir",
                        str(tdir),
                        "--stage",
                        "kissat-fidelity-obj",
                    ]
                ),
                0,
            )
            self.assertEqual(rac.main(["--root", str(tdir), "--check"]), 0)

            # Simulate a compiler optimization making `kissat_arena_next` heavy on BOTH ISAs!
            for arch_dir in ("Amd64", "Arm64"):
                arena_seg = tdir / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Arena.lean"
                arena_seg.write_text(
                    arena_seg.read_text(encoding="utf-8").replace(
                        "(pruneExt := true)",
                        '(pruneExt := true)\n  (exclude := ["kissat_arena_next"])',
                    ),
                    encoding="utf-8",
                )
                heavy_leaf = (
                    tdir
                    / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Arena/KissatArenaNext.lean"
                )
                heavy_leaf.parent.mkdir(parents=True, exist_ok=True)
                heavy_leaf.write_text("module\nset_option autoImplicit false\n", encoding="utf-8")

            # Old KissatFidelityObjS0/Master now fail --check until kissat-fidelity-obj runs!
            self.assertEqual(rac.main(["--root", str(tdir), "--check"]), 1)
            self.assertEqual(
                rac.main(
                    [
                        "--root",
                        str(tdir),
                        "--out-dir",
                        str(tdir),
                        "--stage",
                        "kissat-fidelity-obj",
                    ]
                ),
                0,
            )
            self.assertEqual(rac.main(["--root", str(tdir), "--check"]), 0)
            s0_new = (tdir / "LeanQbe/T/Amd64/KissatFidelityObjS0.lean").read_text(
                encoding="utf-8"
            )
            self.assertIn("Amd64.Arena.KissatArenaNext.cert", s0_new)
            self.assertIn("import LeanQbe.T.MainChunkHints", s0_new)
            self.assertIn("hints_take_drop_cons", s0_new)

    def test_detects_detreloc_accounting_and_hint_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            _stage_minimal_kissat_repo(tdir)

            # Stale hint arm in Check01.lean
            c01 = tdir / "LeanQbe/T/Examples/Kissat/DetReloc/Check01.lean"
            orig_c01 = c01.read_text(encoding="utf-8")
            if re.search(r"def shard01Hints\s*:\s*Sym\s*→\s*BlockHints\s*:=", orig_c01):
                mut_c01 = re.sub(
                    r"def shard01Hints\s*:\s*Sym\s*→\s*BlockHints\s*:=\s*\n\s*[^\n]+",
                    'def shard01Hints : Sym → BlockHints\n  | "kissat_deleted_fn" => .empty\n  | _ => .empty',
                    orig_c01,
                    count=1,
                )
            else:
                mut_c01 = re.sub(
                    r"(def shard01Hints\s*:\s*Sym\s*→\s*BlockHints\s*\n)",
                    r'\g<1>  | "kissat_deleted_fn" => .empty\n',
                    orig_c01,
                    count=1,
                )
            self.assertNotEqual(mut_c01, orig_c01)
            c01.write_text(mut_c01, encoding="utf-8")
            errs = rac.check_kissat_detreloc_parity(tdir)
            self.assertTrue(any("stale BlockHints arm" in e for e in errs), errs)
            c01.write_text(orig_c01, encoding="utf-8")

            # Count mismatch in All.lean
            all_p = tdir / "LeanQbe/T/Examples/Kissat/DetReloc/All.lean"
            orig_all = all_p.read_text(encoding="utf-8")
            mut_all = re.sub(
                r"(kissatShardSubsets_count\s*:.*?=\s*)\d+(\s*:=)",
                r"\g<1>999\g<2>",
                orig_all,
                count=1,
                flags=re.S,
            )
            self.assertNotEqual(mut_all, orig_all)
            all_p.write_text(mut_all, encoding="utf-8")
            errs = rac.check_kissat_detreloc_parity(tdir)
            self.assertTrue(any("kissatShardSubsets_count" in e for e in errs), errs)
            all_p.write_text(orig_all, encoding="utf-8")

    def test_merge_profiles_and_dry_run_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            px = tdir / "profile_x64.json"
            pa = tdir / "profile_arm64.json"
            pm = tdir / "profile_merged.json"
            px.write_text(
                json.dumps(
                    [
                        {"name": "fn_a", "bound": 128, "flat_size": 1050},
                        {"name": "fn_b", "bound": 64, "flat_size": 820},
                    ]
                ),
                encoding="utf-8",
            )
            pa.write_text(
                json.dumps(
                    [
                        {"name": "fn_a", "bound": 96, "flat_size": 980},
                        {"name": "fn_b", "bound": 112, "flat_size": 1120},
                    ]
                ),
                encoding="utf-8",
            )
            rac.merge_profiles_json(px, pa, pm)
            merged = json.loads(pm.read_text(encoding="utf-8"))
            self.assertEqual(
                merged,
                [
                    {"name": "fn_a", "bound": 128, "flat_size": 1050},
                    {"name": "fn_b", "bound": 112, "flat_size": 1120},
                ],
            )
            self.assertEqual(
                rac.main(["--root", str(REPO_ROOT), "--stage", "all", "--dry-run"]),
                0,
            )

    def test_check_oracle_driver_parity_catches_bootstrap_and_bound_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            drv = tdir / "LeanQbeTest/T/SegCertOracleDriver.lean"
            drv.parent.mkdir(parents=True, exist_ok=True)
            drv.write_text(
                (REPO_ROOT / "LeanQbeTest/T/SegCertOracleDriver.lean").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            for arch_dir in ("Amd64", "Arm64"):
                lp = tdir / f"LeanQbe/T/Examples/Vibesat/Link/{arch_dir}.lean"
                lp.parent.mkdir(parents=True, exist_ok=True)
                lp.write_text(
                    (REPO_ROOT / f"LeanQbe/T/Examples/Vibesat/Link/{arch_dir}.lean").read_text(
                        encoding="utf-8"
                    ),
                    encoding="utf-8",
                )
            self.assertEqual(rac.check_oracle_driver_parity(tdir), [])

            # Inject a forbidden Build/Oracle import -> caught immediately
            orig_drv = drv.read_text(encoding="utf-8")
            drv.write_text(
                "import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core\n" + orig_drv,
                encoding="utf-8",
            )
            errs = rac.check_oracle_driver_parity(tdir)
            self.assertTrue(any("forbidden bootstrap import" in e for e in errs), errs)

            # Inject a Vibesat guestBound mismatch -> caught immediately
            drv.write_text(orig_drv.replace(":= 1048", ":= 9999"), encoding="utf-8")
            errs2 = rac.check_oracle_driver_parity(tdir)
            self.assertTrue(any("vibesatX64GuestBound" in e for e in errs2), errs2)


if __name__ == "__main__":
    unittest.main()
