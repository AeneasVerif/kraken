#!/usr/bin/env python3
"""Unit tests for `scripts/gen_native_sharded.py` and `scripts/manifests/flint_native.json`."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

_SCRIPT_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _SCRIPT_DIR.parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import gen_native_sharded as gns  # noqa: E402


class TestGenNativeSharded(unittest.TestCase):
    manifest_path = _REPO_ROOT / "scripts" / "manifests" / "flint_native.json"

    def test_flint_manifest_loads_all_four_targets(self) -> None:
        threshold, targets = gns.load_manifest(self.manifest_path)
        self.assertEqual(threshold, 6000)
        by_id = {t.id: t for t in targets}
        self.assertEqual(
            list(by_id.keys()),
            ["FlintCaCert", "FlintArf", "FlintQqbar", "FlintQqbarRoots", "FlintCalcium"],
        )

        cacert = by_id["FlintCaCert"]
        self.assertTrue(cacert.enabled)
        self.assertEqual(cacert.fn_count, 45)
        self.assertFalse(cacert.multi_file_image)
        self.assertEqual(len(cacert.lifted_specs), 1)

        arf = by_id["FlintArf"]
        self.assertTrue(arf.enabled)
        self.assertEqual(arf.fn_count, 102)
        self.assertEqual(len(arf.slices), 19)
        self.assertEqual(len(arf.image_groups), 7)
        self.assertFalse(arf.multi_file_image)
        self.assertEqual(len(arf.lifted_specs), 6)

        qqbar = by_id["FlintQqbar"]
        self.assertTrue(qqbar.enabled)
        self.assertEqual(qqbar.fn_count, 289)
        self.assertTrue(qqbar.multi_file_image)
        self.assertEqual(qqbar.max_bound, 4096)
        self.assertEqual(len(qqbar.lifted_specs), 10)

        for tid, expected_fns in [
            ("FlintQqbarRoots", 326),
            ("FlintCalcium", 491),
        ]:
            t = by_id[tid]
            self.assertFalse(t.enabled)
            self.assertEqual(t.fn_count, expected_fns)
            self.assertTrue(t.multi_file_image)
            self.assertEqual(t.max_bound, 4096)

        for t in targets:
            for a, b in t.slices:
                self.assertLessEqual(b - a, 20, f"{t.id}: slice [{a}..{b}) exceeds 20 fns")
            self.assertEqual(t.slices[0][0], 0)
            self.assertEqual(t.slices[-1][1], t.fn_count)

    def test_all_four_targets_render_and_validate(self) -> None:
        selected, files = gns.build_plan(
            self.manifest_path,
            _REPO_ROOT,
            arches=("amd64", "arm64"),
            include_disabled=True,
        )
        self.assertEqual(len(selected), 5)
        paths = {rel for rel, _ in files}

        # FlintCaCert & FlintArf use single-file Flat.lean; larger targets use batched FlatB* + Flat.lean.
        self.assertIn("LeanQbe/T/Examples/Flint/Build/CaCert/Flat.lean", paths)
        self.assertNotIn("LeanQbe/T/Examples/Flint/Build/CaCert/FlatB0.lean", paths)
        self.assertIn("LeanQbe/T/Examples/Flint/Build/Arf/Flat.lean", paths)
        self.assertNotIn("LeanQbe/T/Examples/Flint/Build/Arf/FlatB0.lean", paths)
        for sub in ("Qqbar", "QqbarRoots", "Calcium"):
            self.assertIn(f"LeanQbe/T/Examples/Flint/Build/{sub}/FlatB0.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Build/{sub}/Flat.lean", paths)

        for name in (
            "NativeFlintCaCert",
            "NativeFlintArf",
            "NativeFlintQqbar",
        ):
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Bounds.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/Bounds.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/SBatch00.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/SBatch00.lean", paths)
            self.assertNotIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Seg00.lean", paths)
            self.assertNotIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Sk0.lean", paths)
            self.assertNotIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Sort0.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Cert.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/Cert.lean", paths)

        for name in (
            "NativeFlintQqbarRoots",
            "NativeFlintCalcium",
        ):
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Bounds.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/Bounds.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Cert.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/Cert.lean", paths)
            self.assertIn(f"LeanQbe/T/Examples/Flint/Amd64/{name}/Sort0.lean", paths)
            self.assertNotIn(f"LeanQbe/T/Examples/Flint/Arm64/{name}/Sort0.lean", paths)

    def test_determinism_and_idempotent_write_check(self) -> None:
        _, files1 = gns.build_plan(self.manifest_path, _REPO_ROOT, include_disabled=True)
        _, files2 = gns.build_plan(self.manifest_path, _REPO_ROOT, include_disabled=True)
        self.assertEqual(files1, files2)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            rc_w1 = gns.main(
                ["--manifest", str(self.manifest_path), "--root", str(tmp_root), "--write"]
            )
            self.assertEqual(rc_w1, 0)
            rc_chk1 = gns.main(
                ["--manifest", str(self.manifest_path), "--root", str(tmp_root), "--check"]
            )
            self.assertEqual(rc_chk1, 0)

            # Second write is a complete no-op.
            _, files_arf = gns.build_plan(self.manifest_path, tmp_root)
            changed, diffs = gns.apply_plan(tmp_root, files_arf, write=True)
            self.assertEqual(changed, 0)
            self.assertEqual(diffs, [])

            # Mutating one generated file makes `--check` fail.
            probe = tmp_root / "LeanQbe/T/Examples/Flint/Amd64/NativeFlintArf.lean"
            probe.write_text(probe.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            rc_chk2 = gns.main(
                ["--manifest", str(self.manifest_path), "--root", str(tmp_root), "--check"]
            )
            self.assertEqual(rc_chk2, 1)

    def test_live_repo_check_passes(self) -> None:
        rc = gns.main(["--manifest", str(self.manifest_path), "--root", str(_REPO_ROOT), "--check"])
        self.assertEqual(rc, 0)

    def test_arch_filter_cli(self) -> None:
        _, x64_files = gns.build_plan(self.manifest_path, _REPO_ROOT, arches=("amd64",))
        _, arm_files = gns.build_plan(self.manifest_path, _REPO_ROOT, arches=("arm64",))
        self.assertTrue(any("/Amd64/" in rel for rel, _ in x64_files))
        self.assertFalse(any("/Arm64/" in rel for rel, _ in x64_files))
        self.assertTrue(any("/Arm64/" in rel for rel, _ in arm_files))
        self.assertFalse(any("/Amd64/" in rel for rel, _ in arm_files))

    def test_partition_profiled_slices_isolates_heavy_fns(self) -> None:
        dirs = [40, 50, 220, 30, 30, 150, 60, 60]
        tflats = [20, 25, 140, 15, 15, 130, 30, 30]
        slices = gns.partition_profiled_slices(
            dirs, tflats, max_seg_dirs=100, max_seg_fns=4, heavy_tflat=120, heavy_dirs=200
        )
        self.assertEqual(slices, ((0, 2), (2, 3), (3, 5), (5, 6), (6, 7), (7, 8)))

    def test_auto_slicer_and_weighted_image_groups(self) -> None:
        # Minimax contiguous partitioner balances skewed segment weights.
        grps = gns.partition_weighted_groups([100, 100, 100, 500, 150, 150], 3)
        self.assertEqual(grps, ((0, 1, 2), (3,), (4, 5)))
        self.assertEqual([sum([100, 100, 100, 500, 150, 150][i] for i in g) for g in grps], [300, 500, 300])

        # auto_partition_weights isolates heavy fns, marks staged segs, and balances groups.
        weights = [60, 70, 240, 80, 175, 50, 50, 310]
        slices, img_grps, staged = gns.auto_partition_weights(
            weights,
            max_seg_dirs=260,
            max_seg_fns=4,
            heavy_fn_dirs=200,
            staged_fn_dirs=170,
            n_image_shards=3,
        )
        self.assertEqual(slices, ((0, 2), (2, 3), (3, 5), (5, 7), (7, 8)))
        self.assertEqual(staged, frozenset({1, 2, 4}))
        self.assertEqual(len(img_grps), 3)
        self.assertEqual([x for g in img_grps for x in g], list(range(len(slices))))

        # Manifest-driven fn_weights auto-slicer emits `(staged := true)` on heavy Seg* files.
        with tempfile.TemporaryDirectory() as tmp:
            mf = Path(tmp) / "auto.json"
            mf.write_text(
                json.dumps(
                    {
                        "kind": "dual_arch_native_sharded",
                        "targets": [
                            {
                                "id": "AutoDemo",
                                "enabled": True,
                                "stem": "autoDemo",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.AutoDemo",
                                "native_name": "NativeAutoDemo",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": len(weights),
                                "fn_weights": weights,
                                "max_seg_dirs": 260,
                                "heavy_fn_dirs": 200,
                                "staged_fn_dirs": 170,
                                "image_shards": 3,
                                "multi_file_image": False,
                                "exports": ["mag_cmp"],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            _, files = gns.build_plan(mf, Path(tmp))
            by_path = dict(files)
            self.assertNotIn("(staged := true)", by_path["LeanQbe/T/Amd64/Examples/NativeAutoDemo/Seg00.lean"])
            self.assertIn("(staged := true)", by_path["LeanQbe/T/Amd64/Examples/NativeAutoDemo/Seg01.lean"])
            self.assertIn("(staged := true)", by_path["LeanQbe/T/Arm64/Examples/NativeAutoDemo/Seg04.lean"])

    def test_tuned_flint_disabled_targets_sharding_and_dry_run_invariants(self) -> None:
        _, targets = gns.load_manifest(self.manifest_path, repo_root=_REPO_ROOT)
        by_id = {t.id: t for t in targets}

        expected_sharding = {
            "FlintCaCert": (6, 2, 2, 3, 0, 2, "live", False),
            "FlintArf": (7, 2, 2, 4, 0, 2, "live", False),
            "FlintQqbar": (16, 0, 1, 1, 0, 4, "live", True),
            "FlintQqbarRoots": (16, 8, 8, 16, 8, 0, "precomputed", False),
            "FlintCalcium": (24, 12, 12, 24, 16, 0, "precomputed", False),
        }
        for tid, (n_img, sk, enc, chk, sort_sh, n_sbatch, hmode, inl_sk) in expected_sharding.items():
            t = by_id[tid]
            self.assertEqual(len(t.image_groups), n_img, tid)
            self.assertEqual(
                (
                    t.sk_files,
                    t.enc_files,
                    t.chk_files,
                    t.x64_sort_shards,
                    len(t.seg_batch_groups),
                    t.hints_mode,
                    t.inline_sk_into_meta,
                ),
                (sk, enc, chk, sort_sh, n_sbatch, hmode, inl_sk),
                tid,
            )

        # Verify heavy functions in FlintCalcium are isolated into 1-fn staged Seg* shards.
        calc = by_id["FlintCalcium"]
        calc_ws = gns.resolve_module_fn_weights(_REPO_ROOT, calc.src_mod, calc.src_mod_sym)
        self.assertEqual(len(calc_ws), calc.fn_count)
        idx_by_name = {nm: idx for idx, (nm, _) in enumerate(calc_ws)}
        slice_by_fn = {a: (si, b - a) for si, (a, b) in enumerate(calc.slices) if b - a == 1}
        for heavy_nm in (
            "arf_bi_shr_rnd",
            "arf_add_err",
            "arf_div_err",
            "fmpz_poly_gcd_modular",
            "qqbar_aberth_isolate_all",
            "fmpz_mpoly_divrem_ideal_monic",
            "ca_log",
            "ca_mat_det",
        ):
            fn_idx = idx_by_name[heavy_nm]
            self.assertIn(fn_idx, slice_by_fn, f"{heavy_nm} should be isolated in a 1-fn Seg*")
            si, width = slice_by_fn[fn_idx]
            self.assertEqual(width, 1)
            self.assertIn(si, calc.staged_segs, f"{heavy_nm} Seg{si:02d} should be staged")

        # Verify dry-run generation + strict invariant checks across all 4 targets & both arches.
        _, all_files = gns.build_plan(
            self.manifest_path, _REPO_ROOT, arches=("amd64", "arm64"), include_disabled=True
        )
        gns.validate_generated_files(all_files)
        for rel, content in all_files:
            lines = content.splitlines()
            self.assertLess(len(lines), 1500, f"{rel}: {len(lines)} LOC >= 1500")
            for ln in lines:
                self.assertLessEqual(len(ln), 100, f"{rel}: line exceeds 100 cols")

        # Verify --profile-slices CLI exits 0 cleanly.
        rc = gns.main(
            ["--manifest", str(self.manifest_path), "--root", str(_REPO_ROOT), "--include-disabled", "--profile-slices"]
        )
        self.assertEqual(rc, 0)

    def test_single_file_qbe_realize_and_inline_sort_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mf = Path(tmp) / "custom.json"
            mf.write_text(
                json.dumps(
                    {
                        "kind": "dual_arch_native_sharded",
                        "default_shard_dir_threshold": 6000,
                        "targets": [
                            {
                                "id": "SmallAuto",
                                "enabled": True,
                                "stem": "smallAuto",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.SmallAuto",
                                "native_name": "NativeSmallAuto",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": 30,
                                "est_dirs_x64": 1800,
                                "est_dirs_arm64": 1600,
                                "seg_size": 15,
                                "multi_file_image": "auto",
                                "exports": ["mag_cmp"],
                            },
                            {
                                "id": "InlineSort",
                                "enabled": True,
                                "stem": "inlineSort",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.InlineSort",
                                "native_name": "NativeInlineSort",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": 12,
                                "est_dirs_x64": 7000,
                                "est_dirs_arm64": 6500,
                                "seg_size": 12,
                                "multi_file_image": "auto",
                                "x64_sort_shards": 0,
                                "x64_sort_slices": 4,
                                "exports": ["mag_cmp"],
                            },
                        ],
                    }
                ),
                encoding="utf-8",
            )
            _, files = gns.build_plan(mf, Path(tmp))
            by_path = dict(files)

            # SmallAuto stays below 6000 -> single-file `qbe_realize (cert := ...)`.
            small_x64 = by_path["LeanQbe/T/Amd64/Examples/NativeSmallAuto.lean"]
            self.assertIn("qbe_realize flintMagUnit", small_x64)
            self.assertIn("(cert := smallAutoX64Cert)", small_x64)
            self.assertIn("#assert_std3 smallAutoReal", small_x64)
            self.assertNotIn("LeanQbe/T/Amd64/Examples/NativeSmallAuto/Meta.lean", by_path)

            # InlineSort exceeds 6000 with 1 shard & x64_sort_shards=0 -> inline sortSlices.
            meta_x64 = by_path["LeanQbe/T/Amd64/Examples/NativeInlineSort/Meta.lean"]
            self.assertIn("(sortSlices := 4)", meta_x64)
            self.assertNotIn("deferSorted", meta_x64)
            self.assertNotIn("LeanQbe/T/Amd64/Examples/NativeInlineSort/Sort0.lean", by_path)
            top_x64 = by_path["LeanQbe/T/Amd64/Examples/NativeInlineSort.lean"]
            self.assertIn("subst hds", top_x64)
            self.assertNotIn("rcases hds", top_x64)
            cert_x64 = by_path["LeanQbe/T/Amd64/Examples/NativeInlineSort/Cert.lean"]
            self.assertNotIn("List.append_assoc", cert_x64)

    def test_live_hints_coalesced_batches_and_inline_sk_modes(self) -> None:
        weights = [60, 70, 240, 80, 175, 50, 50, 310]
        with tempfile.TemporaryDirectory() as tmp:
            mf = Path(tmp) / "coalesced.json"
            mf.write_text(
                json.dumps(
                    {
                        "kind": "dual_arch_native_sharded",
                        "targets": [
                            {
                                "id": "CoalDemo",
                                "enabled": True,
                                "stem": "coalDemo",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.CoalDemo",
                                "native_name": "NativeCoalDemo",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": len(weights),
                                "fn_weights": weights,
                                "max_seg_dirs": 260,
                                "heavy_fn_dirs": 200,
                                "staged_fn_dirs": 170,
                                "image_shards": 4,
                                "multi_file_image": True,
                                "hints_live": True,
                                "legacy_hint_slices_arm64": [2],
                                "seg_group_size": 3,
                                "inline_sk_into_meta": True,
                                "enc_files": 1,
                                "chk_files": 2,
                                "x64_sort_shards": 4,
                                "x64_sort_files": 2,
                                "exports": ["mag_cmp"],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            _, files = gns.build_plan(mf, Path(tmp))
            by_path = dict(files)

            # Bounds: Amd64 emits zero Hints literals; Arm64 emits only legacy slice 2.
            x64_bounds = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/Bounds.lean"]
            self.assertNotIn("allHints", x64_bounds)
            self.assertNotIn("hints{idx}", x64_bounds)
            arm_bounds = by_path["LeanQbe/T/Arm64/Examples/NativeCoalDemo/Bounds.lean"]
            self.assertIn("meta import LeanQbe.T.Spill", arm_bounds)
            self.assertIn("legacySlices", arm_bounds)

            # SBatch* replaces Seg* and applies maxRecDepth only to staged slices.
            self.assertIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/SBatch00.lean", by_path)
            self.assertIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/SBatch01.lean", by_path)
            self.assertNotIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/Seg00.lean", by_path)
            x64_sb0 = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/SBatch00.lean"]
            self.assertIn("meta import LeanQbe.T.MainHints", x64_sb0)
            self.assertIn("(hints := live)", x64_sb0)
            self.assertIn("set_option maxRecDepth 2048 in", x64_sb0)
            arm_sbatches = (
                by_path["LeanQbe/T/Arm64/Examples/NativeCoalDemo/SBatch00.lean"]
                + by_path["LeanQbe/T/Arm64/Examples/NativeCoalDemo/SBatch01.lean"]
            )
            self.assertIn("(hints := hints2)", arm_sbatches)
            self.assertIn("(hints := live)", arm_sbatches)

            # inline_sk_into_meta retires Sk*, inlines sketches in Meta, moves abiClean to Chk*.
            self.assertNotIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/Sk0.lean", by_path)
            x64_meta = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/Meta.lean"]
            self.assertIn("x64_sketch_shard sk0 := ds0", x64_meta)
            x64_chk0 = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/Chk0.lean"]
            self.assertIn("public theorem abiClean_ds0", x64_chk0)
            self.assertIn("public theorem noBareRel_ds0", x64_chk0)
            arm_chk0 = by_path["LeanQbe/T/Arm64/Examples/NativeCoalDemo/Chk0.lean"]
            self.assertIn("public theorem noLitAddr_ds0", arm_chk0)

            # x64_sort_files coalesces 4 sort shards into 2 Sort* files.
            self.assertIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/Sort0.lean", by_path)
            self.assertIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/Sort1.lean", by_path)
            self.assertNotIn("LeanQbe/T/Amd64/Examples/NativeCoalDemo/Sort2.lean", by_path)
            sort0 = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/Sort0.lean"]
            self.assertIn("x64_sorted_shard sort0 := coalDemoMeta at 0 of 4", sort0)
            self.assertIn("x64_sorted_shard sort1 := coalDemoMeta at 1 of 4", sort0)
            lit = by_path["LeanQbe/T/Amd64/Examples/NativeCoalDemo/Lit.lean"]
            self.assertIn("[sort0, sort1, sort2, sort3]", lit)
            self.assertNotIn("Sort2", lit)

    def test_validation_rejects_bad_manifests_and_firewall_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.json"
            bad.write_text(
                json.dumps(
                    {
                        "kind": "dual_arch_native_sharded",
                        "targets": [
                            {
                                "id": "BadSlice",
                                "stem": "bad",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.Bad",
                                "native_name": "NativeBad",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": 30,
                                "slices": [[0, 10], [12, 30]],
                                "exports": ["mag_cmp"],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "non-contiguous slices"):
                gns.load_manifest(bad)

            bad_spec = Path(tmp) / "bad_spec.json"
            bad_spec.write_text(
                json.dumps(
                    {
                        "kind": "dual_arch_native_sharded",
                        "targets": [
                            {
                                "id": "BadSpec",
                                "stem": "bad",
                                "build_ns": "LeanQbe.T.Examples.Flint.Build.Bad",
                                "native_name": "NativeBad",
                                "src_mod": "LeanQbe.T.Examples.Flint.Src.Mag",
                                "src_mod_sym": "flintMagMod",
                                "unit_mod": "LeanQbe.T.Examples.Flint.Proofs.MagUnit",
                                "unit_sym": "flintMagUnit",
                                "fn_count": 30,
                                "exports": ["mag_cmp"],
                                "lifted_specs": [
                                    {
                                        "name": "oops",
                                        "fn": "not_exported",
                                        "abi": "a",
                                        "dom": "d",
                                        "post": "p",
                                        "call_spec": "s",
                                    }
                                ],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "unexported"):
                gns.load_manifest(bad_spec)

        # Firewall validator unit checks
        base_ok = "module\nset_option autoImplicit false\n"
        with self.assertRaisesRegex(ValueError, "H1"):
            gns.validate_generated_files(
                [("LeanQbe/T/Examples/Flint/Build/X/Flat.lean", base_ok + "meta import LeanQbe.T.MainHints\n")]
            )
        with self.assertRaisesRegex(ValueError, "cross-arch"):
            gns.validate_generated_files(
                [("LeanQbe/T/Amd64/Examples/NativeX/Cert.lean", base_ok + "import LeanQbe.T.Arm64.Isa\n")]
            )
        with self.assertRaisesRegex(ValueError, "assert_std3"):
            gns.validate_generated_files(
                [("LeanQbe/T/Amd64/Examples/NativeX.lean", base_ok)]
            )
        with self.assertRaisesRegex(ValueError, "line width"):
            gns.validate_generated_files(
                [("LeanQbe/T/Amd64/Examples/NativeX/Cert.lean", base_ok + ("x" * 101) + "\n")]
            )
        with self.assertRaisesRegex(ValueError, "trailing whitespace"):
            gns.validate_generated_files(
                [("LeanQbe/T/Amd64/Examples/NativeX/Cert.lean", base_ok + "def x := 1 \n")]
            )

    def test_prefix_reuse_brep_rur_nfp_manifest(self) -> None:
        rur_nfp_manifest = _REPO_ROOT / "scripts" / "manifests" / "brep_rur_nfp_native.json"
        _, targets = gns.load_manifest(rur_nfp_manifest, repo_root=_REPO_ROOT)
        self.assertEqual(len(targets), 1)
        t = targets[0]
        self.assertEqual(t.id, "BRepRurNfp")
        self.assertEqual(t.fn_count, 349)
        self.assertIsNotNone(t.prefix)
        assert t.prefix is not None
        self.assertEqual(t.prefix.fn_count, 289)
        self.assertEqual(t.prefix.seg_count, 82)
        self.assertEqual(t.prefix.image_shards, 16)
        self.assertEqual(len(t.slices), 22)
        self.assertEqual(len(t.image_groups), 4)
        self.assertEqual(len(t.exports), 23)

        _, files = gns.build_plan(rur_nfp_manifest, _REPO_ROOT, arches=("amd64", "arm64"))
        paths = {rel for rel, _ in files}
        self.assertIn("LeanQbe/T/Examples/BRep/Build/RurNfp/Flat.lean", paths)
        for arch_dir in ("Amd64", "Arm64"):
            base = f"LeanQbe/T/Examples/BRep/{arch_dir}/NativeBRepRurNfp"
            self.assertIn(f"{base}.lean", paths)
            self.assertIn(f"{base}/Bounds.lean", paths)
            self.assertIn(f"{base}/Cert.lean", paths)
            self.assertIn(f"{base}/Seg00.lean", paths)
            self.assertIn(f"{base}/Seg21.lean", paths)
            self.assertNotIn(f"{base}/Seg22.lean", paths)
            self.assertIn(f"{base}/Sk0.lean", paths)
            self.assertIn(f"{base}/Sk1.lean", paths)
            self.assertNotIn(f"{base}/Sk2.lean", paths)
            self.assertIn(f"{base}/Chk19.lean", paths)
        rc = gns.main(["--manifest", str(rur_nfp_manifest), "--root", str(_REPO_ROOT), "--check"])
        self.assertEqual(rc, 0)

        # Prefix reuse must fail closed when multi_file_image is False.
        with tempfile.TemporaryDirectory() as tmp:
            bad_pfx = Path(tmp) / "bad_prefix_single.json"
            raw_cfg = json.loads(rur_nfp_manifest.read_text(encoding="utf-8"))
            raw_cfg["targets"][0]["multi_file_image"] = False
            bad_pfx.write_text(json.dumps(raw_cfg), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "prefix reuse requires multi_file_image=True"):
                gns.load_manifest(bad_pfx, repo_root=_REPO_ROOT)


if __name__ == "__main__":
    unittest.main()
