#!/usr/bin/env python3
"""Unit tests for `scripts/gen_build_segs.py` declarative subsystem cert generation."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_build_segs as gbs  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent


class GenBuildSegsTest(unittest.TestCase):
    """Covers `Src/Full.lean` parsing, DAG validation, heavy-fn isolation, and hygiene."""

    def test_parses_41_subsystems_from_src_full(self) -> None:
        args = gbs.parse_args(["--root", str(REPO_ROOT), "--dry-run"])
        mf = gbs.load_manifest(
            REPO_ROOT,
            None,
            base_ns=args.base_ns,
            src_full_mod=args.src_full_mod,
            src_full_mod_sym=args.src_full_mod_sym,
            heavy_threshold=args.heavy_threshold,
            profile_path=None,
            max_bound=args.max_bound,
            max_dirs=args.max_dirs,
            chunk_size=args.chunk_size,
            tree_groups=args.tree_groups,
        )
        self.assertEqual(len(mf.segs), 41)
        self.assertEqual(mf.segs[0].name, "Float64")
        self.assertEqual(mf.segs[-1].name, "Search")
        files = dict(gbs.build_plan(mf, ["amd64", "arm64"]))
        # 41 Inl + 1 Inl.Full + 2 * (41 seg + 1 Full) = 126 files
        self.assertEqual(len(files), 126)
        viv_x64 = files["LeanQbe/T/Examples/Kissat/Build/Amd64/Vivify.lean"]
        self.assertIn("seg_cert! cert x64Target", viv_x64)
        self.assertIn(
            "(hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.hints)", viv_x64
        )
        self.assertNotIn("LeanQbe.T.Spill", viv_x64)
        self.assertNotIn("drop ", viv_x64)

    def test_manifest_with_deps_exports_and_profile_heavy_split(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            manifest = {
                "base_ns": "LeanQbeTest.T.ToyBuild",
                "src_full_mod": "LeanQbeTest.T.ToySrc.Full",
                "src_full_mod_sym": "toyMod",
                "segs": [
                    {
                        "name": "S1",
                        "src_mod": "LeanQbeTest.T.ToySrc.S1",
                        "fns": ["toy_inc", "toy_helper1"],
                        "deps": [],
                        "exports": ["toy_inc"],
                    },
                    {
                        "name": "S2",
                        "src_mod": "LeanQbeTest.T.ToySrc.S2",
                        "fns": ["toy_add_inc", "toy_mix2"],
                        "deps": ["S1"],
                        "exports": ["toy_add_inc"],
                    },
                    {
                        "name": "S3",
                        "src_mod": "LeanQbeTest.T.ToySrc.S3",
                        "fns": ["toy_step3", "toy_main"],
                        "deps": ["S2"],
                        "exports": [],
                    },
                ],
            }
            prof = [
                {"name": "toy_inc", "flat_size": 10},
                {"name": "toy_mix2", "flat_size": 1250},
                {"name": "toy_main", "flat_size": 200},
            ]
            mpath = tdir / "manifest.json"
            ppath = tdir / "profile.json"
            mpath.write_text(json.dumps(manifest), encoding="utf-8")
            ppath.write_text(json.dumps(prof), encoding="utf-8")

            mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
            )
            self.assertEqual(mf.segs[1].heavy_fns, ("toy_mix2",))
            files = dict(gbs.build_plan(mf, ["amd64", "arm64"]))

            # Inl/S2 imports S1/Exports ONLY (never Inl/S1 or Src/S1).
            inl2 = files["LeanQbeTest/T/ToyBuild/Inl/S2.lean"]
            self.assertIn("public import LeanQbeTest.T.ToyBuild.Inl.S1.Exports", inl2)
            self.assertIn("public import LeanQbeTest.T.ToyBuild.Inl.S2.Exports", inl2)
            self.assertNotIn("ToyBuild.Inl.S1\n", inl2)
            self.assertNotIn("ToySrc.S1", inl2)
            self.assertIn("inline_seg! inl LeanQbeTest.T.ToySrc.S2.fns", inl2)

            # Inl/Full joins via InlSeg.module_inlinePlan_fns_of_segs.
            inl_full = files["LeanQbeTest/T/ToyBuild/Inl/Full.lean"]
            self.assertIn("InlSeg.module_inlinePlan_fns_of_segs", inl_full)
            self.assertIn("InlSeg.DepsOkFrom", inl_full)

            # Heavy fn toy_mix2 is isolated into name-keyed fn_cert! and excluded from S2.
            for arch_dir in ("Amd64", "Arm64"):
                s2 = files[f"LeanQbeTest/T/ToyBuild/{arch_dir}/S2.lean"]
                self.assertIn('(exclude := ["toy_mix2"])', s2)
                heavy = files[f"LeanQbeTest/T/ToyBuild/{arch_dir}/S2/ToyMix2.lean"]
                self.assertIn("fn_cert! cert", heavy)
                self.assertIn("S2.inl.flat.f1", heavy)
                self.assertIn("hint_toy_mix2", heavy)
                full = files[f"LeanQbeTest/T/ToyBuild/{arch_dir}/Full.lean"]
                self.assertIn(f"{arch_dir}.S2.cert.part0", full)
                self.assertIn(f"{arch_dir}.S2.ToyMix2.cert", full)
                self.assertIn("LinkedCert.ofSegs", full)

    def test_multi_dep_right_assoc_and_line_width_under_deep_namespace(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mpath = Path(tmp) / "multi.json"
            mpath.write_text(
                json.dumps(
                    {
                        "base_ns": "LeanQbe.T.Examples.Kissat.Build",
                        "src_full_mod": "LeanQbe.T.Examples.Kissat.Src.Full",
                        "src_full_mod_sym": "kissatModule",
                        "segs": [
                            {"name": "Float64", "src_mod": "A.Float64", "fns": ["f0"], "exports": ["f0"]},
                            {"name": "Dimacs", "src_mod": "A.Dimacs", "fns": ["f1"], "deps": ["Float64"], "exports": ["f1"]},
                            {"name": "Limits", "src_mod": "A.Limits", "fns": ["f2"], "deps": ["Float64"], "exports": ["f2"]},
                            {
                                "name": "Search",
                                "src_mod": "A.Search",
                                "fns": ["f3"],
                                "deps": ["Float64", "Dimacs", "Limits"],
                                "exports": [],
                            },
                        ],
                    }
                ),
                encoding="utf-8",
            )
            mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=None,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
            )
            files = dict(gbs.build_plan(mf, ["amd64"]))
            inl_full = files["LeanQbe/T/Examples/Kissat/Build/Inl/Full.lean"]
            # Left-associated `((d0 ++ d1) ++ d2)` matching Lean `infixl:65 " ++ "`.
            self.assertIn("depE (depR Limits.inl.exports_sub) <|", inl_full)
            self.assertIn("depE (depL <| depR Dimacs.inl.exports_sub) <|", inl_full)
            self.assertIn("depL <| depL <| depR Float64.inl.exports_sub,", inl_full)

    def test_rejects_cyclic_or_out_of_order_deps(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mpath = Path(tmp) / "bad.json"
            mpath.write_text(
                json.dumps(
                    {
                        "segs": [
                            {"name": "S1", "src_mod": "A.S1", "deps": ["S2"]},
                            {"name": "S2", "src_mod": "A.S2", "deps": []},
                        ]
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "DAG violation"):
                gbs.load_manifest(
                    REPO_ROOT,
                    mpath,
                    base_ns="A.Build",
                    src_full_mod="A.Full",
                    src_full_mod_sym="m",
                    heavy_threshold=1000,
                    profile_path=None,
                    max_bound=2048,
                    max_dirs=600,
                    chunk_size=1,
                    tree_groups=0,
                )

    def test_max_seg_nodes_splits_only_oversized_and_preserves_fast_segs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            manifest = {
                "base_ns": "LeanQbeTest.T.ToyBudget",
                "src_full_mod": "LeanQbeTest.T.ToySrc.Full",
                "src_full_mod_sym": "toyMod",
                "segs": [
                    {
                        "name": "FastSmall",
                        "src_mod": "LeanQbeTest.T.ToySrc.FastSmall",
                        "fns": ["f_a", "f_b"],
                    },
                    {
                        "name": "FastJustUnder",
                        "src_mod": "LeanQbeTest.T.ToySrc.FastJustUnder",
                        "fns": ["f_c", "f_d"],
                    },
                    {
                        "name": "SlowTail",
                        "src_mod": "LeanQbeTest.T.ToySrc.SlowTail",
                        "fns": ["t0", "t1", "t2", "t3", "t4"],
                    },
                    {
                        "name": "AllBig",
                        "src_mod": "LeanQbeTest.T.ToySrc.AllBig",
                        "fns": ["b0", "b1"],
                    },
                ],
            }
            prof = {
                "f_a": 100,
                "f_b": 100,
                "f_c": 600,
                "f_d": 590,
                "t0": 300,
                "t1": 650,
                "t2": 200,
                "t3": 700,
                "t4": 550,
                "b0": 800,
                "b1": 800,
            }
            mpath = tdir / "manifest.json"
            ppath = tdir / "profile.json"
            mpath.write_text(json.dumps(manifest), encoding="utf-8")
            ppath.write_text(json.dumps(prof), encoding="utf-8")

            base_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                max_seg_nodes=0,
            )
            base_files = dict(gbs.build_plan(base_mf, ["amd64", "arm64"]))

            split_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                max_seg_nodes=1200,
            )
            split_files = dict(gbs.build_plan(split_mf, ["amd64", "arm64"]))

            # Fast subsystems remain 100% byte-for-byte identical.
            for arch_dir in ("Amd64", "Arm64"):
                for fast in ("FastSmall", "FastJustUnder"):
                    rel = f"LeanQbeTest/T/ToyBudget/{arch_dir}/{fast}.lean"
                    self.assertEqual(split_files[rel], base_files[rel])

            # SlowTail (2400) pulls t3 (700) + t1 (650) -> 1050 <= 1200, in topological order.
            self.assertEqual(split_mf.segs[2].heavy_fns, ("t1", "t3"))
            # AllBig (1600) pulls b0 (800) and retains >= 1 fn (b1) in seg_cert!.
            self.assertEqual(split_mf.segs[3].heavy_fns, ("b0",))

            x64_full = split_files["LeanQbeTest/T/ToyBudget/Amd64/Full.lean"]
            self.assertIn("Amd64.SlowTail.cert.part0", x64_full)
            self.assertIn("Amd64.SlowTail.T1.cert", x64_full)
            self.assertIn("Amd64.SlowTail.cert.part1", x64_full)
            self.assertIn("Amd64.SlowTail.T3.cert", x64_full)
            self.assertIn("Amd64.SlowTail.cert.part2", x64_full)
            self.assertIn("Amd64.AllBig.B0.cert", x64_full)
            self.assertIn("Amd64.AllBig.cert.part0", x64_full)

    def test_kissat_default_universal_sharding_and_legacy_tail_only_mode(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            segs = [
                {
                    "name": "Arena",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.Arena",
                    "fns": ["kissat_arena_next", "kissat_allocate_clause"],
                },
                {
                    "name": "PropSearch",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.PropSearch",
                    "fns": [
                        "kissat_flush_delayed_slow",
                        "kissat_propagate_ignore_hot",
                        "kissat_search_propagate",
                        "kissat_propagate_beyond_conflicts",
                    ],
                },
                {
                    "name": "Eliminate",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.Eliminate",
                    "fns": [
                        "kissat_eliminate_variable",
                        "kissat_eliminate_variables",
                        "full_bve_helper",
                    ],
                },
                {
                    "name": "Factor",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.Factor",
                    "fns": ["kissat_factor_commit", "kissat_factor"],
                },
                {
                    "name": "Congruence",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.Congruence",
                    "fns": [
                        "kissat_congruence_find",
                        "kissat_congruence_extract_and_clause",
                        "kissat_congruence_eval_gate",
                        "kissat_congruence_extract_binaries",
                        "kissat_congruence_worklist",
                    ],
                },
                {
                    "name": "Definition",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.Definition",
                    "fns": [
                        "kissat_def_kitten_analyze_clause_fallback",
                        "kissat_def_kitten_extract_and_solve",
                        "kissat_def_kitten_analyze",
                        "kissat_def_pick_random",
                    ],
                },
                {
                    "name": "SingleSub",
                    "src_mod": "LeanQbe.T.Examples.Kissat.Src.SingleSub",
                    "fns": ["kissat_single_sub_fn"],
                },
            ]
            prof = {
                "kissat_arena_next": 58,
                "kissat_allocate_clause": 32,
                "kissat_flush_delayed_slow": 161,
                "kissat_propagate_ignore_hot": 941,
                "kissat_search_propagate": 852,
                "kissat_propagate_beyond_conflicts": 927,
                "kissat_eliminate_variable": 900,
                "kissat_eliminate_variables": 900,
                "full_bve_helper": 900,  # 2700 total (> 2300) -> untouched only in legacy tail mode
                "kissat_factor_commit": 1350,  # >= 1000 heavy_threshold -> isolated in all modes
                "kissat_factor": 730,  # single remaining fn in Factor -> stays in seg_cert!
                "kissat_congruence_find": 850,
                "kissat_congruence_extract_and_clause": 880,
                "kissat_congruence_eval_gate": 1240,
                "kissat_congruence_extract_binaries": 900,
                "kissat_congruence_worklist": 600,
                "kissat_def_kitten_analyze_clause_fallback": 900,
                "kissat_def_kitten_extract_and_solve": 950,
                "kissat_def_kitten_analyze": 920,
                "kissat_def_pick_random": 28,
                "kissat_single_sub_fn": 800,  # 1-fn seg (< heavy_threshold) -> never isolated
            }
            mpath = tdir / "kissat_manifest.json"
            ppath = tdir / "kissat_profile.json"
            mpath.write_text(
                json.dumps(
                    {
                        "base_ns": "LeanQbe.T.Examples.Kissat.Build",
                        "src_full_mod": "LeanQbe.T.Examples.Kissat.Src.Full",
                        "src_full_mod_sym": "kissatModule",
                        "segs": segs,
                    }
                ),
                encoding="utf-8",
            )
            ppath.write_text(json.dumps(prof), encoding="utf-8")

            base_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                max_seg_nodes=0,
            )
            base_files = dict(gbs.build_plan(base_mf, ["amd64", "arm64"]))

            # 1. Default universal sharding applies DEFAULT_KISSAT_MAX_SEG_NODES (650) across ALL
            #    multi-function Kissat segments while keeping small/single-fn segments intact.
            univ_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
            )
            univ_files = dict(gbs.build_plan(univ_mf, ["amd64", "arm64"]))
            self.assertEqual(univ_mf.max_seg_nodes, gbs.DEFAULT_KISSAT_MAX_SEG_NODES)
            self.assertEqual(univ_mf.split_segs, ())
            self.assertEqual(univ_mf.segs[0].heavy_fns, ())  # Arena (90 <= 650)
            self.assertEqual(
                univ_mf.segs[1].heavy_fns,
                (
                    "kissat_propagate_ignore_hot",
                    "kissat_search_propagate",
                    "kissat_propagate_beyond_conflicts",
                ),
            )  # PropSearch -> leaves 161 <= 650
            self.assertEqual(
                univ_mf.segs[2].heavy_fns,
                ("kissat_eliminate_variable", "kissat_eliminate_variables"),
            )  # Eliminate retains 1 fn (900)
            self.assertEqual(univ_mf.segs[3].heavy_fns, ("kissat_factor_commit",))
            self.assertEqual(
                univ_mf.segs[4].heavy_fns,
                (
                    "kissat_congruence_find",
                    "kissat_congruence_extract_and_clause",
                    "kissat_congruence_eval_gate",
                    "kissat_congruence_extract_binaries",
                ),
            )  # Congruence -> leaves kissat_congruence_worklist (600 <= 650)
            self.assertEqual(
                univ_mf.segs[5].heavy_fns,
                (
                    "kissat_def_kitten_analyze_clause_fallback",
                    "kissat_def_kitten_extract_and_solve",
                    "kissat_def_kitten_analyze",
                ),
            )  # Definition -> leaves kissat_def_pick_random (28 <= 650)
            self.assertEqual(univ_mf.segs[6].heavy_fns, ())  # SingleSub 1-fn stays intact

            for arch_dir in ("Amd64", "Arm64"):
                for untouched in ("Arena", "Factor", "SingleSub"):
                    rel = f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/{untouched}.lean"
                    self.assertEqual(univ_files[rel], base_files[rel])
                prop_seg = univ_files[
                    f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/PropSearch.lean"
                ]
                self.assertIn("kissat_propagate_ignore_hot", prop_seg)
                long_leaf = univ_files[
                    f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Definition/FnG0.lean"
                ]
                self.assertIn("kissat_def_kitten_analyze_clause_fallback", long_leaf)
                self.assertIn("namespace KissatDefKittenAnalyzeClauseFallback", long_leaf)
                self.assertTrue(all(len(ln) <= 100 for ln in long_leaf.splitlines()))
                full = univ_files[f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Full.lean"]
                self.assertIn(f"{arch_dir}.PropSearch.cert.part0", full)
                self.assertIn(f"{arch_dir}.PropSearch.KissatPropagateIgnoreHot.cert", full)
                self.assertIn(f"{arch_dir}.Eliminate.KissatEliminateVariable.cert", full)
                self.assertIn(f"{arch_dir}.Eliminate.cert.part0", full)

            # Explicit `--split-segs PropSearch` narrows default Kissat sharding cleanly.
            narrow_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                split_segs=("PropSearch",),
            )
            self.assertEqual(narrow_mf.max_seg_nodes, gbs.DEFAULT_KISSAT_MAX_SEG_NODES)
            self.assertEqual(narrow_mf.split_segs, ("PropSearch",))
            self.assertEqual(
                narrow_mf.segs[1].heavy_fns,
                (
                    "kissat_propagate_ignore_hot",
                    "kissat_search_propagate",
                    "kissat_propagate_beyond_conflicts",
                ),
            )
            self.assertEqual(narrow_mf.segs[2].heavy_fns, ())  # Eliminate outside allowlist
            self.assertEqual(narrow_mf.segs[4].heavy_fns, ("kissat_congruence_eval_gate",))

            # 2. Legacy `--legacy-tail-only` preserves the 6-tail-seg 2300-node behavior.
            tail_mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                legacy_tail_only=True,
            )
            tail_files = dict(gbs.build_plan(tail_mf, ["amd64", "arm64"]))

            self.assertEqual(tail_mf.max_seg_nodes, gbs.LEGACY_KISSAT_MAX_SEG_NODES)
            self.assertEqual(tail_mf.split_segs, gbs.DEFAULT_KISSAT_TAIL_SEGS)
            self.assertEqual(tail_mf.segs[1].heavy_fns, ())  # PropSearch untouched in legacy tail
            self.assertEqual(tail_mf.segs[2].heavy_fns, ())  # Eliminate untouched in legacy tail
            self.assertEqual(tail_mf.segs[3].heavy_fns, ("kissat_factor_commit",))
            self.assertEqual(
                tail_mf.segs[4].heavy_fns,
                (
                    "kissat_congruence_extract_and_clause",
                    "kissat_congruence_eval_gate",
                    "kissat_congruence_extract_binaries",
                ),
            )
            self.assertEqual(tail_mf.segs[5].heavy_fns, ("kissat_def_kitten_extract_and_solve",))

            for arch_dir in ("Amd64", "Arm64"):
                for fast in ("Arena", "PropSearch", "Eliminate", "Factor", "SingleSub"):
                    rel = f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/{fast}.lean"
                    self.assertEqual(tail_files[rel], base_files[rel])
                cong_long = tail_files[
                    f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Congruence/FnG0.lean"
                ]
                self.assertIn(
                    f"(hints := Oracle.{arch_dir}.Congruence."
                    "hint_kissat_congruence_extract_and_clause)",
                    cong_long,
                )
                self.assertTrue(all(len(ln) <= 100 for ln in cong_long.splitlines()))
                def_long = tail_files[
                    f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/Definition/"
                    "KissatDefKittenExtractAndSolve.lean"
                ]
                self.assertIn(
                    f"(hints := Oracle.{arch_dir}.Definition."
                    "hint_kissat_def_kitten_extract_and_solve)",
                    def_long,
                )
                self.assertTrue(all(len(ln) <= 100 for ln in def_long.splitlines()))

            # CLI smoke check: `--legacy-tail-only` works and conflicts cleanly with `--split-segs`.
            self.assertEqual(
                gbs.main(
                    [
                        "--root",
                        str(REPO_ROOT),
                        "--manifest",
                        str(mpath),
                        "--profile",
                        str(ppath),
                        "--legacy-tail-only",
                        "--dry-run",
                    ]
                ),
                0,
            )
            self.assertEqual(
                gbs.main(
                    [
                        "--manifest",
                        str(mpath),
                        "--profile",
                        str(ppath),
                        "--legacy-tail-only",
                        "--split-segs",
                        "all",
                        "--dry-run",
                    ]
                ),
                1,
            )

    def test_tree_groups_emits_checked_seg_groups_and_preserves_all_seg_chunks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mpath = Path(tmp) / "tree.json"
            mpath.write_text(
                json.dumps(
                    {
                        "base_ns": "LeanQbeTest.T.ToyTree",
                        "src_full_mod": "LeanQbeTest.T.ToySrc.Full",
                        "src_full_mod_sym": "toyMod",
                        "segs": [
                            {"name": "S0", "src_mod": "A.S0", "fns": ["f0", "f1"]},
                            {"name": "S1", "src_mod": "A.S1", "fns": ["f2"], "heavy_fns": ["f2"]},
                            {"name": "S2", "src_mod": "A.S2", "fns": ["f3"]},
                            {"name": "S3", "src_mod": "A.S3", "fns": ["f4"]},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=None,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=2,
            )
            files = dict(gbs.build_plan(mf, ["amd64", "arm64"]))
            for arch_dir, layout in (("Amd64", "x64Layout"), ("Arm64", "armLayout")):
                full = files[f"LeanQbeTest/T/ToyTree/{arch_dir}/Full.lean"]
                self.assertIn("def allSegChunks :", full)
                self.assertIn("def group0Seg :", full)
                self.assertIn("def group1Seg :", full)
                self.assertIn("def group1ExtIn :", full)
                self.assertNotIn("def group0ExtIn", full)
                self.assertIn("LinkedCert.ofCheckedSegGroups allSegGroups", full)
                self.assertIn(f"checkLinkMeta {layout}", full)
                self.assertIn("And.intro rfl <| And.intro rfl <| trivial", full)
                self.assertNotIn("LinkedCert.ofSegs", full)
                self.assertTrue(all(len(ln) <= 100 for ln in full.splitlines()))

            # Requesting more groups than chunks clamps cleanly to `len(seg_exprs)`.
            mf_clamped = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=None,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=99,
            )
            clamped_full = dict(gbs.build_plan(mf_clamped, ["amd64"]))[
                "LeanQbeTest/T/ToyTree/Amd64/Full.lean"
            ]
            self.assertIn("def group3Seg :", clamped_full)
            self.assertNotIn("def group4Seg :", clamped_full)

    def test_hysteresis_per_seg_threshold_cli_validation_and_idempotent_writes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            out_dir = tdir / "out"
            mpath = tdir / "manifest.json"
            ppath = tdir / "profile.json"
            mpath.write_text(
                json.dumps(
                    {
                        "base_ns": "LeanQbeTest.T.ToyHyst",
                        "src_full_mod": "LeanQbeTest.T.ToySrc.Full",
                        "src_full_mod_sym": "toyMod",
                        "segs": [
                            {"name": "S1", "src_mod": "A.S1", "fns": ["a0", "a1", "a2"]},
                            {"name": "S2", "src_mod": "A.S2", "fns": ["b0", "b1", "b2"]},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            ppath.write_text(
                json.dumps({"a0": 300, "a1": 300, "a2": 300, "b0": 450, "b1": 450, "b2": 200}),
                encoding="utf-8",
            )

            # Trigger=1000, target=500: S1 (900) stays untouched; S2 (1100) pulls b0+b1 -> 200.
            mf = gbs.load_manifest(
                REPO_ROOT,
                mpath,
                base_ns="unused",
                src_full_mod="unused",
                src_full_mod_sym="unused",
                heavy_threshold=1000,
                profile_path=ppath,
                max_bound=2048,
                max_dirs=600,
                chunk_size=1,
                tree_groups=0,
                max_seg_nodes=1000,
                seg_target_nodes=500,
            )
            self.assertEqual(mf.segs[0].heavy_fns, ())
            self.assertEqual(mf.segs[1].heavy_fns, ("b0", "b1"))

            # Per-segment heavy threshold override via CLI + idempotent write check.
            rc1 = gbs.main(
                [
                    "--root",
                    str(REPO_ROOT),
                    "--out-dir",
                    str(out_dir),
                    "--manifest",
                    str(mpath),
                    "--profile",
                    str(ppath),
                    "--max-seg-nodes",
                    "0",
                    "--seg-heavy-threshold",
                    "S2=400",
                    "--arch",
                    "amd64",
                ]
            )
            self.assertEqual(rc1, 0)
            s2_file = out_dir / "LeanQbeTest/T/ToyHyst/Amd64/S2.lean"
            self.assertIn('(exclude := ["b0", "b1"])', s2_file.read_text(encoding="utf-8"))
            mtime_before = s2_file.stat().st_mtime_ns
            rc2 = gbs.main(
                [
                    "--root",
                    str(REPO_ROOT),
                    "--out-dir",
                    str(out_dir),
                    "--manifest",
                    str(mpath),
                    "--profile",
                    str(ppath),
                    "--max-seg-nodes",
                    "0",
                    "--seg-heavy-threshold",
                    "S2=400",
                    "--arch",
                    "amd64",
                ]
            )
            self.assertEqual(rc2, 0)
            self.assertEqual(s2_file.stat().st_mtime_ns, mtime_before)

            # Invalid CLI arguments fail cleanly.
            self.assertEqual(
                gbs.main(["--manifest", str(mpath), "--split-segs", "MissingSeg"]),
                1,
            )
            self.assertEqual(
                gbs.main(["--manifest", str(mpath), "--seg-heavy-threshold", "badfmt"]),
                1,
            )
            self.assertEqual(
                gbs.main(["--manifest", str(mpath), "--seg-heavy-threshold", "Missing=100"]),
                1,
            )

    def test_repo_twin_manifests_check_and_drift_detection(self) -> None:
        self.assertEqual(
            gbs.main(["--root", str(REPO_ROOT), "--out-dir", str(REPO_ROOT), "--all-twins", "--check"]),
            0,
        )
        manifests = sorted((REPO_ROOT / "scripts" / "manifests").glob("*.json"))
        twin_names = [
            m.name
            for m in manifests
            if json.loads(m.read_text(encoding="utf-8")).get("kind") == "dual_arch_twins"
        ]
        self.assertEqual(twin_names, [
            "arisca_certs.json",
            "cec_build.json",
            "lcnf_c0_full_certs.json",
        ])
        self.assertGreater(len(manifests), len(twin_names))
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "out"
            rc_missing = gbs.main([
                "--root", str(REPO_ROOT),
                "--out-dir", str(out_dir),
                "--manifest", str(REPO_ROOT / "scripts/manifests/arisca_certs.json"),
                "--check",
            ])
            self.assertEqual(rc_missing, 1)
            rc_write = gbs.main([
                "--root", str(REPO_ROOT),
                "--out-dir", str(out_dir),
                "--all-twins",
            ])
            self.assertEqual(rc_write, 0)
            self.assertEqual(len(list(out_dir.rglob("*.lean"))), 76)
            rc_ok = gbs.main([
                "--root", str(REPO_ROOT),
                "--out-dir", str(out_dir),
                "--all-twins",
                "--check",
            ])
            self.assertEqual(rc_ok, 0)
            target = out_dir / "LeanQbe/T/Amd64/AriscaCertS0.lean"
            target.write_text(target.read_text(encoding="utf-8") + "\n-- drift\n", encoding="utf-8")
            rc_drift = gbs.main([
                "--root", str(REPO_ROOT),
                "--out-dir", str(out_dir),
                "--all-twins",
                "--check",
            ])
            self.assertEqual(rc_drift, 1)

    def test_twin_manifest_rejects_hints_or_spill(self) -> None:
        bad_manifest = {
            "kind": "dual_arch_twins",
            "items": [
                {
                    "kind": "emit_data",
                    "module": "LeanQbeTest.T.{dir_name}.Bad",
                    "namespace": "LeanQbeTest.T.{dir_name}.Bad",
                    "title": "Bad",
                    "public_imports": ["LeanQbe.T.MainHints"],
                    "decls": [{"name": "x", "type": "Nat", "doc": "x", "body": ["0"]}],
                }
            ],
        }
        with tempfile.TemporaryDirectory() as tmp:
            mpath = Path(tmp) / "bad.json"
            mpath.write_text(json.dumps(bad_manifest), encoding="utf-8")
            self.assertEqual(gbs.main(["--manifest", str(mpath), "--dry-run"]), 1)

    def test_fn_batch_coalescing_balanced_and_unbatched_optout(self) -> None:
        # 1. Node-weight-balanced DP packing keeps singletons as <FnId> and packs >=2 into FnG*
        heavy = ("f_a", "f_b", "f_huge", "f_c", "f_d")
        weights = {"f_a": 400, "f_b": 500, "f_huge": 2100, "f_c": 600, "f_d": 700}
        batches = gbs.pack_heavy_fn_batches(heavy, weights, max_fns=4, max_nodes=2500)
        self.assertEqual(
            [(b.mod_id, b.fns, b.is_grouped) for b in batches],
            [
                ("FnG0", ("f_a", "f_b"), True),
                ("FHuge", ("f_huge",), False),
                ("FnG1", ("f_c", "f_d"), True),
            ],
        )
        # 2. Unbatched opt-out (max_fns=1) preserves 1-to-1 single-fn leaves
        unbatched = gbs.pack_heavy_fn_batches(heavy, weights, max_fns=1, max_nodes=2500)
        self.assertEqual(len(unbatched), 5)
        self.assertTrue(all(not b.is_grouped for b in unbatched))
        # 3. Single heavy fn always stays ungrouped
        single = gbs.pack_heavy_fn_batches(("f_only",), {"f_only": 1500}, max_fns=10, max_nodes=2500)
        self.assertEqual([(b.mod_id, b.fns, b.is_grouped) for b in single], [("FOnly", ("f_only",), False)])
        # 4. --from-existing-build --dry-run succeeds on live Kissat tree with 0 [H1] violations
        self.assertEqual(
            gbs.main(["--root", str(REPO_ROOT), "--from-existing-build", "--dry-run"]),
            0,
        )


if __name__ == "__main__":
    unittest.main()
