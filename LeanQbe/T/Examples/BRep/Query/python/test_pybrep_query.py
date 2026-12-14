#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Comprehensive verification suite for `pybrep_query`, `demos`, and `benchmarks`."""

from __future__ import annotations

import gc
import json
import math
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

PYTHON_DIR = Path(__file__).resolve().parent
QUERY_DIR = PYTHON_DIR.parent
VERIFY_FREECAD_SCRIPT = QUERY_DIR / "test" / "verify_step_freecad.py"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import _build  # noqa: E402
import benchmarks  # noqa: E402
import demos  # noqa: E402
import pybrep_query as pq  # noqa: E402


class TestBackendAndRationals(unittest.TestCase):
    def test_backend_flint_vr_active(self) -> None:
        info = pq.backend_info()
        self.assertTrue(info["brep_core"])
        self.assertTrue(info["flint_vr_active"], f"Expected FLINT VR active, got {info}")
        self.assertTrue(os.path.isfile(info["so_path"]))

    def test_as_rat_exact_conversions(self) -> None:
        self.assertEqual(pq.as_rat(7), Fraction(7, 1))
        self.assertEqual(pq.as_rat(Fraction(25, 2)), Fraction(25, 2))
        self.assertEqual(pq.as_rat(Decimal("10.00000001")), Fraction(1000000001, 100000000))
        self.assertEqual(pq.as_rat("10 + 1e-8"), Fraction(1000000001, 100000000))
        self.assertEqual(pq.as_rat("25/2"), Fraction(25, 2))
        self.assertEqual(pq.as_rat("-(3 + 1/3) / 2"), Fraction(-5, 3))
        self.assertEqual(pq.as_rat(12.5), Fraction(25, 2))
        self.assertEqual(pq.as_rat(1e-8), Fraction(1, 100000000))
        with self.assertRaises(ValueError):
            pq.as_rat("__import__('os').system('echo bad')")
        with self.assertRaises(ValueError):
            pq.as_rat(float("nan"))
        with self.assertRaises(TypeError):
            pq.as_rat(True)  # type: ignore[arg-type]

    def test_wave2_stub(self) -> None:
        with self.assertRaises(NotImplementedError):
            pq.solve_poly_system()

    def test_ffi_negative_and_overflow_bounds_rejected(self) -> None:
        cs = [pq.line_eq(1, 0, -1), pq.line_eq(0, 1, -2)]
        with self.assertRaises(ValueError):
            pq.solve_2d(cs, max_pts=-1)
        with self.assertRaises(ValueError):
            pq.solve_2d(cs, max_pts=1 << 32)
        with self.assertRaises(ValueError):
            pq.valid_range_1d([[0, 1]], -1, 1, lambda p: p > 0, max_ivs=-1)
        with self.assertRaises(ValueError):
            pq.flint_isolate_factors([[-2, 0, 1]], max_roots=-1)
        with self.assertRaises(ValueError):
            pq.flint_isolate_factors([[-2, 0, 1]], max_roots=(1 << 32) - 1)
        gen = [[(1, (1, 0))]]
        with self.assertRaises(ValueError):
            pq.flint_buchberger_elim(2, gen, max_uni_deg=-1)
        with self.assertRaises(ValueError):
            pq.flint_buchberger_elim(2, [[(1 << 80, (1, 0))]])
        with self.assertRaises(ValueError):
            pq.flint_buchberger_elim(2, [[(1, (-1, 0))]])
        with self.assertRaises(ValueError):
            pq.flint_buchberger_elim(2, [[(1, (1 << 32, 0))]])

    def test_cache_dir_uid_scoped_and_rejects_symlink_or_repo(self) -> None:
        cache_dir = _build.resolve_cache_dir()
        st = os.lstat(cache_dir)
        self.assertTrue(stat.S_ISDIR(st.st_mode))
        self.assertFalse(stat.S_ISLNK(st.st_mode))
        self.assertEqual(st.st_uid, os.getuid())
        self.assertEqual(st.st_mode & 0o077, 0)
        self.assertTrue(cache_dir.name.endswith(f"_{os.getuid()}"))

        prev = os.environ.get("PYBREP_CACHE_DIR")
        tmp_dir = Path(tempfile.mkdtemp(prefix="pybrep_cache_test_"))
        try:
            # Reject path inside repository tree
            os.environ["PYBREP_CACHE_DIR"] = str(PYTHON_DIR / "forbidden_cache")
            with self.assertRaises(ValueError):
                _build.resolve_cache_dir()

            # Reject symlink cache directory
            real_target = tmp_dir / "real_dir"
            real_target.mkdir(mode=0o700)
            link_target = tmp_dir / "sym_cache"
            link_target.symlink_to(real_target)
            os.environ["PYBREP_CACHE_DIR"] = str(link_target)
            with self.assertRaises(PermissionError):
                _build.resolve_cache_dir()
        finally:
            if prev is None:
                os.environ.pop("PYBREP_CACHE_DIR", None)
            else:
                os.environ["PYBREP_CACHE_DIR"] = prev
            shutil.rmtree(tmp_dir, ignore_errors=True)

    def test_thread_local_ctx_handle_cleaned_on_thread_exit(self) -> None:
        self.assertFalse(hasattr(pq, "_ALLOCATED_CTXS"))
        seen_ptrs: list[int] = []

        def worker() -> None:
            seen_ptrs.append(pq._get_ctx())
            _ = pq.Workplane("XY").box(2, 2, 2).check_watertight()

        t = threading.Thread(target=worker)
        t.start()
        t.join(timeout=10.0)
        self.assertFalse(t.is_alive())
        self.assertEqual(len(seen_ptrs), 1)
        self.assertNotEqual(seen_ptrs[0], 0)
        gc.collect()

    def test_huge_valid_range_rational_fails_closed_as_param_invalid(self) -> None:
        huge_p = f"10 + 1/{10**25}"
        with self.assertRaises(pq.ParameterInvalidError):
            demos.build_model("bracket", huge_p)

    def test_readme_quick_usage_valid_range_snippet(self) -> None:
        vr = pq.valid_range_1d(
            barriers=[[-2, 0, 1], [-5, 0, 1]],
            dom_lo=-3,
            dom_hi=3,
            pred=lambda p: 2 < p * p < 5,
        )
        self.assertEqual(vr.formatted, "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))")


class TestFluentWorkplaneAndSolid(unittest.TestCase):
    def test_primitives_and_booleans(self) -> None:
        box_wp = pq.Workplane("XY").box(20, 10, 6, centered=False)
        st = box_wp.stats()
        self.assertEqual(st.n_faces, 6)
        self.assertEqual(st.n_sheets, 1)
        self.assertEqual(st.euler_chi, 2)
        self.assertEqual(st.genus, 0)
        self.assertAlmostEqual(st.exact_vol, 1200.0, places=4)
        self.assertTrue(box_wp.check_watertight())
        self.assertTrue(box_wp.val().contains_point(10, 5, 3))
        self.assertFalse(box_wp.val().contains_point(25, 5, 3))

        # Cut cylinder through box
        bore = pq.Workplane("XY").workplane(offset=-1).center(10, 5).circle(2).extrude(8)
        drilled = box_wp.cut(bore)
        st_d = drilled.stats()
        self.assertTrue(drilled.check_watertight())
        self.assertEqual(st_d.genus, 1)
        self.assertAlmostEqual(st_d.exact_vol, 1200.0 - math.pi * 4.0 * 6.0, places=1)

        # Intersect with translated box
        shifted = box_wp.translate((10, 0, 0))
        inter = box_wp.intersect(shifted)
        self.assertTrue(inter.check_watertight())
        self.assertAlmostEqual(inter.stats().exact_vol, 600.0, places=3)

    def test_cone_sphere_polygon_extrude(self) -> None:
        cone = pq.Workplane("XY").cone(height=6, radius_bottom=4, radius_top=2)
        self.assertTrue(cone.check_watertight())
        exp_cone_vol = math.pi * 6.0 * (16.0 + 8.0 + 4.0) / 3.0
        self.assertAlmostEqual(cone.stats().exact_vol, exp_cone_vol, places=1)

        sphere = pq.Workplane("XY").center(0, 0).sphere(5)
        self.assertTrue(sphere.check_watertight())
        self.assertAlmostEqual(sphere.stats().exact_vol, (4.0 / 3.0) * math.pi * 125.0, delta=2.0)

        # Non-convex L-shaped polygon prism (passed CW to verify automatic CCW normalization)
        l_pts_cw = [(0, 0), (0, 10), (4, 10), (4, 4), (10, 4), (10, 0)]
        prism = pq.Workplane("XY").polygon(l_pts_cw).extrude(5)
        self.assertTrue(prism.check_watertight())
        # L area = 10*4 + 6*4 = 64 -> volume = 320
        self.assertAlmostEqual(prism.stats().exact_vol, 320.0, places=3)

        # Rect extrude + pushPoints algebraic countersink
        pt_sq2 = pq.the_point_2d(
            [
                pq.circle_eq(0, 0, r=5),
                pq.line_eq(1, -1, 0),
                pq.halfspace_gt(1, 0, 0),
            ]
        )
        plate = (
            pq.Workplane("XY")
            .rect(20, 20, centered=True)
            .extrude(8)
            .pushPoints([pt_sq2])
            .countersink_hole("3/2", "5/2", z_bot=-1, z_cs_bot=6, z_top=9)
        )
        self.assertTrue(plate.check_watertight())
        self.assertEqual(plate.stats().field.name, "Q(sqrt(2))")

    def test_mesh_and_step_bytes(self) -> None:
        solid = pq.Solid.make_box(0, 0, 0, 10, 10, 10)
        mesh = solid.to_mesh(segs_per_quad=8)
        self.assertTrue(mesh.watertight_ok)
        self.assertGreater(mesh.n_tris, 0)
        self.assertEqual(len(mesh.positions), 9 * mesh.n_tris)
        self.assertEqual(len(mesh.normals), 9 * mesh.n_tris)
        self.assertEqual(len(mesh.face_ids), mesh.n_tris)

        step_bytes, rep = solid.export_step_bytes()
        self.assertTrue(rep.ok, rep.fail_reason)
        self.assertEqual(rep.n_naked_edges, 0)
        self.assertEqual(rep.n_broken_loops, 0)
        self.assertEqual(rep.n_collapsed_verts, 0)
        self.assertIn(b"ADVANCED_BREP_SHAPE_REPRESENTATION", step_bytes)


class TestExactSolversAndFlint(unittest.TestCase):
    def test_solve_2d_exact_fields(self) -> None:
        # Pure Q
        pt_q = pq.the_point_2d([pq.line_eq(3, 2, -1), pq.line_eq(5, -7, -2)])
        self.assertTrue(pt_q.is_rational)
        self.assertEqual(pt_q.x0, Fraction(11, 31))
        self.assertEqual(pt_q.y0, Fraction(-1, 31))

        # Q(sqrt(2))
        pts2 = pq.solve_2d([pq.circle_eq(0, 0, 400), pq.line_eq(-1, 1, 0)])
        self.assertEqual(len(pts2), 2)
        self.assertEqual(pts2[0].d, 2)
        self.assertEqual(pts2[0].x1, Fraction(-10))
        self.assertEqual(pts2[1].x1, Fraction(10))

        # Q(sqrt(5)) with same_side disambiguation
        pt5 = pq.the_point_2d(
            [
                pq.circle_eq(0, 0, 400),
                pq.line_eq(-1, 2, 0),
                pq.same_side((0, 0), (0, 1), (5, 0)),
            ]
        )
        self.assertEqual(pt5.d, 5)
        self.assertEqual(pt5.x1, Fraction(8))
        self.assertEqual(pt5.y1, Fraction(4))

        # Q(sqrt(3)) circle-circle with left_of
        pt3 = pq.the_point_2d(
            [
                pq.circle_eq(0, 0, 100),
                pq.circle_eq(10, 0, 100),
                pq.left_of((0, 0), (10, 0)),
            ]
        )
        self.assertEqual(pt3.d, 3)
        self.assertEqual(pt3.x0, Fraction(5))
        self.assertEqual(pt3.y1, Fraction(5))

        # 10^-8 mm exact rational point
        pt_tiny = pq.the_point_2d(
            [
                pq.line_eq(1, 0, "-1000000001/100000000"),
                pq.line_eq(0, 1, 0),
                pq.halfspace_gt(1, 0, "-2000000001/200000000"),
            ]
        )
        self.assertEqual(pt_tiny.x0, Fraction(1000000001, 100000000))

        # Negative / underconstrained rejection
        with self.assertRaises(ValueError):
            pq.the_point_2d([pq.circle_eq(0, 0, 400), pq.line_eq(-1, 1, 0)])
        with self.assertRaises(ValueError):
            pq.solve_2d([pq.line_eq(1, 1, 0), pq.line_eq(1, 1, -1)])

    def test_valid_range_c08_to_c11(self) -> None:
        # C08: (0, 20)
        vr8 = pq.valid_range_1d([[0, 1], [-20, 1]], -5, 25, lambda p: 0 < p < 20)
        self.assertTrue(vr8.flint_vr_used)
        self.assertEqual(vr8.formatted, "(0, 20)")

        # C09: (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5)) with squared duplicate factor
        vr9 = pq.valid_range_1d(
            [[-2, 0, 1], [-5, 0, 1], [4, 0, -4, 0, 1]],
            -3,
            3,
            lambda p: 2 < p * p < 5,
        )
        self.assertEqual(vr9.formatted, "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))")
        self.assertEqual(len(vr9.intervals), 2)
        self.assertTrue(vr9.intervals[0].lo_root.is_quad)
        self.assertEqual(vr9.intervals[0].lo_root.quad_d, 5)
        self.assertEqual(vr9.intervals[1].lo_root.quad_d, 2)

        # C10: punctured (0, 5) U (5, 20)
        vr10 = pq.valid_range_1d(
            [[0, 1], [-5, 1], [-20, 1]],
            -5,
            25,
            lambda p: 0 < p < 20 and p != 5,
        )
        self.assertEqual(vr10.formatted, "(0, 5) U (5, 20)")

        # C11: closed [0, 20] + cubic non-dyadic rational root 1/3
        vr11 = pq.valid_range_1d(
            [[0, 1], [-5, 1], [-20, 1]],
            -5,
            25,
            lambda p: 0 <= p <= 20,
        )
        self.assertEqual(vr11.formatted, "[0, 20]")

        vr_cub = pq.valid_range_1d(
            [[2, -6, -1, 3]],
            -2,
            2,
            lambda p: p > 0 and 3 * p >= 1 and p * p < 2,
        )
        self.assertEqual(len(vr_cub.intervals), 1)
        self.assertTrue(vr_cub.intervals[0].lo_closed)
        self.assertEqual(vr_cub.intervals[0].lo, Fraction(1, 3))
        self.assertFalse(vr_cub.intervals[0].hi_root.is_rational)

    def test_flint_isolate_and_buchberger_direct(self) -> None:
        iso = pq.flint_isolate_factors(
            [
                [-2, 0, 1],
                [-3, 0, 1],
                [6, -4, -3, 2],
                [-1500001, 1000000],
            ]
        )
        self.assertEqual(iso["n_roots"], 6)
        self.assertEqual(iso["n_samples"], 7)
        roots = iso["roots"]
        samples = iso["samples"]
        self.assertEqual(roots[1].factor_mask, (1 << 0) | (1 << 2))
        self.assertEqual(roots[2].factor_mask, (1 << 0) | (1 << 2))
        self.assertEqual(roots[3].lo, Fraction(3, 2))
        self.assertEqual(roots[4].lo, Fraction(1500001, 1000000))
        for i in range(6):
            self.assertLess(samples[i], roots[i].lo)
            self.assertLessEqual(roots[i].lo, roots[i].hi)
            self.assertLess(roots[i].hi, samples[i + 1])

        # Buchberger elimination: circle x^2 + y^2 - 25 = 0, line x - p = 0, tangency y = 0
        gb = pq.flint_buchberger_elim(
            3,
            [
                [(1, (2, 0, 0)), (1, (0, 2, 0)), (-25, (0, 0, 0))],
                [(1, (1, 0, 0)), (-1, (0, 0, 1))],
                [(1, (0, 1, 0))],
            ],
        )
        self.assertFalse(gb["is_unit_ideal"])
        self.assertTrue(gb["has_uni_poly"])
        self.assertEqual(gb["uni_deg"], 2)
        iso_gb = pq.flint_isolate_factors([gb["uni_coeffs"]])
        self.assertEqual([r.lo for r in iso_gb["roots"]], [Fraction(-5), Fraction(5)])


class TestDemosAndFreeCADStep(unittest.TestCase):
    def test_list_models_schema(self) -> None:
        models = demos.list_models()
        ids = [m["id"] for m in models]
        self.assertEqual(
            ids,
            ["bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"],
        )
        req_keys = {
            "id",
            "name",
            "category",
            "description",
            "param_name",
            "param_label",
            "param_unit",
            "param_default",
            "param_default_exact",
            "dom_lo",
            "dom_hi",
            "step",
            "presets",
            "field_badge",
            "lean_ref",
        }
        for m in models:
            self.assertEqual(req_keys - set(m.keys()), set())
            self.assertEqual(m["category"], "v0.1")
            self.assertGreater(len(m["presets"]), 0)

    def test_valid_ranges_and_unknown_model(self) -> None:
        expected_fmt = {
            "bracket": "(0, 20)",
            "flange": "(25/2, 55/2)",
            "kissing_pipes": "(0, 10)",
            "tight_clearance": "[-5, 5]",
            "irrational_slot": "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))",
        }
        for mid, fmt in expected_fmt.items():
            vr = demos.get_valid_range(mid)
            self.assertEqual(vr["model_id"], mid)
            self.assertEqual(vr["formatted"], fmt)
            self.assertTrue(vr["flint_vr_used"])
            self.assertGreater(len(vr["intervals"]), 0)
            self.assertGreater(len(vr["bifurcations"]), 0)
            self.assertGreater(len(vr["samples"]), 0)

        # Irrational slot specifically has 4 irrational quadratic bifurcations
        vr_irr = demos.get_valid_range("irrational_slot")
        self.assertEqual(
            [b["exact"] for b in vr_irr["bifurcations"]],
            ["-sqrt(5)", "-sqrt(2)", "sqrt(2)", "sqrt(5)"],
        )
        self.assertTrue(all(b["is_quad"] and not b["is_rational"] for b in vr_irr["bifurcations"]))

        # Tight clearance highlights p = 0 shell-count bifurcation
        vr_tc = demos.get_valid_range("tight_clearance")
        self.assertEqual([b["exact"] for b in vr_tc["bifurcations"]], ["0"])
        self.assertTrue(vr_tc["bifurcations"][0]["valid_at_point"])

        with self.assertRaises(KeyError):
            demos.get_valid_range("nonexistent_model")
        with self.assertRaises(KeyError):
            demos.build_model("nonexistent_model")

    def test_invalid_parameters_fail_closed(self) -> None:
        invalid_cases = [
            ("bracket", "0"),
            ("bracket", "20"),
            ("bracket", "-1"),
            ("flange", "25/2"),
            ("flange", "55/2"),
            ("kissing_pipes", "0"),
            ("kissing_pipes", "10"),
            ("tight_clearance", "-6"),
            ("tight_clearance", "6"),
            ("irrational_slot", "0"),
            ("irrational_slot", "1"),
            ("irrational_slot", "5/2"),
            ("irrational_slot", "-3"),
        ]
        for mid, bad_p in invalid_cases:
            with self.assertRaises(pq.ParameterInvalidError) as ctx:
                demos.build_model(mid, bad_p)
            self.assertTrue(ctx.exception.reason)
            self.assertTrue(ctx.exception.p_exact)

    def test_all_demos_build_and_freecad_step_roundtrip(self) -> None:
        # Also verify tight_clearance regimes & bracket edge-tangent p=3 & irrational mirror
        for p_tc, exp_s in (("-2", 1), ("0", 1), ("1/100000000", 2), ("2", 2)):
            s, meta = demos.build_model("tight_clearance", p_tc)
            st = s.stats()
            self.assertEqual(st.n_sheets, exp_s)
            self.assertTrue(s.check_watertight())
            self.assertEqual(meta["extra_invariants"]["expected_shells"], exp_s)
            s.close()

        s_b3, _ = demos.build_model("bracket", "3")
        self.assertTrue(s_b3.check_watertight())
        s_b3.close()

        s_im, _ = demos.build_model("irrational_slot", "-7/4")
        self.assertTrue(s_im.check_watertight())
        s_im.close()

        # Export STEP AP214 for ALL 5 default demos and verify via brep_verify_step_watertight
        # AND real FreeCAD 1.1.3 / OCCT 7.9.2 (`verify_step_freecad.py`)!
        tmp_dir = Path(tempfile.mkdtemp(prefix="pybrep_step_verify_"))
        try:
            manifest_cases = []
            for mid in ("bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"):
                solid, meta = demos.build_model(mid)
                st = solid.stats()
                self.assertTrue(meta["valid"])
                self.assertTrue(solid.check_watertight(), f"{mid} mesh not watertight")
                self.assertGreater(st.exact_vol, 0.0)
                if mid == "flange":
                    self.assertEqual(st.field.degree, 4)
                    self.assertEqual(st.field.name, "Q(sqrt(2), sqrt(5))")
                if mid == "tight_clearance":
                    self.assertEqual(st.n_sheets, 2)
                    self.assertEqual(st.n_gverts, 16)

                step_path = tmp_dir / f"{mid}.step"
                srep = solid.export_step(step_path)
                self.assertTrue(srep.ok, f"{mid} STEP export failed: {srep.fail_reason}")
                self.assertEqual(srep.n_naked_edges, 0)
                self.assertEqual(srep.n_broken_loops, 0)
                self.assertEqual(srep.n_collapsed_verts, 0)
                solid.close()

                manifest_cases.append(
                    {
                        "name": mid,
                        "step_path": str(step_path),
                        "expected_shells": st.n_sheets,
                        "min_vol": st.exact_vol * 0.96,
                        "max_vol": st.exact_vol * 1.04,
                    }
                )

            freecadcmd = shutil.which("freecadcmd") or "/usr/bin/freecadcmd"
            if os.path.isfile(freecadcmd) and os.access(freecadcmd, os.X_OK):
                manifest_path = tmp_dir / "manifest.json"
                manifest_path.write_text(json.dumps({"cases": manifest_cases}, indent=2), encoding="utf-8")

                # Copy verifier outside repo so FreeCAD never creates __pycache__ in repo
                fc_verifier = tmp_dir / "verify_step_freecad.py"
                shutil.copy2(VERIFY_FREECAD_SCRIPT, fc_verifier)
                xdg_data = tmp_dir / "xdg_data"
                xdg_cfg = tmp_dir / "xdg_cfg"
                xdg_cache = tmp_dir / "xdg_cache"
                xdg_data.mkdir()
                xdg_cfg.mkdir()
                xdg_cache.mkdir()

                env = dict(os.environ)
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                env["XDG_DATA_HOME"] = str(xdg_data)
                env["XDG_CONFIG_HOME"] = str(xdg_cfg)
                env["XDG_CACHE_HOME"] = str(xdg_cache)

                proc = subprocess.run(
                    [freecadcmd, str(fc_verifier), "--pass", "--manifest", str(manifest_path)],
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                    check=False,
                )
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"FreeCAD STEP verification failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
                )
        finally:
            shutil.rmtree(tmp_dir, ignore_errors=True)


class TestBenchmarksSmoke(unittest.TestCase):
    def test_benchmarks_quick(self) -> None:
        report = benchmarks.run_all_benchmarks(quick=True)
        self.assertTrue(report["backends"]["flint_vr_active"])
        for row in report["ieee754_suite"]:
            self.assertTrue(row["pybrep_exact_ok"], f"IEEE-754 exactness failed: {row}")
            self.assertTrue(row["ieee754_failed"], f"Expected IEEE-754 to fail on {row['id']}")
        by_id = {row["id"]: row for row in report["cad_ab_suite"]}
        self.assertEqual(by_id["tight_clearance_1e8"]["pybrep_query"]["n_shells"], 2)
        self.assertTrue(by_id["tight_clearance_1e8"]["pybrep_query"]["watertight"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
