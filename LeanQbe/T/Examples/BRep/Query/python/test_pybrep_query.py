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
"""Comprehensive verification suite for `pybrep_query` (v0.1 + v0.2), `demos`, and `benchmarks`."""

from __future__ import annotations

import gc
import json
import math
import os
import shutil
import stat
import struct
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
import demos_v02  # noqa: E402
import pybrep_query as pq  # noqa: E402


class TestBackendAndRationals(unittest.TestCase):
    def test_backend_flint_vr_and_v02_active(self) -> None:
        info = pq.backend_info()
        self.assertTrue(info["brep_core"])
        self.assertTrue(info["flint_vr_active"], f"Expected FLINT VR active, got {info}")
        self.assertTrue(info["flint_solve_active"], f"Expected FLINT solve active, got {info}")
        self.assertTrue(info["nf_primitive_active"], f"Expected NF primitive active, got {info}")
        self.assertEqual(info["max_field_deg"], 16)
        self.assertEqual(info["capabilities"], 15)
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

    def test_solve_poly_system_live(self) -> None:
        x = pq.poly_var(0)
        res = pq.solve_poly_system(pq.PolySystem(1, [x**2 - 2], [(x, pq.INEQ_GT)]))
        self.assertTrue(res.is_zero_dim)
        self.assertEqual(len(res.roots), 1)
        self.assertTrue(res.roots[0].rur_certified)
        self.assertAlmostEqual(res.roots[0].approx_vals[0], math.sqrt(2.0), places=12)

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
            os.environ["PYBREP_CACHE_DIR"] = str(PYTHON_DIR / "forbidden_cache")
            with self.assertRaises(ValueError):
                _build.resolve_cache_dir()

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
        self.assertEqual(box_wp.minpoly_str(), "z")
        self.assertTrue(box_wp.check_watertight())
        self.assertTrue(box_wp.val().contains_point(10, 5, 3))
        self.assertFalse(box_wp.val().contains_point(25, 5, 3))

        bore = pq.Workplane("XY").workplane(offset=-1).center(10, 5).circle(2).extrude(8)
        drilled = box_wp.cut(bore)
        st_d = drilled.stats()
        self.assertTrue(drilled.check_watertight())
        self.assertEqual(st_d.genus, 1)
        self.assertAlmostEqual(st_d.exact_vol, 1200.0 - math.pi * 4.0 * 6.0, places=1)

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

        l_pts_cw = [(0, 0), (0, 10), (4, 10), (4, 4), (10, 4), (10, 0)]
        prism = pq.Workplane("XY").polygon(l_pts_cw).extrude(5)
        self.assertTrue(prism.check_watertight())
        self.assertAlmostEqual(prism.stats().exact_vol, 320.0, places=3)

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
        self.assertEqual(plate.minpoly_str(), "z^2 - 2")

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
        pt_q = pq.the_point_2d([pq.line_eq(3, 2, -1), pq.line_eq(5, -7, -2)])
        self.assertTrue(pt_q.is_rational)
        self.assertEqual(pt_q.x0, Fraction(11, 31))
        self.assertEqual(pt_q.y0, Fraction(-1, 31))

        pts2 = pq.solve_2d([pq.circle_eq(0, 0, 400), pq.line_eq(-1, 1, 0)])
        self.assertEqual(len(pts2), 2)
        self.assertEqual(pts2[0].d, 2)
        self.assertEqual(pts2[0].x1, Fraction(-10))
        self.assertEqual(pts2[1].x1, Fraction(10))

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

        pt_tiny = pq.the_point_2d(
            [
                pq.line_eq(1, 0, "-1000000001/100000000"),
                pq.line_eq(0, 1, 0),
                pq.halfspace_gt(1, 0, "-2000000001/200000000"),
            ]
        )
        self.assertEqual(pt_tiny.x0, Fraction(1000000001, 100000000))

        with self.assertRaises(ValueError):
            pq.the_point_2d([pq.circle_eq(0, 0, 400), pq.line_eq(-1, 1, 0)])
        with self.assertRaises(ValueError):
            pq.solve_2d([pq.line_eq(1, 1, 0), pq.line_eq(1, 1, -1)])

    def test_valid_range_c08_to_c11(self) -> None:
        vr8 = pq.valid_range_1d([[0, 1], [-20, 1]], -5, 25, lambda p: 0 < p < 20)
        self.assertTrue(vr8.flint_vr_used)
        self.assertEqual(vr8.formatted, "(0, 20)")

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

        vr10 = pq.valid_range_1d(
            [[0, 1], [-5, 1], [-20, 1]],
            -5,
            25,
            lambda p: 0 < p < 20 and p != 5,
        )
        self.assertEqual(vr10.formatted, "(0, 5) U (5, 20)")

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


class TestWave2FlintSolveAndNfPrimitive(unittest.TestCase):
    def test_the_solve_and_for_each_solve_ambiguity_guards(self) -> None:
        # Unfiltered Apollonius admits 2 real roots -> for_each_solve=2, the_solve fails closed
        apol_unfilt = demos_v02.apollonius_sys(require_pos_r=False)
        roots_a = pq.for_each_solve(apol_unfilt)
        self.assertEqual(len(roots_a), 2)
        self.assertTrue(all(r.rur_certified for r in roots_a))
        with self.assertRaises(ValueError):
            pq.the_solve(apol_unfilt)

        rt_a = pq.the_solve(demos_v02.apollonius_sys(require_pos_r=True))
        self.assertEqual(rt_a.field.deg, 2)
        self.assertTrue(rt_a.rur_certified)
        self.assertAlmostEqual(rt_a.approx_vals[0], (210 + 35 * math.sqrt(2)) / 34, places=10)
        self.assertAlmostEqual(rt_a.approx_vals[2], (-33 + 105 * math.sqrt(2)) / 17, places=10)

        # Unfiltered Tripod admits +-8*sqrt(2) -> for_each_solve=2, the_solve fails closed
        trip_unfilt = demos_v02.tripod_sys(require_pos_z=False)
        roots_t = pq.for_each_solve(trip_unfilt)
        self.assertEqual(len(roots_t), 2)
        with self.assertRaises(ValueError):
            pq.the_solve(trip_unfilt)

        rt_t = pq.the_solve(demos_v02.tripod_sys(require_pos_z=True))
        self.assertEqual(rt_t.field.deg, 2)
        self.assertAlmostEqual(rt_t.approx_vals[0], 12.0, places=12)
        self.assertAlmostEqual(rt_t.approx_vals[1], 13.0, places=12)
        self.assertAlmostEqual(rt_t.approx_vals[2], 8.0 * math.sqrt(2.0), places=10)

        # Degree-8 3-radical and degree-4 pentagon
        rt_tr = pq.the_solve(demos_v02.truss_3radical_sys())
        self.assertEqual(rt_tr.field.deg, 8)
        self.assertEqual(rt_tr.field.minpoly_str, "z^8 - 40z^6 + 352z^4 - 960z^2 + 576")

        rt_pg = pq.the_solve(demos_v02.pentagon_sys())
        self.assertEqual(rt_pg.field.deg, 4)
        self.assertEqual(rt_pg.field.minpoly_str, "16z^4 - 20z^2 + 5")
        self.assertAlmostEqual(rt_pg.approx_vals[0], math.cos(2 * math.pi / 5), places=12)
        self.assertAlmostEqual(rt_pg.approx_vals[1], math.sin(2 * math.pi / 5), places=12)

    def test_flint_nf_join_primitive_d5_collapse_and_eval_sign(self) -> None:
        f2 = pq.AlgField(2, (-2, 0, 1), Fraction(1), Fraction(3, 2), math.sqrt(2.0), "z^2 - 2")
        f3 = pq.AlgField(2, (-3, 0, 1), Fraction(3, 2), Fraction(2), math.sqrt(3.0), "z^2 - 3")

        j23 = pq.flint_nf_join_primitive(f2, f3)
        self.assertEqual(j23.joined.deg, 4)
        self.assertEqual(len(j23.a_in_joined), 4)
        self.assertEqual(len(j23.b_in_joined), 4)

        # Shared-subfield collapse (D5 splitting): Q(sqrt(2)) join Q(sqrt(2)) stays deg 2
        j22 = pq.flint_nf_join_primitive(f2, f2)
        self.assertEqual(j22.joined.deg, 2)

        # Q(sqrt(2)+sqrt(3)) join Q(sqrt(2)) stays deg 4 (collapses subfield!)
        j23_2 = pq.flint_nf_join_primitive(j23.joined, f2)
        self.assertEqual(j23_2.joined.deg, 4)

        # Exact sign evaluation in Q(sqrt(2))
        self.assertEqual(pq.flint_nf_eval_sign(f2, [Fraction(-141421356, 100000000), 1]), 1)
        self.assertEqual(pq.flint_nf_eval_sign(f2, [Fraction(-141421357, 100000000), 1]), -1)
        self.assertEqual(pq.flint_nf_eval_sign(f2, [-2, 0, 1]), 0)

    def test_rur_cert_verify_and_tamper_reject(self) -> None:
        sys_p = demos_v02.pentagon_sys()
        rt = pq.the_solve(sys_p)
        self.assertTrue(pq.flint_solve_check_rur_cert(sys_p, rt))

        # Tamper with coordinate 0 constant term by +1/1000 -> MUST REJECT!
        bad_row0 = (rt.coords[0][0] + Fraction(1, 1000),) + rt.coords[0][1:]
        tampered = pq.SolveRoot(
            field=rt.field,
            coords=(bad_row0, rt.coords[1]),
            approx_vals=rt.approx_vals,
            rur_certified=False,
        )
        self.assertFalse(pq.flint_solve_check_rur_cert(sys_p, tampered))

        # Root violating z > 0 inequality must be rejected by filtered tripod system
        neg_trip = [
            r for r in pq.for_each_solve(demos_v02.tripod_sys(require_pos_z=False))
            if r.approx_vals[2] < 0
        ]
        self.assertEqual(len(neg_trip), 1)
        self.assertFalse(
            pq.flint_solve_check_rur_cert(demos_v02.tripod_sys(require_pos_z=True), neg_trip[0])
        )

    def test_negative_pos_dim_deg_exceeded_and_v02_ffi_bounds(self) -> None:
        # Underconstrained x + y - 1 = 0 -> PositiveDimError
        x, y = pq.poly_var(0), pq.poly_var(1)
        with self.assertRaises(pq.PositiveDimError):
            pq.flint_solve_system(pq.PolySystem(2, [x + y - 1]))

        # Degree exceeded: deg-8 system with max_deg=4 -> DegreeExceededError
        a, b, c = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2)
        with self.assertRaises(pq.DegreeExceededError):
            pq.flint_solve_system(
                pq.PolySystem(
                    3,
                    [a**2 - 2, b**2 - 3, c**2 - 5],
                    [(a, pq.INEQ_GT), (b, pq.INEQ_GT), (c, pq.INEQ_GT)],
                    max_deg=4,
                )
            )

        # Strict FFI bounds validation
        for bad_nvars in (0, -1, 17, True, False):
            with self.assertRaises(ValueError):
                pq.PolySystem(bad_nvars, [x - 1])  # type: ignore[arg-type]
        for bad_max_deg in (-1, 17, True):
            with self.assertRaises(ValueError):
                pq.PolySystem(1, [x - 1], max_deg=bad_max_deg)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.PolyTerm(1, ((0, -1),))
        with self.assertRaises(ValueError):
            pq.PolyTerm(1, ((0, True),))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.PolySystem(1, [pq.poly_var(2) - 1])

    def test_alg_pool_ops_and_primitives(self) -> None:
        with pq.AlgPool() as pool:
            s2 = pool.rat(2).sqrt()
            s3 = pool.rat(3).sqrt()
            inv_sum = pool.rat(1) / (s2 + s3)
            # 1 / (sqrt(2) + sqrt(3)) == sqrt(3) - sqrt(2)
            diff = inv_sum - (s3 - s2)
            self.assertEqual(diff.sgn(), 0)
            self.assertAlmostEqual(inv_sum.to_double(), math.sqrt(3.0) - math.sqrt(2.0), places=12)
            with self.assertRaises(ArithmeticError):
                _ = s2 / pool.rat(0)
            with self.assertRaises(ValueError):
                _ = pool.rat(-1).sqrt()

            # Exact primitive over Q(sqrt(2), sqrt(3))
            cone = pool.make_cone_z(s2, s3, 3, 1, 0, 4)
            self.assertTrue(cone.check_watertight())
            self.assertEqual(cone.stats().field.degree, 4)
            cone.close()


class TestDemosAndFreeCADStep(unittest.TestCase):
    def test_list_models_schema(self) -> None:
        models = demos.list_models()
        ids = [m["id"] for m in models]
        self.assertEqual(
            ids,
            [
                "bracket",
                "flange",
                "kissing_pipes",
                "tight_clearance",
                "irrational_slot",
                "truss_3radical",
                "apollonius_pocket",
                "pentagon_flange",
                "tripod_boss",
            ],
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
        v01_ids = {"bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"}
        for m in models:
            self.assertEqual(req_keys - set(m.keys()), set())
            exp_cat = "v0.1" if m["id"] in v01_ids else "v0.2"
            self.assertEqual(m["category"], exp_cat)
            self.assertGreater(len(m["presets"]), 0)

    def test_valid_ranges_and_unknown_model(self) -> None:
        expected_fmt = {
            "bracket": "(0, 20)",
            "flange": "(25/2, 55/2)",
            "kissing_pipes": "(0, 10)",
            "tight_clearance": "[-5, 5]",
            "irrational_slot": "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))",
            "truss_3radical": "(0, 7/2)",
            "apollonius_pocket": "(0, 8)",
            "pentagon_flange": "(8, 18)",
            "tripod_boss": "(3, 7)",
        }
        for mid, fmt in expected_fmt.items():
            vr = demos.get_valid_range(mid)
            self.assertEqual(vr["model_id"], mid)
            self.assertEqual(vr["formatted"], fmt)
            self.assertTrue(vr["flint_vr_used"])
            self.assertGreater(len(vr["intervals"]), 0)
            self.assertGreater(len(vr["bifurcations"]), 0)
            self.assertGreater(len(vr["samples"]), 0)

        vr_irr = demos.get_valid_range("irrational_slot")
        self.assertEqual(
            [b["exact"] for b in vr_irr["bifurcations"]],
            ["-sqrt(5)", "-sqrt(2)", "sqrt(2)", "sqrt(5)"],
        )
        self.assertTrue(all(b["is_quad"] and not b["is_rational"] for b in vr_irr["bifurcations"]))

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
            ("truss_3radical", "0"),
            ("truss_3radical", "7/2"),
            ("truss_3radical", "-1"),
            ("apollonius_pocket", "0"),
            ("apollonius_pocket", "8"),
            ("apollonius_pocket", "-1"),
            ("pentagon_flange", "8"),
            ("pentagon_flange", "18"),
            ("pentagon_flange", "5"),
            ("tripod_boss", "3"),
            ("tripod_boss", "7"),
            ("tripod_boss", "1"),
        ]
        for mid, bad_p in invalid_cases:
            with self.assertRaises(pq.ParameterInvalidError) as ctx:
                demos.build_model(mid, bad_p)
            self.assertTrue(ctx.exception.reason)
            self.assertTrue(ctx.exception.p_exact)

    def test_v02_demos_parametric_scrub_presets(self) -> None:
        for mid, valid_ps in (
            ("truss_3radical", ("1", "3")),
            ("apollonius_pocket", ("1", "6")),
            ("pentagon_flange", ("10", "17")),
            ("tripod_boss", ("4", "6")),
        ):
            for p_str in valid_ps:
                solid, meta = demos.build_model(mid, p_str)
                self.assertTrue(meta["valid"])
                self.assertEqual(meta["category"], "v0.2")
                self.assertTrue(meta["rur_certified"])
                self.assertTrue(meta["d5_splitting"])
                self.assertTrue(solid.check_watertight(), f"{mid} p={p_str} not watertight")
                solid.close()

    def test_all_demos_build_and_freecad_step_roundtrip(self) -> None:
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

        all_ids = (
            "bracket",
            "flange",
            "kissing_pipes",
            "tight_clearance",
            "irrational_slot",
            "truss_3radical",
            "apollonius_pocket",
            "pentagon_flange",
            "tripod_boss",
        )
        v02_expected_deg = {
            "truss_3radical": 8,
            "apollonius_pocket": 2,
            "pentagon_flange": 4,
            "tripod_boss": 2,
        }

        tmp_dir = Path(tempfile.mkdtemp(prefix="pybrep_step_verify_"))
        try:
            manifest_cases = []
            for mid in all_ids:
                solid, meta = demos.build_model(mid)
                st = solid.stats()
                self.assertTrue(meta["valid"])
                self.assertTrue(solid.check_watertight(), f"{mid} mesh not watertight")
                self.assertGreater(st.exact_vol, 0.0)
                self.assertEqual(meta["minpoly"], solid.minpoly_str())

                if mid == "flange":
                    self.assertEqual(st.field.degree, 4)
                    self.assertEqual(st.field.name, "Q(sqrt(2), sqrt(5))")
                if mid == "tight_clearance":
                    self.assertEqual(st.n_sheets, 2)
                    self.assertEqual(st.n_gverts, 16)
                if mid in v02_expected_deg:
                    self.assertEqual(meta["category"], "v0.2")
                    self.assertEqual(st.field.degree, v02_expected_deg[mid])
                    self.assertTrue(meta["rur_certified"])
                    self.assertTrue(meta["d5_splitting"])
                    pin, pout = demos_v02.DEMOS_V02_PROBES[mid]
                    self.assertTrue(solid.contains_point(*pin), f"{mid} interior probe {pin} failed")
                    self.assertFalse(solid.contains_point(*pout), f"{mid} exterior probe {pout} failed")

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
                    timeout=180,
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


class TestVerifiedX64LiveWiring(unittest.TestCase):
    def test_all_five_verified_images_live_on_silicon(self) -> None:
        info = pq.backend_info()
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") == "1":
            self.assertFalse(info["verified_x64_active"])
            return
        self.assertTrue(info["verified_x64_active"], f"Expected verified x86-64 active: {info}")
        self.assertEqual(info["verified_x64_active_mask"], 63)
        for img in (
            "pure_gpr_full",
            "constraints_solve",
            "step_export",
            "validmap2d_cert",
            "slvs1_krawczyk",
            "rur_nfp",
        ):
            self.assertTrue(info["verified_x64_images"][img], f"Missing verified image {img}")

        pq.reset_verified_x64_stats()

        # 1. PureGprFull + StepExport live silicon check
        box_a = pq.Solid.make_box(0, 0, 0, 10, 10, 10)
        box_b = pq.Solid.make_box(5, 0, 0, 15, 10, 10)
        diff = box_a.cut(box_b)
        self.assertTrue(diff.check_watertight(segs_per_quad=8))
        canon_step = diff.export_step_canonical_x64()
        self.assertIn(b"ISO-10303-21;", canon_step)
        self.assertIn(b"CLOSED_SHELL", canon_step)
        self.assertIn(b"END-ISO-10303-21;", canon_step)
        _, srep = diff.export_step_bytes()
        self.assertTrue(srep.ok)
        diff.close()
        box_b.close()
        box_a.close()

        # 2. NativeConstraintsSolve live silicon check
        self.assertEqual(pq.quad_sgn(3, -2, 2), 1)
        pts = pq.solve_2d([pq.circle_eq(0, 0, 1), pq.circle_eq(1, 0, 1)])
        self.assertEqual(len(pts), 2)

        # 3. NativeValidMap2DCert live silicon pass + tamper reject
        self.assertTrue(pq.check_vm2d_cell_bounds(0, 10, 0, 10, 5, 5, 0, 1, 1, 1))
        self.assertFalse(pq.check_vm2d_cell_bounds(0, 10, 0, 10, 5, 5, 0, 1, 0, 1))
        fibers = [(0, 10, 5, 1), (10, 20, 15, 1)]
        cells = [
            (0, 10, 0, 10, 5, 5, 0, 1, 1, 1),
            (0, 10, 10, 20, 5, 15, 0, 0, 0, 1),
            (10, 20, 0, 20, 15, 10, 1, 1, 1, 1),
        ]
        self.assertTrue(pq.check_vm2d_cover(fibers, cells, (0, 20), (0, 20)))
        bad_cells = list(cells)
        bad_cells[2] = (10, 20, 1, 20, 15, 10, 1, 1, 1, 1)  # gap at v=[0,1]
        self.assertFalse(pq.check_vm2d_cover(fibers, bad_cells, (0, 20), (0, 20)))

        # 4. NativeSlvs1Krawczyk live silicon Krawczyk certification + tamper reject
        # System: x^2 + y^2 - 1 = 0, (x - 1)^2 + y^2 - 1 = 0 at (1/2, sqrt(3)/2)
        n_vars, m_eqs, n_nodes, n_consts = 2, 2, 10, 1
        exp_len = pq.slvs1_expected_bytes(0, n_vars, m_eqs, n_nodes, n_consts, 0)
        scr_len = pq.slvs1_scratch_bytes(0, n_vars, m_eqs, n_nodes)
        self.assertGreater(exp_len, 64)
        self.assertGreater(scr_len, 0)
        # DAG nodes: (op, a, b, pad)
        nodes = [
            (1, 0, 0, 0),  # 0: x
            (1, 1, 0, 0),  # 1: y
            (0, 0, 0, 0),  # 2: const 1.0
            (8, 0, 0, 0),  # 3: x^2
            (8, 1, 0, 0),  # 4: y^2
            (2, 3, 4, 0),  # 5: x^2 + y^2
            (3, 5, 2, 0),  # 6: f0 = x^2 + y^2 - 1
            (3, 0, 2, 0),  # 7: x - 1
            (8, 7, 0, 0),  # 8: (x - 1)^2
            (3, 2, 2, 0),  # placeholder overwritten below
        ]
        # Need 11 nodes: add (x-1)^2 + y^2, then subtract 1
        nodes[9] = (2, 8, 4, 0)  # 9: (x-1)^2 + y^2
        nodes.append((3, 9, 2, 0))  # 10: f1 = (x-1)^2 + y^2 - 1
        n_nodes = len(nodes)
        exp_len = pq.slvs1_expected_bytes(0, n_vars, m_eqs, n_nodes, n_consts, 0)
        scr_len = pq.slvs1_scratch_bytes(0, n_vars, m_eqs, n_nodes)
        s3 = math.sqrt(3.0)
        # J = [[1, s3], [-1, s3]] => R = [[0.5, -0.5], [1/(2*s3), 1/(2*s3)]]
        r_mat = [0.5, -0.5, 0.5 / s3, 0.5 / s3]
        hdr = struct.pack(
            "<IIIIIIIIddQQ",
            0x3153564C,
            1,
            0,
            n_vars,
            m_eqs,
            n_nodes,
            n_consts,
            0,
            1e-9,
            0.5,
            exp_len,
            0,
        )
        body = (
            b"".join(struct.pack("<IIII", *nd) for nd in nodes)
            + struct.pack("<d", 1.0)
            + struct.pack("<II", 6, 10)
            + struct.pack("<II", 0, 1)
            + struct.pack("<dd", 0.5, 0.5 * s3)
            + struct.pack("<dd", 1e-6, 1e-6)
            + struct.pack("<dddd", *r_mat)
        )
        pkt = hdr + body
        self.assertEqual(len(pkt), exp_len)
        rc, out_bs = pq.slvs1_check_krawczyk(pkt, scr_len)
        self.assertEqual(rc, 1)  # SLVS1_OK_KRAWCZYK
        status_u64, dof_u64, max_res, kappa_inf, cert_rad, _ = struct.unpack("<QQdddQ", out_bs)
        self.assertEqual(status_u64, 1)
        self.assertEqual(dof_u64, 0)
        self.assertLess(max_res, 1e-12)
        self.assertLess(kappa_inf, 1e-3)
        self.assertAlmostEqual(cert_rad, 1e-6, places=12)

        # Tampered candidate x_star must fail closed (SLVS1_ERR_RESIDUAL = 4)
        bad_body = (
            b"".join(struct.pack("<IIII", *nd) for nd in nodes)
            + struct.pack("<d", 1.0)
            + struct.pack("<II", 6, 10)
            + struct.pack("<II", 0, 1)
            + struct.pack("<dd", 0.6, 0.5 * s3)
            + struct.pack("<dd", 1e-6, 1e-6)
            + struct.pack("<dddd", *r_mat)
        )
        rc_bad, _ = pq.slvs1_check_krawczyk(hdr + bad_body, scr_len)
        self.assertEqual(rc_bad, 4)

        stats = pq.verified_x64_stats()
        self.assertGreater(stats["pure_gpr_full"]["distinct_syms"], 0)
        self.assertGreater(stats["constraints_solve"]["distinct_syms"], 0)
        self.assertEqual(stats["step_export"]["distinct_syms"], 4)
        self.assertEqual(stats["validmap2d_cert"]["distinct_syms"], 3)
        self.assertEqual(stats["slvs1_krawczyk"]["distinct_syms"], 3)
        self.assertTrue(stats["rur_nfp"]["active"])
        self.assertEqual(stats["constraints_solve"]["fallbacks"], 0)
        self.assertGreater(stats["total_calls"], 0)

        # P1-3 FFI bounds regressions: negative, bool, and oversized lengths must raise ValueError
        with self.assertRaises(ValueError):
            pq.slvs1_check_krawczyk(pkt, -1)
        with self.assertRaises(ValueError):
            pq.slvs1_check_krawczyk(pkt, scr_len, -1)
        with self.assertRaises(ValueError):
            pq.slvs1_check_krawczyk(pkt, True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.slvs1_check_krawczyk(pkt, scr_len, False)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.slvs1_check_krawczyk(pkt, 1 << 30)
        with self.assertRaises(ValueError):
            pq.slvs1_expected_bytes(-1, 1, 1, 1, 1, 0)
        with self.assertRaises(ValueError):
            pq.slvs1_scratch_bytes(0, True, 1, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.check_vm2d_cell_bounds(-1, 10, 0, 10, 5, 5, 0, 1, 1, 1)
        with self.assertRaises(ValueError):
            pq.check_vm2d_cell_bounds(0, 10, 0, 10, 5, 5, 0, True, 1, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pq.check_vm2d_cover(fibers, cells, (-1, 20), (0, 20))


if __name__ == "__main__":
    unittest.main(verbosity=2)
