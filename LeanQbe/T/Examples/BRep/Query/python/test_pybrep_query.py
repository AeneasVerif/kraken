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
                env.pop("LD_PRELOAD", None)
                env.pop("ASAN_OPTIONS", None)
                env.pop("UBSAN_OPTIONS", None)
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
    def test_all_seven_verified_images_live_on_silicon(self) -> None:
        info = pq.backend_info()
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") == "1":
            self.assertFalse(info["verified_x64_active"])
            return
        self.assertTrue(info["verified_x64_active"], f"Expected verified x86-64 active: {info}")
        self.assertEqual(info["verified_x64_active_mask"], 255)
        for img in (
            "pure_gpr_full",
            "constraints_solve",
            "step_export",
            "validmap2d_cert",
            "slvs1_krawczyk",
            "rur_nfp",
            "slvs2_krawczyk",
            "step_verify",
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
        step214_bytes, srep = diff.export_step_bytes(schema="ap214")
        self.assertTrue(srep.ok)
        self.assertTrue(srep.step_verified_x64)
        self.assertTrue(srep.step_export_v2_used)
        self.assertEqual(srep.schema, "ap214")
        self.assertIn(b"AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }", step214_bytes)
        step242_bytes, srep242 = diff.export_step_bytes(schema="ap242")
        self.assertTrue(srep242.ok)
        self.assertTrue(srep242.step_verified_x64)
        self.assertTrue(srep242.step_export_v2_used)
        self.assertEqual(srep242.schema, "ap242")
        self.assertIn(
            b"AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }",
            step242_bytes,
        )
        # Verify on-disk strict NativeBRepStepVerify accepts valid and rejects tampered STEP
        with tempfile.TemporaryDirectory() as td:
            good_p = Path(td) / "good_ap242.step"
            good_p.write_bytes(step242_bytes)
            v_ok = pq.verify_step_file_x64(good_p, strict=True)
            self.assertTrue(v_ok.ok and v_ok.step_verified_x64 and v_ok.x64_err_code == 0)
            bad_p = Path(td) / "bad_eof.step"
            bad_p.write_bytes(step242_bytes.replace(b"END-ISO-10303-21;\n", b""))
            v_bad = pq.verify_step_file_x64(bad_p, strict=True)
            self.assertFalse(v_bad.ok)
            self.assertNotEqual(v_bad.x64_err_code, 0)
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
        n_vars, m_eqs, n_nodes, n_consts = 2, 2, 11, 1
        nodes = [
            (1, 0, 0, 0),
            (1, 1, 0, 0),
            (0, 0, 0, 0),
            (8, 0, 0, 0),
            (8, 1, 0, 0),
            (2, 3, 4, 0),
            (3, 5, 2, 0),
            (3, 0, 2, 0),
            (8, 7, 0, 0),
            (2, 8, 4, 0),
            (3, 9, 2, 0),
        ]
        exp_len = pq.slvs1_expected_bytes(0, n_vars, m_eqs, n_nodes, n_consts, 0)
        scr_len = pq.slvs1_scratch_bytes(0, n_vars, m_eqs, n_nodes)
        s3 = math.sqrt(3.0)
        r_mat = [0.5, -0.5, 0.5 / s3, 0.5 / s3]
        hdr = struct.pack(
            "<IIIIIIIIddQQ",
            0x3153564C, 1, 0, n_vars, m_eqs, n_nodes, n_consts, 0, 1e-9, 0.5, exp_len, 0,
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
        self.assertEqual(rc, 1)
        status_u64, dof_u64, max_res, kappa_inf, cert_rad, _ = struct.unpack("<QQdddQ", out_bs)
        self.assertEqual(status_u64, 1)
        self.assertEqual(dof_u64, 0)
        self.assertLess(max_res, 1e-12)
        self.assertLess(kappa_inf, 1e-3)
        self.assertAlmostEqual(cert_rad, 1e-6, places=12)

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

        # 5. NativeSlvs2Krawczyk live silicon check (all 6 exported symbols!)
        exp2 = pq.slvs2_expected_bytes(0, n_vars, m_eqs, n_nodes, n_consts, 0)
        scr2 = pq.slvs2_scratch_bytes(0, n_vars, m_eqs, n_nodes)
        self.assertEqual(exp2, exp_len)
        self.assertGreater(scr2, 0)
        rc2, out2 = pq.slvs2_check_krawczyk(pkt, scr2)
        self.assertEqual(rc2, 1)
        self.assertEqual(struct.unpack("<QQdddQ", out2)[0], 1)
        rc2_bad, _ = pq.slvs2_check_krawczyk(hdr + bad_body, scr2)
        self.assertEqual(rc2_bad, 4)
        bs, bc = pq.slvs2_ball_sin_cos(0.5)
        ba = pq.slvs2_ball_asin(0.5)
        bac = pq.slvs2_ball_acos(0.5)
        self.assertAlmostEqual(bs[3], math.sin(0.5), places=12)
        self.assertAlmostEqual(bc[3], math.cos(0.5), places=12)
        self.assertAlmostEqual(ba[3], math.asin(0.5), places=12)
        self.assertAlmostEqual(bac[3], math.acos(0.5), places=12)

        stats = pq.verified_x64_stats()
        self.assertEqual(stats["active_mask"], 255)
        self.assertGreater(stats["pure_gpr_full"]["distinct_syms"], 0)
        self.assertGreater(stats["constraints_solve"]["distinct_syms"], 0)
        self.assertEqual(stats["step_export"]["distinct_syms"], 4)
        self.assertTrue(stats["step_verify"]["active"])
        self.assertGreater(stats["step_verify"]["calls"], 0)
        self.assertEqual(stats["validmap2d_cert"]["distinct_syms"], 3)
        self.assertEqual(stats["slvs1_krawczyk"]["distinct_syms"], 3)
        self.assertEqual(stats["slvs2_krawczyk"]["distinct_syms"], 6)
        self.assertTrue(stats["rur_nfp"]["active"])
        self.assertEqual(stats["constraints_solve"]["fallbacks"], 0)
        self.assertGreater(stats["total_calls"], 0)

        # FFI bounds regressions: negative, bool, and oversized lengths must raise ValueError
        for bad_call in (
            lambda: pq.slvs1_check_krawczyk(pkt, -1),
            lambda: pq.slvs1_check_krawczyk(pkt, scr_len, -1),
            lambda: pq.slvs1_check_krawczyk(pkt, True),  # type: ignore[arg-type]
            lambda: pq.slvs1_check_krawczyk(pkt, scr_len, False),  # type: ignore[arg-type]
            lambda: pq.slvs1_check_krawczyk(pkt, 1 << 30),
            lambda: pq.slvs1_expected_bytes(-1, 1, 1, 1, 1, 0),
            lambda: pq.slvs1_scratch_bytes(0, True, 1, 1),  # type: ignore[arg-type]
            lambda: pq.slvs2_check_krawczyk(pkt, -1),
            lambda: pq.slvs2_check_krawczyk(pkt, scr2, -1),
            lambda: pq.slvs2_check_krawczyk(pkt, True),  # type: ignore[arg-type]
            lambda: pq.slvs2_check_krawczyk(pkt, 1 << 30),
            lambda: pq.slvs2_expected_bytes(-1, 1, 1, 1, 1, 0),
            lambda: pq.slvs2_scratch_bytes(0, False, 1, 1),  # type: ignore[arg-type]
            lambda: pq.slvs2_ball_sin_cos(float("nan")),
            lambda: pq.check_vm2d_cell_bounds(-1, 10, 0, 10, 5, 5, 0, 1, 1, 1),
            lambda: pq.check_vm2d_cell_bounds(0, 10, 0, 10, 5, 5, 0, True, 1, 1),  # type: ignore[arg-type]
            lambda: pq.check_vm2d_cover(fibers, cells, (-1, 20), (0, 20)),
        ):
            with self.assertRaises(ValueError):
                bad_call()


def _verify_steps_freecad(cases: list[dict[str, Any]]) -> None:
    if not os.path.isfile("/usr/bin/freecadcmd"):
        return
    out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux"
    out_dir.mkdir(parents=True, exist_ok=True)
    fc_verifier = out_dir / "verify_step_freecad.py"
    fc_verifier.write_bytes(VERIFY_FREECAD_SCRIPT.read_bytes())
    manifest = out_dir / f"v03_manifest_{os.getpid()}.json"
    manifest.write_text(json.dumps({"cases": cases}, indent=2), encoding="utf-8")
    env = dict(os.environ)
    env.pop("LD_PRELOAD", None)
    env.pop("ASAN_OPTIONS", None)
    env.pop("UBSAN_OPTIONS", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        ["/usr/bin/freecadcmd", str(fc_verifier), str(manifest)],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    if proc.returncode != 0:
        raise AssertionError(f"FreeCAD 1.1.3 STEP check failed:\n{proc.stdout}\n{proc.stderr}")


class TestV03Slvs2NearSolve(unittest.TestCase):
    def test_two_branch_and_trig_crank_slider_plus_fold_domain_reject(self) -> None:
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") == "1":
            return
        # 1. 2-branch symmetric circle-circle disambiguation -> B-Rep solid + FreeCAD STEP
        x, y = pq.poly_var(0), pq.poly_var(1)
        sys_2b = pq.PolySystem(2, [x ** 2 + y ** 2 - 25, (x - 6) ** 2 + y ** 2 - 25])
        rt_hi = pq.the_solve_near(sys_2b, [3.0, 3.8])
        rt_lo = pq.the_solve_near(sys_2b, [3.0, -3.8])
        self.assertTrue(rt_hi.krawczyk_certified and rt_lo.krawczyk_certified)
        self.assertAlmostEqual(rt_hi.values[0], 3.0, places=10)
        self.assertAlmostEqual(rt_hi.values[1], 4.0, places=10)
        self.assertAlmostEqual(rt_lo.values[1], -4.0, places=10)

        out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "v03_steps"
        out_dir.mkdir(parents=True, exist_ok=True)
        step_2b = out_dir / "the_solve_near_2branch.step"
        with pq.AlgPool() as pool:
            _, (ax, ay) = pool.the_solve_near(sys_2b, [3.0, 3.8], max_den=10000)
            plate = pool.make_box3(-4, -2, 0, 12, 10, 4)
            boss = pool.make_cyl_z(ax, ay, 2, 2, 8)
            sol = plate.union(boss)
            vol_2b = sol.stats().exact_vol
            rep = sol.export_step(step_2b)
            self.assertTrue(rep.ok)
            sol.close(); boss.close(); plate.close()

        # 2. Transcendental trig crank-slider (SIN/COS + ASIN) backed live by verified x86-64 SLVS2
        th, xs, phi = pq.dag_var(0), pq.dag_var(1), pq.dag_var(2)
        sys_trig = pq.DagSystem(
            3,
            [
                (xs - 4 * pq.dag_cos(th)) ** 2 + (4 * pq.dag_sin(th)) ** 2 - 100,
                th - 0.6,
                phi - pq.dag_asin(0.4 * pq.dag_sin(th)),
            ],
        )
        rt_t = pq.the_solve_near(sys_trig, [0.5, 13.0, 0.2])
        self.assertTrue(rt_t.krawczyk_certified)
        self.assertEqual(rt_t.wire_version, 2)
        exp_xs = 4.0 * math.cos(0.6) + math.sqrt(100.0 - (4.0 * math.sin(0.6)) ** 2)
        self.assertAlmostEqual(rt_t.values[1], exp_xs, places=10)
        self.assertAlmostEqual(rt_t.values[2], math.asin(0.4 * math.sin(0.6)), places=10)

        step_trig = out_dir / "the_solve_near_crank_slider.step"
        with pq.AlgPool() as pool:
            _, (_, xs_a, _) = pool.the_solve_near(sys_trig, [0.5, 13.0, 0.2], max_den=10000)
            rail = pool.make_box3(-2, -3, 0, 18, 3, 4)
            slider = pool.make_cyl_z(xs_a, 0, 2, 2, 9)
            sol_t = rail.union(slider)
            vol_t = sol_t.stats().exact_vol
            rep_t = sol_t.export_step(step_trig)
            self.assertTrue(rep_t.ok)
            sol_t.close(); slider.close(); rail.close()

        # 3. Fail-closed fold singularity (tangent circles) & transcendental domain violation
        sys_fold = pq.PolySystem(2, [x ** 2 + y ** 2 - 1, (x - 2) ** 2 + y ** 2 - 1])
        with self.assertRaises(pq.KrawczykCertError) as ctx_f:
            pq.the_solve_near(sys_fold, [1.0, 0.0], box_rad=1e-4)
        self.assertIn(ctx_f.exception.status, (pq.SLVS1_ERR_RANK, pq.SLVS1_ERR_KRAWCZYK))

        u = pq.dag_var(0)
        sys_dom = pq.DagSystem(1, [pq.dag_asin(u) - 0.1])
        with self.assertRaises(pq.KrawczykCertError) as ctx_d:
            pq.the_solve_near(sys_dom, [1.5])
        self.assertIn(ctx_d.exception.status, (pq.SLVS1_ERR_DOMAIN, pq.SLVS1_ERR_RESIDUAL))

        _verify_steps_freecad(
            [
                {"name": "near_2branch", "step": str(step_2b), "min_vol": vol_2b * 0.99, "max_vol": vol_2b * 1.01},
                {"name": "near_crank_slider", "step": str(step_trig), "min_vol": vol_t * 0.99, "max_vol": vol_t * 1.01},
            ]
        )


class TestV03DmOwenSitharam(unittest.TestCase):
    def test_owen_24var_truss_sitharam_3d_and_fail_closed(self) -> None:
        # 1. Owen 24-var 2D delta truss + sparse RUR tamper reject + B-Rep STEP
        sketch_2d = pq.build_owen_delta_truss_24var()
        res_2d, st_2d = pq.solve_owen_2d(sketch_2d)
        self.assertEqual(len(res_2d.roots), 1)
        self.assertEqual(res_2d.roots[0].field.deg, 4)
        self.assertTrue(res_2d.roots[0].rur_certified)
        self.assertEqual(st_2d.n_vars, 24)

        full_sys = sketch_2d.to_sparse_system()
        self.assertTrue(pq.flint_solve_check_rur_cert_sparse(full_sys, res_2d.roots[0]))
        bad_coords = list(res_2d.roots[0].coords)
        bad_coords[4] = tuple(c + (1 if i == 0 else 0) for i, c in enumerate(bad_coords[4]))
        bad_rt = pq.SolveRoot(
            field=res_2d.roots[0].field,
            coords=tuple(bad_coords),
            approx_vals=res_2d.roots[0].approx_vals,
            rur_certified=False,
        )
        self.assertFalse(pq.flint_solve_check_rur_cert_sparse(full_sys, bad_rt))

        out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "v03_steps"
        out_dir.mkdir(parents=True, exist_ok=True)
        step_owen = out_dir / "owen_delta_truss_24var.step"
        sol_owen = pq.build_owen_delta_truss_solid(res_2d.roots[0])
        vol_owen = sol_owen.stats().exact_vol
        rep_o = sol_owen.export_step(step_owen)
        self.assertTrue(rep_o.ok)
        self.assertEqual(sol_owen.stats().field.degree, 4)
        sol_owen.close()

        # 2. Sitharam 24-var 3D space truss
        res_3d, st_3d = pq.solve_sitharam_3d(pq.build_sitharam_space_truss_24var())
        self.assertEqual(len(res_3d.roots), 1)
        self.assertEqual(res_3d.roots[0].field.deg, 4)
        self.assertTrue(res_3d.roots[0].rur_certified)
        self.assertEqual(st_3d.n_vars, 24)

        # 3. Underconstrained positive-dimensional sparse system fails closed
        x0, x1 = pq.poly_var(0), pq.poly_var(1)
        with self.assertRaises(pq.PositiveDimError):
            pq.flint_solve_system_dm(pq.SparsePolySystem(2, [x0 ** 2 + x1 ** 2 - 25]))

        _verify_steps_freecad(
            [{"name": "owen_24var_truss", "step": str(step_owen), "min_vol": vol_owen * 0.98, "max_vol": vol_owen * 1.02}]
        )


class TestV03DragKktAndValidMap2D(unittest.TestCase):
    def test_slvs2_drag_step_fourbar_trajectory_and_kkt_bracket_step(self) -> None:
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") == "1":
            return
        # 1. Transcendental SLVS2 DOF=1 crank-slider drag_step
        th, xs = pq.dag_var(0), pq.dag_var(1)
        eq_cs = [(xs - 4 * pq.dag_cos(th)) ** 2 + (4 * pq.dag_sin(th)) ** 2 - 100]
        x0 = [0.4, 4 * math.cos(0.4) + math.sqrt(100 - (4 * math.sin(0.4)) ** 2)]
        x1, c1 = pq.drag_step(2, eq_cs, x0, [0.7, x0[1]], weights=[1.0, 0.0])
        self.assertTrue(c1.certified and c1.dof == 1)
        self.assertLess(c1.max_abs_res, 1e-10)

        # Fold singularity fails closed with KrawczykCertError
        x, y = pq.poly_var(0), pq.poly_var(1)
        with self.assertRaises(pq.KrawczykCertError):
            pq.drag_step(2, [x ** 2 + y ** 2], [0.0, 0.0], [0.1, 0.0], strict=True)

        # 2. Algebraic 4-bar 10-frame drag_trajectory certified via live x86-64 SLVS1
        x1v, y1v, x2v, y2v = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2), pq.poly_var(3)
        eqs_fb = [
            x1v ** 2 + y1v ** 2 - 16,
            (x2v - x1v) ** 2 + (y2v - y1v) ** 2 - 64,
            (x2v - 10) ** 2 + y2v ** 2 - 36,
        ]
        pin = pq.drag_solve(
            4, eqs_fb, [2, 3.5, 9.6, 6.0], ineqs=[(y1v, pq.INEQ_GT), (y2v, pq.INEQ_GT)],
            mode="pin", pin_vars=[0], confirm_raw_pos_dim=True,
        )
        self.assertTrue(pin.raw_pos_dim_confirmed and pin.all_rur_certified)
        init_fb = list(pin.primal_approx)
        targets = [
            [4.2 * math.cos(math.radians(60.0 + 4.0 * i)), 4.2 * math.sin(math.radians(60.0 + 4.0 * i)), init_fb[2], init_fb[3]]
            for i in range(10)
        ]
        traj = pq.drag_trajectory(4, eqs_fb, init_fb, targets, weights=[1.0, 1.0, 0.0, 0.0])
        self.assertTrue(traj.all_certified and traj.all_dof_exact and traj.dof == 1)

        # 3. Exact KKT parametric bracket optimization (Q(sqrt(2)), deg 2) + FreeCAD STEP
        xb, rb = pq.poly_var(0), pq.poly_var(1)
        opt = pq.minimize_exact(
            2,
            200 - 2 * xb - rb ** 2,
            ineqs_ge=[6561 - rb ** 4 - 200 * xb, xb - 14, 30 - xb, rb - 2, 8 - rb],
            domain_ineqs=[(xb, pq.INEQ_GT), (rb, pq.INEQ_GT)],
        )
        self.assertTrue(opt.all_rur_certified)
        self.assertAlmostEqual(opt.optimum.obj_approx, 109.39, places=10)
        out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "v03_steps"
        out_dir.mkdir(parents=True, exist_ok=True)
        step_kkt = out_dir / "kkt_opt_bracket_deg2.step"
        with pq.AlgPool() as pool:
            xa, ra = opt.to_alg_scalars(pool)
            plate = pool.make_box3(0, 0, 0, 44, 30, 6)
            boss = pool.make_cyl_z(xa, 15, 9, 4, 14)
            bore = pool.make_cyl_z(xa, 15, ra, -1, 15)
            sol_k = plate.union(boss).cut(bore)
            vol_k = sol_k.stats().exact_vol
            rep_k = sol_k.export_step(step_kkt)
            self.assertTrue(rep_k.ok)
            sol_k.close(); bore.close(); boss.close(); plate.close()

        # 4. Live verified #validMap2D across all 4 2D models
        for m in pq.list_models_2d():
            vm = pq.produce_valid_map_2d(m["id"], run_tamper_tests=True)
            self.assertTrue(vm["x64_cert"]["verified"])
            self.assertTrue(vm["x64_cert"]["tamper_tests"]["all_rejected"])

        _verify_steps_freecad(
            [{"name": "kkt_opt_bracket_deg2", "step": str(step_kkt), "min_vol": vol_k * 0.99, "max_vol": vol_k * 1.01}]
        )


class TestV03Workplane3DAndMultiPartAssembly(unittest.TestCase):
    def test_workplane3d_mates_and_flush_offset0_assembly_freecad(self) -> None:
        # 1. Fail-closed Workplane3D checks
        with self.assertRaises(ValueError):
            pq.Workplane3D((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, -1))  # left-handed
        # 2. Angled 45-deg irrational face attachment in Q(sqrt(2))
        wp_y = pq.Workplane3D((0, 10, 0), (1, 0, 0), (0, 0, 1), (0, -1, 0))
        prism = wp_y.extrude_arc_profile([pq.ProfLoop2D.polygon([(0, 0), (20, 0), (0, 20)])], height=20)
        wp_45 = pq.workplane_on_face(prism, (1, 0, 1))
        self.assertFalse(wp_45.is_rational)
        boss = wp_45.extrude_arc_profile([pq.ProfLoop2D.rounded_rect(10, 10, 2)], height=4)
        comb, cert = pq.boolean_certified(prism, boss, pq.BREP_OP_UNION)
        self.assertTrue(cert.ok and comb.stats().field.degree == 2)
        comb.close(); boss.close(); prism.close()

        # 3. Hybrid Cayley / Quaternion equivalence + 72-deg cyclotomic + 180-deg + underconstrained reject
        wp_t = pq.Workplane3D.from_normal((10, 5, 20), (3, 0, 4))
        wp_l = pq.Workplane3D.xy()
        mates = [
            pq.coaxial_mate(wp_t, wp_l),
            pq.offset_mate(wp_t, wp_l, Fraction(5, 2), anti_aligned=False),
            pq.angle_mate(wp_t, wp_l, angle_deg=0),
        ]
        pq_pose = pq.solve_assembly_mates(mates, param="quaternion")
        pc_pose = pq.solve_assembly_mates(mates, param="cayley")
        self.assertTrue(pq_pose.rur_certified and pc_pose.rur_certified)
        for i in range(3):
            self.assertAlmostEqual(pq_pose.trans_float()[i], pc_pose.trans_float()[i], places=12)
        p180 = pq.solve_assembly_mates(
            [pq.revolute_joint(pq.Workplane3D.xy(), pq.Workplane3D.xy(), angle=180, axial_offset=7)],
            param="quaternion",
        )
        self.assertTrue(p180.rur_certified and p180.so3_certified)
        with self.assertRaises(pq.PositiveDimError):
            pq.solve_assembly_mates([pq.parallel_mate(wp_t, wp_l)], param="quaternion")

        # 4. Flush offset=0 coaxial flange + bearing housing multi-part Assembly (ZERO 4-HE bore merge!)
        flange = pq.extrude_arc_profile(
            [pq.ProfLoop2D.rounded_rect(36, 36, 6), pq.ProfLoop2D.circle(0, 0, 6, is_hole=True)],
            height=8,
        )
        housing_local = pq.extrude_arc_profile(
            [pq.ProfLoop2D.circle(0, 0, 12), pq.ProfLoop2D.circle(0, 0, 6, is_hole=True)],
            height=12,
        )
        wp_top = pq.workplane_on_face(flange, (0, 0, 1))
        ax_f = pq.axis_of_face(flange, {"surf_kind": "CYLINDER", "radius_approx": 6.0, "orient": -1})
        wp_bot = pq.workplane_on_face(housing_local, (0, 0, -1))
        ax_h = pq.axis_of_face(housing_local, {"surf_kind": "CYLINDER", "radius_approx": 6.0, "orient": -1})
        pose_flush = pq.solve_assembly_mates(
            [
                pq.coincident_mate(wp_top, wp_bot, anti_aligned=True),
                pq.coaxial_mate(ax_f, ax_h, aligned=True),
                pq.angle_mate(wp_top, wp_bot, angle_deg=0),
            ],
            param="quaternion",
        )
        out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "v03_steps"
        out_dir.mkdir(parents=True, exist_ok=True)
        step_asm = out_dir / "flush_offset0_assembly.step"
        with pq.Assembly("Flush_Coaxial_Assembly") as asm:
            asm.add_part("flange", flange)
            asm.add_part("housing", housing_local, pose=pose_flush)
            housing_local.close()
            self.assertTrue(asm.verify_all()["all_cert_ok"])
            mesh = asm.to_mesh(segs_per_quad=8)
            self.assertTrue(mesh.watertight_ok and mesh.n_tris > 0)
            vol_asm = asm.total_volume()
            reps = asm.export_step(step_asm)
            self.assertEqual(len(reps), 2)
            self.assertTrue(all(r.ok for r in reps))
            if pq.backend_info()["verified_x64_images"].get("step_verify"):
                v_asm = pq.verify_step_file_x64(step_asm, strict=True)
                self.assertTrue(v_asm.ok and v_asm.step_verified_x64 and v_asm.x64_err_code == 0)
        # P2-5: Assembly clones pose=None parts, so caller-owned `flange` stays alive until caller closes it.
        try:
            self.assertGreater(flange.stats().n_faces, 0)
        finally:
            flange.close()

        _verify_steps_freecad(
            [
                {
                    "name": "flush_offset0_assembly",
                    "step": str(step_asm),
                    "min_vol": vol_asm * 0.99,
                    "max_vol": vol_asm * 1.01,
                    "expected_solids": 2,
                }
            ]
        )


class TestV03ReviewRegressions(unittest.TestCase):
    """Live regression tests covering every P0, P1, and P2 finding from the Phase 4c review."""

    def test_p0_1_dm_elim_linear_zero_and_nonzero_const_no_double_free(self) -> None:
        x, y = pq.poly_var(0), pq.poly_var(1)
        sys_inconsistent = pq.SparsePolySystem(2, [x, pq.poly_const(0), y, pq.poly_const(1)])
        res, _ = pq.flint_solve_system_dm(sys_inconsistent)
        self.assertEqual(len(res.roots), 0)
        # Also test trailing equations after linear elimination detects contradiction
        sys_contra = pq.SparsePolySystem(2, [x - 1, x - 2, y - 3])
        res2, _ = pq.flint_solve_system_dm(sys_contra)
        self.assertEqual(len(res2.roots), 0)

    def test_p0_2_dm_large_exponent_wraparound_fails_closed(self) -> None:
        # Build a SparsePoly directly with huge uint32 exponents (0x80000001 + 0x80000000 wraps mod 2^32)
        import solve_v02 as sv2  # type: ignore[import-not-found]
        bad_p1 = sv2.PolyExpr({((0, 0x80000001), (1, 0x80000000)): Fraction(1), (): Fraction(-1)})
        bad_p2 = pq.poly_var(0) - 1
        with self.assertRaises((RuntimeError, ValueError)):
            pq.flint_solve_system_dm(pq.SparsePolySystem(2, [bad_p1, bad_p2]))
        bad_p65 = sv2.PolyExpr({((0, 65),): Fraction(1), (): Fraction(-1)})
        with self.assertRaises((RuntimeError, ValueError)):
            pq.flint_solve_system_dm(pq.SparsePolySystem(1, [bad_p65]))

    def test_p1_2_slvs2_ineq_ge_no_slack_and_bool_rejected(self) -> None:
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") == "1":
            return
        x = pq.poly_var(0)
        # Violated by -1e-13: MUST fail closed (no -1e-12 float slack!)
        sys_viol = pq.PolySystem(1, [x - 1], [(x - 1 - Fraction(1, 10 ** 13), pq.INEQ_GE)])
        with self.assertRaises(pq.KrawczykCertError):
            pq.the_solve_near(sys_viol, [1.0])

        # Strictly interior INEQ_GE succeeds via live verified x86-64 SLVS2 box guard
        sys_ok = pq.PolySystem(1, [x - 1], [(x, pq.INEQ_GE)])
        rt_ok = pq.the_solve_near(sys_ok, [1.0])
        self.assertTrue(rt_ok.krawczyk_certified)
        self.assertAlmostEqual(rt_ok.values[0], 1.0, places=10)

        # Bool args rejected everywhere on DagSystem and the_solve_near
        dx = pq.dag_var(0)
        for bad_call in (
            lambda: pq.DagSystem(2, [dx - 1], free_idx=[True]),  # type: ignore[list-item]
            lambda: pq.DagSystem(2, [dx - 1], fixed_vals={True: 0.0}),  # type: ignore[dict-item]
            lambda: pq.DagSystem(2, [dx - 1], param_rad={True: 0.0}),  # type: ignore[dict-item]
            lambda: pq.the_solve_near(sys_ok, [True]),  # type: ignore[list-item]
            lambda: pq.the_solve_near(sys_ok, [1.0], box_rad=True),  # type: ignore[arg-type]
            lambda: pq.the_solve_near(sys_ok, [1.0], eps_res=False),  # type: ignore[arg-type]
            lambda: pq.the_solve_near(sys_ok, [1.0], kappa_max=True),  # type: ignore[arg-type]
            lambda: pq.the_solve_near(sys_ok, [1.0], max_iter=True),  # type: ignore[arg-type]
            lambda: pq.the_solve_near(sys_ok, [1.0], max_iter=1001),
        ):
            with self.assertRaises(ValueError):
                bad_call()

    def test_p1_3_alg_exact_repr_truncation_returns_zero(self) -> None:
        import ctypes as _ct
        import profiles_ops as _po  # type: ignore[import-not-found]
        lib = _po._get_v03_lib()
        with pq.AlgPool() as pool:
            s = pool.scalar(Fraction(123456789, 987654321))
            deg = _ct.c_uint32(0)
            is_rat = _ct.c_int32(0)
            mp_b = _ct.create_string_buffer(64)
            lo_b = _ct.create_string_buffer(64)
            hi_b = _ct.create_string_buffer(64)
            tiny = _ct.create_string_buffer(4)
            rc_trunc = lib.pyb_alg_exact_repr(
                pool._require_ptr(), s._handle, _ct.byref(deg), _ct.byref(is_rat),
                mp_b, len(mp_b), lo_b, len(lo_b), hi_b, len(hi_b), tiny, len(tiny),
            )
            self.assertEqual(rc_trunc, 0, "Truncated pyb_alg_exact_repr must fail closed with 0")
            full = _ct.create_string_buffer(128)
            rc_ok = lib.pyb_alg_exact_repr(
                pool._require_ptr(), s._handle, _ct.byref(deg), _ct.byref(is_rat),
                mp_b, len(mp_b), lo_b, len(lo_b), hi_b, len(hi_b), full, len(full),
            )
            self.assertEqual(rc_ok, 1)
            self.assertIn(b"/", full.value)

    def test_p1_4_step_merge_preserves_hash_in_string_literals_and_freecad(self) -> None:
        import workplane_mates as wm  # type: ignore[import-not-found]
        b1 = pq.Solid.make_box(0, 0, 0, 10, 10, 10)
        b2 = pq.Solid.make_box(20, 0, 0, 30, 10, 10)
        out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "v03_steps"
        out_dir.mkdir(parents=True, exist_ok=True)
        step_path = out_dir / "p1_4_hash_label_assembly.step"
        label = "Bolt #999 (Ref #1)"
        try:
            with pq.Assembly("Hash_Label_Asm") as asm:
                asm.add_part(label, b1)
                asm.add_part("Washer #2", b2)
                reps = asm.export_step(step_path)
                self.assertEqual(len(reps), 2)
                self.assertTrue(all(r.ok for r in reps))
        finally:
            b1.close()
            b2.close()
        txt = step_path.read_text(encoding="ascii")
        self.assertIn(f"'{label}'", txt, "STEP string literal with #digits was corrupted during merge!")
        self.assertIn("'Washer #2'", txt)

        # Duplicate / zero entity ID must fail closed
        dup_step = (
            "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n"
            "#1=CARTESIAN_POINT('A #99',(0.,0.,0.));\n"
            "#1=CARTESIAN_POINT('B',(1.,0.,0.));\n"
            "ENDSEC;\nEND-ISO-10303-21;\n"
        ).encode("ascii")
        with self.assertRaises(ValueError):
            wm._merge_ap214_step_parts([("dup", dup_step)], "BadAsm")

        _verify_steps_freecad(
            [{"name": "p1_4_hash_label_assembly", "step": str(step_path), "min_vol": 1990.0, "max_vol": 2010.0, "expected_solids": 2}]
        )

    def test_p2_1_p2_4_p2_5_owen_drag_kkt_and_profile_bounds(self) -> None:
        import drag_kkt as dk  # type: ignore[import-not-found]
        # P2-1: edgeless and collapsed-grounding sketches raise PositiveDimError
        empty_sk = pq.OwenSketch2D(n_vertices=3, edges=(), orientations=(), origin_v=0, xaxis_v=1)
        with self.assertRaises(pq.PositiveDimError):
            pq.solve_owen_2d(empty_sk)
        bad_ground = pq.OwenSketch2D(
            n_vertices=3, edges=((0, 1, Fraction(5)), (0, 2, Fraction(5)), (1, 2, Fraction(5))),
            orientations=(), origin_v=0, xaxis_v=0,
        )
        with self.assertRaises(pq.PositiveDimError):
            pq.solve_owen_2d(bad_ground)
        under_sk = pq.OwenSketch2D(
            n_vertices=3, edges=((0, 2, Fraction(25)), (1, 2, Fraction(25))),
            orientations=(), origin_v=0, xaxis_v=1,
        )
        with self.assertRaises(pq.PositiveDimError):
            pq.solve_owen_2d(under_sk)

        # P2-4: drag_kkt.__all__ exports drag_step & slvs2_certify_dag_frame
        self.assertIn("drag_step", dk.__all__)
        self.assertIn("slvs2_certify_dag_frame", dk.__all__)
        # Tied optima dedup across 2+ distinct symmetric optima (min x^2 on x^2 = 1 -> x = -1, +1)
        xv = pq.poly_var(0)
        opt_sym = pq.minimize_exact(1, xv ** 2, ineqs_ge=[xv + 1, 1 - xv, xv + 1])
        self.assertEqual(len(opt_sym.tied_optima), 1)
        opt_two = pq.maximize_exact(1, xv ** 2, ineqs_ge=[xv + 1, 1 - xv, xv + 1, 1 - xv])
        self.assertEqual(len(opt_two.tied_optima), 2)

        # P2-5: non-bool uint32 checks on profiles_ops
        box = pq.Solid.make_box(0, 0, 0, 2, 2, 2)
        try:
            with self.assertRaises(ValueError):
                pq.linear_array(box, True, (5, 0, 0))  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                pq.polar_array(box, False)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                pq.revolve([pq.ProfLoop2D.polygon([(10, 0), (14, 0), (14, 4), (10, 4)])], cayley_quads=True)  # type: ignore[arg-type]
        finally:
            box.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
