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
"""Dedicated Strict Verified-Only (`-DBREP_STRICT_VERIFIED_ONLY`) test suite for `pybrep_query`.

Verifies:
  1. `libpybrep_strict.so` builds cleanly against the 28 verified x86-64 objects (`libvbrep_full.a`)
     and passes `nm`/ELF audit (`0` unverified `^brep_`, `0` `^c11_`, `0` OCCT, `335` verified syms).
  2. `BREP_STRICT_VERIFIED_ONLY=1` routes all supported operations exclusively through
     `libpybrep_strict.so` (never loading `libpybrep_bridge_*.so` / `brep_exact_core.c`) and fails
     closed with `StrictUnsupportedError` on unverified/freeform operations.
  3. All 28 verified x86-64 families (incl. Extension 1 `shoff`/`hxs`, Extension 2 `ext2`, and
     Extension 3 `vkst`) execute live on silicon (`> 0` calls in every family).
  4. AP214 & AP242 STEP exports pass `StepVerify --strict` AND FreeCAD 1.1.3 strict
     (`BRepCheck=OK + BOPCheck=OK` + exact volume) under BOTH `LC_ALL=C` and `LC_ALL=de_DE.utf8`.
"""

from __future__ import annotations

import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PYTHON_DIR = Path(__file__).resolve().parent
BREP_DIR = PYTHON_DIR.parent.parent
VERIFY_FREECAD_STRICT = BREP_DIR / "test" / "verify_minkowski_freecad.py"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"

import _build  # noqa: E402
import _strict_backend as sb  # noqa: E402
import pybrep_query as pq  # noqa: E402
import slvs2_solve  # noqa: E402


def _find_freecadcmd() -> str | None:
    cand = os.environ.get("FREECADCMD", "").strip()
    if cand and os.path.isfile(cand):
        return cand
    found = shutil.which("freecadcmd")
    if found:
        return found
    if os.path.isfile("/usr/bin/freecadcmd"):
        return "/usr/bin/freecadcmd"
    return None


def _run_freecad_strict(manifest_path: Path) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.pop("LD_PRELOAD", None)
    env.pop("ASAN_OPTIONS", None)
    env.pop("UBSAN_OPTIONS", None)
    return subprocess.run(
        [sys.executable, "-B", str(VERIFY_FREECAD_STRICT), str(manifest_path)],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


class TestStrictVerifiedPyBrep(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"
        cls.so_path = _build.ensure_strict_bridge_library()

    def test_01_binary_audit_and_backend_info(self) -> None:
        audit = _build.audit_strict_library(self.so_path, require_slvs2=True)
        self.assertTrue(audit["ok"])
        self.assertEqual(audit["occt_libs"], 0)
        self.assertEqual(audit["unverified_brep_syms"], 0)
        self.assertEqual(audit["missing_families"], [])
        self.assertGreaterEqual(audit["verified_brep_syms"], 329)
        self.assertEqual(audit["verified_slvs2_syms"], 6)
        self.assertGreaterEqual(audit["verified_total_syms"], 335)

        info = pq.backend_info()
        self.assertTrue(info["strict_verified_only"])
        self.assertFalse(info["brep_core"])
        self.assertEqual(info["unverified_brep_syms"], 0)
        self.assertEqual(info["occt_libs"], 0)
        self.assertIsNone(pq._LIB, "Legacy libpybrep_bridge.so must never load in strict mode")

    def test_02_fail_closed_on_freeform_and_legacy_ops(self) -> None:
        with self.assertRaises(pq.StrictUnsupportedError):
            pq.reject_freeform("nurbs_loft")
        with self.assertRaises(pq.StrictUnsupportedError):
            pq.reject_freeform("bspline_pipe")
        with self.assertRaises(pq.StrictUnsupportedError):
            pq.flint_buchberger_elim(2, [[(1, (1, 0))]])
        with self.assertRaises(pq.StrictUnsupportedError):
            pq.solve_2d([pq.line_eq(1, 0, -1), pq.line_eq(0, 1, -2)])
        with self.assertRaises(pq.StrictUnsupportedError):
            pq.Solid.make_cone(0, 0, 0, 5, 3, 1)
        self.assertIsNone(pq._LIB)

    def test_03_all_18_verified_families_live(self) -> None:
        pq.reset_verified_x64_stats()

        # 1-7. ProfileProd + Dcel2D + VKernelPoly + XformProd + MinkowskiProd + Bsp3D + PolyBoolTotal
        box_a = pq.Workplane("XY").box(10, 10, 10, centered=False).val()
        box_b = pq.Solid.make_box(5, 5, 0, 15, 15, 10)
        u_sol = box_a.union(box_b)
        i_sol = box_a.intersect(box_b)
        d_sol = box_a.cut(box_b)
        self.assertAlmostEqual(u_sol.stats().exact_vol, 1750.0, places=5)
        self.assertAlmostEqual(i_sol.stats().exact_vol, 250.0, places=5)
        self.assertAlmostEqual(d_sol.stats().exact_vol, 750.0, places=5)
        self.assertTrue(u_sol.contains_point(2, 2, 5))
        self.assertFalse(d_sol.contains_point(7, 7, 5))
        self.assertTrue(u_sol.check_watertight())

        # Multi-hole extruded polygon
        holed = pq.Solid.make_extruded_holed_poly(
            [
                ([(0, 0), (10, 0), (10, 10), (0, 10)], False),
                ([(3, 3), (3, 7), (7, 7), (7, 3)], True),
            ],
            0,
            10,
        )
        self.assertAlmostEqual(holed.stats().exact_vol, 840.0, places=5)
        self.assertTrue(holed.contains_point(1, 1, 5))
        self.assertFalse(holed.contains_point(5, 5, 5))

        # Exact transforms: translate, Cayley Z-rotation (3-4-5), mirror (det=-1), linear array
        tr = box_a.translate((3, 4, 5))
        self.assertAlmostEqual(tr.stats().exact_vol, 1000.0, places=5)
        rot = box_a.rotate_z_cayley(1, 2, 0, 0, 0)
        self.assertAlmostEqual(rot.stats().exact_vol, 1000.0, places=5)
        mir = box_a.mirror_plane(1, -1, 0, 0)
        self.assertAlmostEqual(mir.stats().exact_vol, 1000.0, places=5)
        arr = box_a.linear_array(15, 0, 0, 3)
        self.assertEqual(arr.stats().n_sheets, 3)
        self.assertAlmostEqual(arr.stats().exact_vol, 3000.0, places=5)

        # Minkowski chamfer & erosion
        cham = pq.Solid.make_chamfered_box(0, 0, 0, 20, 20, 20, 3)
        self.assertAlmostEqual(cham.stats().exact_vol, 7676.0, places=5)
        erod = pq.Solid.make_eroded_box(0, 0, 0, 20, 20, 20, 2)
        self.assertAlmostEqual(erod.stats().exact_vol, 4096.0, places=5)

        # 8. VKernelAlg: cyclotomic Q(cos 2pi/n) polar frames & Sturm root isolation
        for n_fold in (3, 5, 7, 8, 12):
            fr = pq.cyclotomic_frame(n_fold)
            self.assertAlmostEqual(fr["cos_val"], math.cos(2.0 * math.pi / n_fold), places=6)
            self.assertAlmostEqual(fr["sin_val"], math.sin(2.0 * math.pi / n_fold), places=6)
        self.assertEqual(pq.sturm_count_i64([-2, 0, 1], (1, 1), (2, 1)), 1)

        # 9-13. VKernelCurvedSsi + QuadricCsgProd + AnalyticTotal + VKernelAnalyticBool + VKernelCad3D
        ssi = pq.vkssi_project_cyl_pair(16, 16)
        self.assertGreater(ssi["deg_u"] + ssi["deg_v"], 0)
        pinch = pq.vkab_check_pinch_and_escalation(2)
        self.assertGreater(pinch["escalation_mask"], 0)
        self.assertEqual(pinch["n_twins"], 4)

        # Live VKernelCad3D host-glue & constructive 3D Collins CAD checks
        self.assertTrue(pq.vkcad3d_check_convex_containment(0, (-20, -20, -20, 20, 20, 20), 3, (0, 0, 0, 10, 0, 0), 1))
        self.assertFalse(pq.vkcad3d_check_convex_containment(0, (-20, -20, -20, 20, 20, 20), 3, (10, 0, 0, 10, 0, 0), 0))
        self.assertFalse(pq.vkcad3d_check_convex_containment(4, (0, 0, 0, 20, 5, 0), 3, (0, 0, 0, 2, 0, 0), 0))
        self.assertTrue(
            pq.vkcad3d_check_2d_loop_simple(
                [(0, 1, 0), (1, 1, 1)],
                [(2, 0, 20, 0, 20, 0, 0, 0, 20, 1), (2, 1, 5, 0, 5, 0, 0, 0, 5, 0)],
                require_pos_area=True,
            )
        )
        self.assertFalse(
            pq.vkcad3d_check_2d_loop_simple(
                [(0, 4, 0)],
                [
                    (0, 0, 0, 0, 10, 10, 0, 0, 0, 1),
                    (0, 0, 10, 10, 10, 0, 0, 0, 0, 1),
                    (0, 0, 10, 0, 0, 10, 0, 0, 0, 1),
                    (0, 0, 0, 10, 0, 0, 0, 0, 0, 1),
                ],
                require_pos_area=False,
            )
        )
        # Self-intersecting bowtie extruded holed poly must fail closed via live vkcad3d_check_2d_loop_simple
        with self.assertRaises(ValueError):
            pq.Solid.make_extruded_holed_poly([([(0, 0), (10, 10), (10, 0), (0, 10)], False)], 0, 10)
        # Constructive 3D Collins CAD pipeline kills 0D tangent artifact on INTER
        cad_res = pq.vkcad3d_run_tangent_cad_demo(1)
        self.assertEqual(cad_res["n_base"], 13)
        self.assertEqual(cad_res["n_cells"], 23)
        self.assertEqual(cad_res["n_bnd"], 0)
        self.assertGreater(cad_res["n_killed_low"], 0)
        # Multi-loop holed poly Boolean exercises live vkcad3d_promote_poly_to_pbt
        h_cut = holed.cut(pq.Solid.make_box(0, 0, 0, 5, 10, 10))
        self.assertAlmostEqual(h_cut.stats().exact_vol, 420.0, places=5)
        h_cut.close()

        sph = pq.Solid.make_sphere(0, 0, 0, 8)
        self.assertAlmostEqual(sph.stats().exact_vol, (4.0 / 3.0) * math.pi * 512.0, places=3)
        self.assertTrue(sph.contains_point(0, 0, 0))
        self.assertFalse(sph.contains_point(10, 0, 0))

        cyl = pq.Solid.make_cylinder(0, 0, 0, 10, 5)
        self.assertAlmostEqual(cyl.stats().exact_vol, math.pi * 25.0 * 10.0, places=3)

        stein = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_STEINMETZ, 16)
        self.assertAlmostEqual(stein.stats().exact_vol, (16.0 / 3.0) * 4096.0, places=3)
        void_box = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_SPHERE_IN_BOX_VOID, 10, 5)
        self.assertEqual(void_box.stats().n_sheets, 2)
        self.assertFalse(void_box.contains_point(0, 0, 0))
        self.assertTrue(void_box.contains_point(8, 0, 0))

        # 13. VKernelFillet (all 3 modes)
        f_rnd = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_ROUNDED)
        self.assertEqual(f_rnd.stats().n_faces, 26)
        self.assertTrue(f_rnd.contains_point(5, 6, 7))
        f_1 = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_1EDGE)
        self.assertEqual(f_1.stats().n_faces, 7)
        f_4 = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_4TOP)
        self.assertEqual(f_4.stats().n_faces, 18)

        # 14. VKernelHlr (exact 2D analytical HLR — right-handed isometric s=3 camera + left-handed reject)
        hlr = u_sol.run_hlr((0, 0, 0, -2, 1, 2, 1, -2, 2, 2, 2, 1, 3))
        self.assertGreater(hlr["n_segs"], 0)
        self.assertGreater(hlr["n_visible"], 0)
        with self.assertRaises(RuntimeError):
            u_sol.run_hlr((0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 1))

        # 15-17. StepExport + StepExportV3 + StepVerify --strict
        b_poly, rep_poly = u_sol.export_step_bytes(schema="ap214")
        self.assertTrue(rep_poly.ok and rep_poly.step_verified_x64 and rep_poly.x64_err_code == 0)
        self.assertIn(b"AUTOMOTIVE_DESIGN", b_poly)
        b_v3, rep_v3 = void_box.export_step_bytes(schema="ap242")
        self.assertTrue(rep_v3.ok and rep_v3.step_verified_x64 and rep_v3.x64_err_code == 0)
        self.assertIn(b"BREP_WITH_VOIDS", b_v3)
        self.assertIn(b"AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF", b_v3)

        # 18. Slvs2Krawczyk live certification + ball trig
        eb = slvs2_solve.slvs2_expected_bytes(0, 2, 2, 8, 2, 0)
        sb_bytes = slvs2_solve.slvs2_scratch_bytes(0, 2, 2, 8)
        self.assertGreater(eb, 0)
        self.assertGreater(sb_bytes, 0)
        s_ball, c_ball = slvs2_solve.slvs2_ball_sin_cos(0.5)
        self.assertAlmostEqual(s_ball[3], math.sin(0.5), places=12)
        self.assertAlmostEqual(c_ball[3], math.cos(0.5), places=12)
        self.assertAlmostEqual(slvs2_solve.slvs2_ball_asin(0.5)[3], math.asin(0.5), places=12)
        self.assertAlmostEqual(slvs2_solve.slvs2_ball_acos(0.5)[3], math.acos(0.5), places=12)
        # Live Krawczyk solve_near through libpybrep_strict.so!
        x_v = slvs2_solve.dag_var(0)
        y_v = slvs2_solve.dag_var(1)
        dag = slvs2_solve.DagSystem(
            nvars=2,
            eqs=[
                slvs2_solve.dag_sq(x_v) + slvs2_solve.dag_sq(y_v) - slvs2_solve.dag_const(25),
                x_v - slvs2_solve.dag_const(3),
            ],
        )
        near = slvs2_solve.the_solve_near(dag, [3.05, 3.95])
        self.assertTrue(near.krawczyk_certified)
        self.assertAlmostEqual(near.values[0], 3.0, places=9)
        self.assertAlmostEqual(near.values[1], 4.0, places=9)

        # 19-25. Track E / Stage P2-P5 & Tracks A-D live verified families!
        import ctypes
        import _strict_backend as sb_mod
        slib = sb_mod.get_strict_lib()

        # 19. VKernelAnalyticXform (vkax): translate analytic cylinder + verify bbox & watertight
        mat_id = (ctypes.c_int64 * 9)(1, 0, 0, 0, 1, 0, 0, 0, 1)
        ebuf = ctypes.create_string_buffer(256)
        cyl_tr_ptr = slib.pybs_vkax_transform_analytic(cyl._ptr, mat_id, 1, 10, 0, 0, 1, ebuf, 256)
        self.assertTrue(cyl_tr_ptr, f"vkax_transform_analytic failed: {ebuf.value.decode()}")
        slib.pybs_shell_free(cyl_tr_ptr)

        # 20. VKernelFillet v2: countersink + toroidal blend certifiers
        r_pc = (ctypes.c_int64 * 2)()
        apex = (ctypes.c_int64 * 4)()
        self.assertEqual(slib.pybs_vkfillet_v2_countersink(5, -1, 10, 1, 2, 2, r_pc, apex), 1)
        self.assertEqual((r_pc[0], r_pc[1]), (7, 5))
        rmm = (ctypes.c_int64 * 2)()
        self.assertEqual(slib.pybs_vkfillet_v2_torus_blend(10, 1, 20, 1, 2, 1, rmm), 1)
        self.assertEqual((rmm[0], rmm[1]), (8, 2))

        # 21-22. VKernelCurvedEval (vkce) + VKernelCurvedBool (vkcb): 128-bit winding & face selection
        ring_uv = (ctypes.c_int64 * 8)(0, 0, 100, 0, 100, 100, 0, 100)
        wcls = ctypes.c_uint64(0)
        wval = ctypes.c_int64(0)
        self.assertEqual(slib.pybs_vkce_certify_ring_and_select(ring_uv, 4, 50, 50, 0, ctypes.byref(wcls), ctypes.byref(wval)), 1)
        self.assertEqual(wcls.value, 1)  # INSIDE

        # 23. VKernelHlr v2: curved analytic cylinder silhouette + ray-quadric occlusion
        skind = ctypes.c_uint64(0)
        occ = ctypes.c_uint64(0)
        self.assertEqual(slib.pybs_vkhlr_v2_curved_check(1, 10, 0, 1, 0, 0, ctypes.byref(skind), ctypes.byref(occ)), 1)
        self.assertEqual(skind.value, 1)  # SILH_CYL_LINES
        self.assertEqual(occ.value, 1)

        # 24. NativeBRepStepImport: import our freshly verified STEP bytes live!
        with tempfile.TemporaryDirectory(prefix="pybrep_stepimp_") as td:
            sp_tmp = Path(td) / "u_sol.step"
            sp_tmp.write_bytes(b_poly)
            cnts = (ctypes.c_uint64 * 7)()
            self.assertEqual(slib.pybs_stepimp_import_summary(str(sp_tmp).encode(), cnts, ebuf, 256), 1)
            self.assertGreater(cnts[0], 10)  # entities
            self.assertGreater(cnts[3], 5)   # faces
            self.assertEqual(cnts[5], 1)     # 1 solid

        # 25. NativeBRepNurbsSsi + NativeBRepFreeformProd live verification
        npatch = ctypes.c_uint64(0)
        self.assertEqual(slib.pybs_freeform_and_nurbs_check(10, 20, ctypes.byref(npatch)), 1)
        self.assertEqual(npatch.value, 4)

        # 26. Extension 3 NativeBRepVKernelSsiTrace live verification (all 6 exports!)
        vkst_npts = ctypes.c_uint64(0)
        vkst_stop = ctypes.c_uint64(0)
        vkst_nspl = ctypes.c_uint64(0)
        vkst_wden = ctypes.c_uint64(0)
        self.assertEqual(
            slib.pybs_vkst_ssi_check(
                5,
                ctypes.byref(vkst_npts),
                ctypes.byref(vkst_stop),
                ctypes.byref(vkst_nspl),
                ctypes.byref(vkst_wden),
            ),
            1,
        )
        self.assertGreaterEqual(vkst_npts.value, 4)
        self.assertEqual(vkst_stop.value, 1)  # BREP_VKST_STOP_CLOSED_LOOP
        self.assertGreaterEqual(vkst_nspl.value, 4)
        self.assertGreater(vkst_wden.value, 0)

        # 27-28. Extension 1 (`pybs_shoff_*`, `pybs_hxs_*`) & Extension 2 (`pybs_ext2_*`) live verification!
        cav6 = (ctypes.c_int64 * 6)()
        lip6 = (ctypes.c_int64 * 6)()
        vols4 = (ctypes.c_uint64 * 4)()
        self.assertEqual(
            slib.pybs_shoff_shell_box(0, 40, 0, 30, 0, 20, 2, 1 << 5, 3, 1, cav6, lip6, vols4, ebuf, 256),
            1,
            f"pybs_shoff_shell_box failed: {ebuf.value.decode()}",
        )
        self.assertGreater(vols4[2], 0)
        self.assertEqual(vols4[3], 1)  # wall_t=2 minus stepped lip_w=1 => exact min_wall_clr=1

        # 2D CCW square miter offset via pybs_shoff_offset_wire
        w_segs = (ctypes.c_int64 * 24)(
            0, 0, 0, -1, 1, 0,
            10, 0, 1, 0, 1, 0,
            10, 10, 0, 1, 1, 0,
            0, 10, -1, 0, 1, 0,
        )
        w_out = (ctypes.c_int64 * 16)()
        w_npts = ctypes.c_uint64(0)
        w_den = ctypes.c_uint64(0)
        w_area2 = (ctypes.c_uint64 * 2)()
        self.assertEqual(
            slib.pybs_shoff_offset_wire(
                w_segs, 4, 2, 1, w_out, 4, ctypes.byref(w_npts), ctypes.byref(w_den), w_area2, ebuf, 256
            ),
            1,
            f"pybs_shoff_offset_wire failed: {ebuf.value.decode()}",
        )
        self.assertEqual(w_npts.value, 4)

        # Helical coil compression spring via pybs_hxs_coil_spring (4 ribbons * 4 quarters = 16 patches)
        hxs_patches_buf = ctypes.create_string_buffer(16 * 512)
        hxs_acert_buf = ctypes.create_string_buffer(256)
        hxs_np = ctypes.c_uint64(0)
        self.assertEqual(
            slib.pybs_hxs_coil_spring(
                20, 3, 12, 4, 1, hxs_patches_buf, 16, ctypes.byref(hxs_np), hxs_acert_buf, ebuf, 256
            ),
            1,
            f"pybs_hxs_coil_spring failed: {ebuf.value.decode()}",
        )
        self.assertEqual(hxs_np.value, 16)
        ext1_cnts = (ctypes.c_uint64 * 2)()
        slib.pybs_ext1_stats(ext1_cnts)
        self.assertGreater(ext1_cnts[0], 0)
        self.assertGreater(ext1_cnts[1], 0)

        # Extension 2: revolved NURBS patch + mixed Boolean cell selector + StepVerify-gated STEP export!
        # BrepVkabSurf (128 B): id=0, kind=CYLINDER(1), frame_scale=1, orig=(0,0,0), u=(1,0,0), v=(0,1,0), w=(0,0,1), r1=10, r2=0
        ax_surf = (ctypes.c_int64 * 16)(
            (1 << 32), 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 10, 0
        )
        # 3 BrepNurbsCtrlPt (32 B each): {wx, wy, wz, w} for deg_v=2 profile
        prof_pts = (ctypes.c_int64 * 12)(8, 0, 0, 1, 12, 10, 0, 1, 6, 20, 0, 1)
        out_quads = ctypes.create_string_buffer(4 * 576)
        out_aabbs = ctypes.create_string_buffer(4 * 64)
        self.assertEqual(slib.pybs_ext2_nurbs_revolve_patch(ax_surf, prof_pts, 2, out_quads, out_aabbs), 1)
        # Mixed Boolean cell selection: UNION of cell_a=OUTSIDE(1) and cell_b=OUTSIDE(1) -> both kept!
        ca_buf = (ctypes.c_uint64 * 2)(0, 1)
        cb_buf = (ctypes.c_uint64 * 2)(0, 1)
        fa_out = (ctypes.c_uint64 * 1)(0)
        fb_out = (ctypes.c_uint64 * 1)(0)
        self.assertEqual(slib.pybs_ext2_mixed_nurbs_bool_select(0, ca_buf, 1, cb_buf, 1, fa_out, fb_out), 1)
        self.assertEqual((fa_out[0], fb_out[0]), (1, 1))
        # Watertight revolved NURBS STEP export gated live by StepVerify --strict!
        nurbs_step_buf = (ctypes.c_uint8 * 65536)()
        nurbs_step_len = ctypes.c_size_t(0)
        nurbs_step_rep = sb_mod._PybsStepOut()
        self.assertEqual(
            slib.pybs_ext2_export_revolved_nurbs_step(
                ax_surf,
                prof_pts,
                2,
                1.0,
                1,
                nurbs_step_buf,
                65536,
                ctypes.byref(nurbs_step_len),
                ctypes.byref(nurbs_step_rep),
            ),
            1,
            f"pybs_ext2_export_revolved_nurbs_step failed: {nurbs_step_rep.fail_reason.decode()}",
        )
        self.assertTrue(nurbs_step_rep.ok and nurbs_step_rep.x64_verified and nurbs_step_rep.x64_err_code == 0)
        self.assertGreater(nurbs_step_len.value, 500)

        # Also verify multi-shell point classification works cleanly!
        arr2 = pq.Solid.make_box(0, 0, 0, 5, 5, 5).linear_array(10, 0, 0, 2)
        self.assertEqual(arr2.stats().n_sheets, 2)
        self.assertTrue(arr2.contains_point(2, 2, 2))
        self.assertTrue(arr2.contains_point(12, 2, 2))
        self.assertFalse(arr2.contains_point(7, 2, 2))
        arr2.close()

        # Confirm EVERY SINGLE ONE of the 28 verified x86-64 families executed live!
        stats = pq.verified_x64_stats()
        self.assertTrue(stats["strict_verified_only"])
        self.assertEqual(len(stats["per_family"]), 28)
        self.assertGreater(stats["total_calls"], 0)
        for fam, cnt in stats["per_family"].items():
            self.assertGreater(cnt, 0, f"Verified family '{fam}' had 0 live calls!")
        self.assertIsNone(pq._LIB)

    def test_04_locale_c_and_de_de_freecad_strict_step(self) -> None:
        fc = _find_freecadcmd()
        if fc is None or not VERIFY_FREECAD_STRICT.is_file():
            self.skipTest("freecadcmd or verify_minkowski_freecad.py unavailable")

        with tempfile.TemporaryDirectory(prefix="pybrep_strict_locale_") as td:
            td_p = Path(td)
            cases: list[dict[str, object]] = []
            for loc_tag, lc_val in (("c", "C"), ("de", "de_DE.utf8")):
                sub_dir = td_p / loc_tag
                sub_dir.mkdir(parents=True, exist_ok=True)
                script = (
                    "import json, math, os, sys\n"
                    f"sys.path.insert(0, {str(PYTHON_DIR)!r})\n"
                    "import pybrep_query as pq\n"
                    "out_dir = sys.argv[1]\n"
                    "tag = sys.argv[2]\n"
                    "solids = [\n"
                    "  ('poly_union_ap214', pq.Solid.make_box(0,0,0,10,10,10).union(pq.Solid.make_box(5,5,0,15,15,10)), 'ap214', 1750.0, 1, 1),\n"
                    "  ('poly_holed_ap242', pq.Solid.make_extruded_holed_poly([([(0,0),(10,0),(10,10),(0,10)],False),([(3,3),(3,7),(7,7),(7,3)],True)],0,10), 'ap242', 840.0, 1, 1),\n"
                    "  ('chamfer4_ap214', pq.Solid.make_chamfered_box(0,0,0,20,20,20,3), 'ap214', 7676.0, 1, 1),\n"
                    "  ('fillet_rounded_ap214', pq.Solid.make_filleted_box(0,0,0,10,12,14,2,mode=pq.PYBS_FILLET_ROUNDED), 'ap214', 10*12*14+4*(120+168+140)+4*math.pi*36+(32/3)*math.pi, 1, 1),\n"
                    "  ('fillet_4top_ap242', pq.Solid.make_filleted_box(0,0,0,12,14,10,2,mode=pq.PYBS_FILLET_4TOP), 'ap242', (10-2)*(12*14-(4-math.pi)*4)+2*(12-4)*(14-4)+(math.pi/2)*4*(12+14-8)+(2/3)*math.pi*8, 1, 1),\n"
                    "  ('steinmetz_ap242', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_STEINMETZ, 16), 'ap242', (16.0/3.0)*4096.0, 1, 1),\n"
                    "  ('void_box_ap214', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_SPHERE_IN_BOX_VOID, 10, 5), 'ap214', 8000.0-(4.0/3.0)*math.pi*125.0, 1, 2),\n"
                    "  ('hollow_sph_ap242', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_HOLLOW_SPHERE_VOID, 10, 5), 'ap242', (4.0/3.0)*math.pi*(1000.0-125.0), 1, 2),\n"
                    "  ('torus_sph_ap214', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_TORUS_SPHERE_DIFF), 'ap214', (4.0/3.0)*math.pi*8000.0-2.0*math.pi*(3549.0*math.asin(12.0/13.0)-1260.0), 1, 1),\n"
                    "  ('cone_cyl_ap214', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_CONE_CYL_INTER, 6, 4, 9), 'ap214', math.pi*36.0*4.0+(math.pi*5.0/3.0)*(36.0+6.0+1.0), 1, 1),\n"
                    "  ('oblique_ell_ap242', pq.Solid.make_analytic_preset(pq.PYBS_PRESET_OBLIQUE_ELLIPSE), 'ap242', math.pi*4.8*4.8*10.0, 1, 1),\n"
                    "]\n"
                    "rows = []\n"
                    "for nm, sol, sch, ev, es, esh in solids:\n"
                    "  fp = os.path.join(out_dir, f'{tag}_{nm}.step')\n"
                    "  rep = sol.export_step(fp, schema=sch)\n"
                    "  assert rep.ok and rep.step_verified_x64 and rep.x64_err_code == 0, (nm, rep)\n"
                    "  ver = pq.verify_step_file_x64(fp, strict=True)\n"
                    "  assert ver.ok and ver.x64_err_code == 0, (nm, ver)\n"
                    "  raw = open(fp, 'rb').read()\n"
                    "  import re\n"
                    "  assert b'1,E' not in raw and not re.search(rb'\\(\\s*-?\\d+,\\d+\\s*,', raw), f'Locale comma leak in {fp}'\n"
                    "  sol.close()\n"
                    "  rows.append({'name': f'{tag}_{nm}', 'path': fp, 'expected_volume': ev, 'rel_tol': 1e-4, 'expected_solids': es, 'expected_shells': esh})\n"
                    "print(json.dumps(rows))\n"
                )
                env = dict(os.environ)
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                env["BREP_STRICT_VERIFIED_ONLY"] = "1"
                env["LC_ALL"] = lc_val
                proc = subprocess.run(
                    [sys.executable, "-B", "-c", script, str(sub_dir), loc_tag],
                    capture_output=True,
                    text=True,
                    check=False,
                    env=env,
                )
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"Strict STEP export failed under LC_ALL={lc_val}:\n{proc.stdout}\n{proc.stderr}",
                )
                cases.extend(json.loads(proc.stdout.strip().splitlines()[-1]))

            manifest = td_p / "manifest.json"
            manifest.write_text(json.dumps({"cases": cases}, indent=2), encoding="utf-8")
            fc_proc = _run_freecad_strict(manifest)
            self.assertEqual(
                fc_proc.returncode,
                0,
                f"FreeCAD 1.1.3 strict BRepCheck+BOPCheck failed:\n{fc_proc.stdout}\n{fc_proc.stderr}",
            )
            self.assertIn(f"{len(cases)}/{len(cases)} STEP models passed", fc_proc.stdout)

    def test_05_r2_adversarial_regressions_point_mesh_hlr_bounds(self) -> None:
        import ctypes

        def _mesh_signed_vol(mesh: pq.MeshData) -> float:
            pos = mesh.positions
            v6 = 0.0
            for t in range(mesh.n_tris):
                o = 9 * t
                ax, ay, az = pos[o], pos[o + 1], pos[o + 2]
                bx, by, bz = pos[o + 3], pos[o + 4], pos[o + 5]
                cx, cy, cz = pos[o + 6], pos[o + 7], pos[o + 8]
                v6 += ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx)
            return v6 / 6.0

        # [P0-2 + P1-3] Exact inward & rational point classification across all 3 fillet modes + sphere
        f_rnd = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_ROUNDED)
        self.assertEqual(f_rnd.classify_point(-1, 6, 7), 1)   # inside Box (+) B_2
        self.assertEqual(f_rnd.classify_point(-2, 6, 7), 2)   # on -X boundary
        self.assertEqual(f_rnd.classify_point(-3, 6, 7), 0)   # outside
        self.assertEqual(f_rnd.classify_point("1/2", 6, 7), 1)
        f_rnd.close()

        f1 = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_1EDGE)
        self.assertEqual(f1.classify_point(-1, 6, 7), 0)      # outside -X
        self.assertEqual(f1.classify_point(10, 6, 14), 0)     # cut-off +X/+Z corner is OUTSIDE!
        self.assertEqual(f1.classify_point(0, 0, 0), 2)       # box corner is ON boundary
        self.assertEqual(f1.classify_point("1/2", 6, 7), 1)   # rational interior point
        self.assertEqual(f1.classify_point(8, 6, 14), 2)      # top tangency line ON boundary
        f1.close()

        f8 = pq.Solid.make_filleted_box(0, 0, 0, 12, 14, 10, 2, mode=pq.PYBS_FILLET_4TOP)
        self.assertEqual(f8.classify_point(-1, 6, 5), 0)      # outside -X
        self.assertEqual(f8.classify_point(12, 14, 10), 0)    # cut-off top corner OUTSIDE!
        self.assertEqual(f8.classify_point(0, 0, 0), 0)       # cut-off vertical bottom corner OUTSIDE!
        self.assertEqual(f8.classify_point(6, 7, 0), 2)       # flat bottom interior ON boundary
        self.assertEqual(f8.classify_point("1/2", 7, 5), 1)   # rational interior point
        f8.close()

        sph = pq.Solid.make_sphere(0, 0, 0, 8)
        self.assertTrue(sph.contains_point("1/2", 0, 0))
        self.assertFalse(sph.contains_point("17/2", 0, 0))
        self.assertEqual(sph.classify_point("8", 0, 0), 2)
        sph.close()

        # [R3 P1-2] Exact integer & rational CSG point classification on CONE_CYL_INTER & OBLIQUE_ELLIPSE
        cc = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_CONE_CYL_INTER, 6, 4, 9)
        try:
            self.assertEqual(cc.classify_point(0, 0, 2), 1)       # cylinder interior
            self.assertEqual(cc.classify_point(5, 0, 2), 1)       # cylinder interior near wall
            self.assertEqual(cc.classify_point(6, 0, 2), 2)       # cylinder wall ON boundary
            self.assertEqual(cc.classify_point(6, 0, 5), 0)       # outside tapered cone region (r(5)=5)
            self.assertEqual(cc.classify_point("1/2", 0, 8), 1)   # rational interior inside cone (r(8)=2)
            self.assertEqual(cc.classify_point(2, 0, 8), 2)       # cone frustum wall ON boundary
            self.assertEqual(cc.classify_point("5/2", 0, 8), 0)   # rational outside cone frustum
            self.assertEqual(cc.classify_point(0, 0, 9), 2)       # top disk ON boundary
            self.assertEqual(cc.classify_point(0, 0, 0), 2)       # bottom disk ON boundary
            self.assertEqual(cc.classify_point(0, 0, 11), 0)      # above cone apex (excludes upper nappe)
        finally:
            cc.close()

        oe = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_OBLIQUE_ELLIPSE)
        try:
            self.assertEqual(oe.classify_point(0, 0, 5), 1)       # interior
            self.assertEqual(oe.classify_point(0, 0, 10), 2)      # oblique plane center ON boundary
            self.assertEqual(oe.classify_point(4, 0, 11), 1)      # below oblique plane (Z(4)=11.167)
            self.assertEqual(oe.classify_point(-4, 0, 9), 0)      # above oblique plane (Z(-4)=8.833)
            self.assertEqual(oe.classify_point("1/2", 0, 10), 1)  # rational interior (Z(0.5)=10+7/48)
            self.assertEqual(oe.classify_point("-1/2", 0, 10), 0) # rational outside (Z(-0.5)=10-7/48)
            self.assertEqual(oe.classify_point("24/5", 0, "57/5"), 2)  # exact point on top ellipse (4.8,0,11.4)
            self.assertEqual(oe.classify_point(5, 0, 5), 0)       # outside cylinder R=4.8
            self.assertEqual(oe.classify_point(0, 0, 0), 2)       # bottom disk ON boundary
            self.assertEqual(oe.classify_point(0, 0, "-1/2"), 0)  # below bottom disk
        finally:
            oe.close()

        # [R3 P2-3] Upfront magnitude guard rejects extreme rational coords fail-closed without overflow
        f_grd = pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_1EDGE)
        try:
            with self.assertRaises(RuntimeError):
                f_grd.classify_point(10**12, 0, 0)
        finally:
            f_grd.close()

        # [P0-3] Mixed-w polyhedron mesh matches exact_vol to < 1e-6 & transforms compose cleanly!
        rot_box = pq.Solid.make_box(0, 0, 0, 7, 7, 7).rotate_z_cayley(1, 2, 0, 0, 0)
        b2 = pq.Solid.make_box(2, 2, 0, 9, 9, 7)
        u_rot = rot_box.union(b2)
        m_rot = u_rot.to_mesh()
        self.assertTrue(m_rot.watertight_ok)
        self.assertAlmostEqual(_mesh_signed_vol(m_rot), u_rot.stats().exact_vol, places=5)
        self.assertAlmostEqual(u_rot.stats().exact_vol, 650.708333333, places=4)
        u_rot_mir = u_rot.mirror_plane(1, -1, 0, 0)
        self.assertAlmostEqual(u_rot_mir.stats().exact_vol, u_rot.stats().exact_vol, places=5)
        u_rot_mir.close()
        rot_box.close()
        b2.close()
        u_rot.close()

        # [P0-3] Smooth curved analytic & fillet tessellation honors segs_per_quad & converges in volume!
        curved_cases = [
            pq.Solid.make_sphere(0, 0, 0, 8),
            pq.Solid.make_cylinder(0, 0, 0, 10, 5),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_STEINMETZ, 16),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_SPHERE_IN_BOX_VOID, 10, 5),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_HOLLOW_SPHERE_VOID, 10, 5),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_TORUS_SPHERE_DIFF),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_CONE_CYL_INTER, 6, 4, 9),
            pq.Solid.make_analytic_preset(pq.PYBS_PRESET_OBLIQUE_ELLIPSE),
            pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_ROUNDED),
            pq.Solid.make_filleted_box(0, 0, 0, 10, 12, 14, 2, mode=pq.PYBS_FILLET_1EDGE),
            pq.Solid.make_filleted_box(0, 0, 0, 12, 14, 10, 2, mode=pq.PYBS_FILLET_4TOP),
        ]
        for sol in curved_cases:
            try:
                m_lo = sol.to_mesh(segs_per_quad=4)
                m_hi = sol.to_mesh(segs_per_quad=12)
                self.assertGreater(m_hi.n_tris, m_lo.n_tris)
                ev = sol.stats().exact_vol
                mv = _mesh_signed_vol(m_hi)
                rel = abs(mv - ev) / max(1.0, abs(ev))
                self.assertLess(rel, 0.02, f"Curved mesh volume diverged: mv={mv}, ev={ev}")
                # [R3 P2-3] Zero degenerate pole triangles & exact closed half-edge pairing (unmatched_he == 0)
                he_counts: dict[tuple[tuple[int, int, int], tuple[int, int, int]], int] = {}
                pos = m_lo.positions
                for t in range(m_lo.n_tris):
                    o = 9 * t
                    a = (pos[o], pos[o + 1], pos[o + 2])
                    b = (pos[o + 3], pos[o + 4], pos[o + 5])
                    c = (pos[o + 6], pos[o + 7], pos[o + 8])
                    ux, uy, uz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
                    vx, vy, vz = c[0] - a[0], c[1] - a[1], c[2] - a[2]
                    area2 = ((uy * vz - uz * vy) ** 2 + (uz * vx - ux * vz) ** 2 + (ux * vy - uy * vx) ** 2) ** 0.5
                    self.assertGreater(area2, 1e-12, f"Degenerate triangle {t} in curved mesh")
                    qa = (round(a[0] * 1e6), round(a[1] * 1e6), round(a[2] * 1e6))
                    qb = (round(b[0] * 1e6), round(b[1] * 1e6), round(b[2] * 1e6))
                    qc = (round(c[0] * 1e6), round(c[1] * 1e6), round(c[2] * 1e6))
                    for e0, e1 in ((qa, qb), (qb, qc), (qc, qa)):
                        he_counts[(e0, e1)] = he_counts.get((e0, e1), 0) + 1
                unmatched = sum(1 for (e0, e1), cnt in he_counts.items() if he_counts.get((e1, e0), 0) != cnt)
                self.assertEqual(unmatched, 0, f"Curved mesh has {unmatched} unmatched half-edges")
            finally:
                sol.close()

        # [P2-3] BREP_WITH_VOIDS export_step reports n_closed_shells == 2
        vb = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_SPHERE_IN_BOX_VOID, 10, 5)
        try:
            _, rep_vb = vb.export_step_bytes(schema="ap214")
            self.assertTrue(rep_vb.ok)
            self.assertEqual(rep_vb.n_closed_shells, 2)
        finally:
            vb.close()

        # [P0-4] Out-of-bounds loop_starts/loop_lens rejected fail-closed by pybs_make_extruded_holed_poly_i64
        lib = sb.get_strict_lib()
        xs = (ctypes.c_int64 * 4)(0, 10, 10, 0)
        ys = (ctypes.c_int64 * 4)(0, 0, 10, 10)
        bad_st = (ctypes.c_uint32 * 1)(2)
        bad_ln = (ctypes.c_uint32 * 1)(4)  # 2 + 4 > n_pts=4!
        is_h = (ctypes.c_uint32 * 1)(0)
        self.assertIsNone(lib.pybs_make_extruded_holed_poly_i64(xs, ys, 4, bad_st, bad_ln, is_h, 1, 0, 10, 1))

        # [P1-1] HLR on rotated w=5 shell preserves exact world projection scale & holed plate sees hole!
        rot5 = pq.Solid.make_box(0, 0, 0, 7, 7, 7).rotate_z_cayley(1, 2, 0, 0, 0)
        try:
            hlr_r = rot5.run_hlr((0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1))
            max_uv = max(max(abs(s["u0"]), abs(s["v0"]), abs(s["u1"]), abs(s["v1"])) for s in hlr_r["segs"])
            self.assertLess(max_uv, 12.0, f"Rotated w=5 HLR leaked unscaled coords: max_uv={max_uv}")
        finally:
            rot5.close()

        thin_holed = pq.Solid.make_extruded_holed_poly(
            [
                ([(0, 0), (10, 0), (10, 10), (0, 10)], False),
                ([(2, 2), (2, 8), (8, 8), (8, 2)], True),
            ],
            0,
            2,
        )
        try:
            hlr_h = thin_holed.run_hlr((0, 0, 0, -2, 1, 2, 1, -2, 2, 2, 2, 1, 3))
            self.assertGreater(hlr_h["n_visible"], 8)
        finally:
            thin_holed.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
