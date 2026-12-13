#!/usr/bin/env freecadcmd
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Live FreeCAD 1.1.3 Verification Suite for VerifiedBRepWorkbench.
Runs inside real /usr/bin/freecadcmd with -M WS/Mod.
"""
from __future__ import annotations

import math
import os
import sys
import tempfile

import FreeCAD
import Part

WS = os.path.dirname(os.path.abspath(__file__))
MOD_DIR = os.environ.get("VERIFIED_BREP_MOD_DIR") or os.path.join(WS, "Mod", "VerifiedBRep")
if MOD_DIR not in sys.path:
    sys.path.insert(0, MOD_DIR)

import verified_brep_api as api
import verified_brep_features as feat


def assert_shape_ok(label: str, obj, exp_vol: float, rel_tol: float = 0.015, exp_sheets: int = None):
    sh = obj.Shape
    assert not sh.isNull(), f"{label}: FreeCAD Part.Shape is Null"
    assert sh.isValid(), f"{label}: FreeCAD Part.Shape.isValid() is False"
    shells = sh.Shells
    assert len(shells) >= 1, f"{label}: expected >= 1 shell in Part.Shape"
    assert all(s.isClosed() for s in shells), f"{label}: not all FreeCAD shells are closed!"
    assert obj.CertRC == api.BREP_OK, f"{label}: CertRC={obj.CertRC}"
    assert obj.LineageRC == api.BREP_OK, f"{label}: LineageRC={obj.LineageRC}"
    assert obj.SortedRC == api.BREP_OK, f"{label}: SortedRC={obj.SortedRC}"
    assert obj.WatertightOK, f"{label}: x86-64 WatertightOK is False"
    assert obj.OcctValid, f"{label}: OCCT BRepCheck_Analyzer valid is False"
    if exp_sheets is not None:
        assert obj.VerifiedSheetCount == exp_sheets, (
            f"{label}: expected {exp_sheets} sheets, got {obj.VerifiedSheetCount}"
        )
    fc_vol = sh.Volume
    ex_vol = obj.ExactVolume
    rel_fc = abs(fc_vol - exp_vol) / max(abs(exp_vol), 1e-9)
    rel_ex = abs(ex_vol - exp_vol) / max(abs(exp_vol), 1e-9)
    assert rel_fc <= rel_tol, f"{label}: FC Vol={fc_vol:.4f} vs Exp={exp_vol:.4f} (rel={rel_fc:.4f})"
    assert rel_ex <= rel_tol, f"{label}: Exact Vol={ex_vol:.4f} vs Exp={exp_vol:.4f} (rel={rel_ex:.4f})"
    print(
        f"[PASS] {label:42s} | FC_Vol={fc_vol:9.3f} Ex_Vol={ex_vol:9.3f} Exp={exp_vol:9.3f} "
        f"| Valid={sh.isValid()} Closed={all(s.isClosed() for s in shells)} "
        f"| F={obj.VerifiedFaceCount:3d} S={obj.VerifiedSheetCount} Cert=OK"
    )


def main() -> int:
    print(f"=== Live FreeCAD {'.'.join(FreeCAD.Version()[:3])} VerifiedBRep Test Suite ===")
    ctx = api.get_context()
    ctx.reset_stats()

    er_pass = ctx.exact_rat_selftest()
    assert er_pass == 7, f"exact_rat_selftest failed: {er_pass}/7"
    assert ctx.supports_r3_p1_1(), "R3-P1-1 support missing"
    print(f"[PASS] x86-64 ExactRat 47-fn selftest: {er_pass}/7 | R3-P1-1 supported: True")

    doc = FreeCAD.newDocument("VerifiedBRepLive")

    # 1. Parametric Pad - Pocket (F1 - F2)
    pad = feat.make_verified_box(doc, "Pad_F1", 1, 0, 0, 0, 20, 20, 20, curve_segs=16)
    pocket_tool = feat.make_verified_cylinder(doc, "PocketCyl_F2", 2, 10, 10, 0, 20, 4, curve_segs=16)
    part_a = feat.make_verified_boolean(doc, "Part_PadMinusPocket", 2, pad, pocket_tool, "Cut", curve_segs=16)
    doc.recompute()
    exp_pad_pocket = 8000.0 - math.pi * 16.0 * 20.0
    assert_shape_ok("1. Pad - Pocket (F1 - F2)", part_a, exp_pad_pocket, exp_sheets=1)

    # Record TNP targets BEFORE upstream edit
    vsh_a = api.get_live_shape(part_a)
    top_str = "Face;F1:PL:5+#0"
    cyl_str = "Face;F2xT2:CY:0-#0"
    top_idx_a = vsh_a.resolve_element(top_str)
    cyl_idx_a = vsh_a.resolve_element(cyl_str)
    assert top_idx_a >= 0 and cyl_idx_a >= 0, f"Initial TNP resolution failed: {top_idx_a}, {cyl_idx_a}"
    q_top = api.BrepX64TopoName(1, 0, api.SURF_PLANE, 5, 0, 1, 0, 0xDEADBEEF)
    q_cyl = api.BrepX64TopoName(2, 2, api.SURF_CYLINDER, 0, 0, 0, 0, 0xDEADBEEF)
    assert vsh_a.resolve_element_x64(q_top, ctx) == top_idx_a
    assert vsh_a.resolve_element_x64(q_cyl, ctx) == cyl_idx_a
    fc_faces_before = len(part_a.Shape.Faces)
    v_faces_before = part_a.VerifiedFaceCount

    # 2. TNP Immunity Test: Insert upstream Boss (F3) BEFORE Pocket (F2), rewire & recompute!
    boss = feat.make_verified_box(doc, "Boss_F3", 3, 18, 2, 2, 24, 8, 8, curve_segs=16)
    pad_boss = feat.make_verified_boolean(doc, "PadFuseBoss_F3", 3, pad, boss, "Fuse", curve_segs=16)
    # Rewire existing parametric Pocket Cut to use Pad+Boss upstream!
    part_a.Base = pad_boss
    doc.recompute()
    exp_pad_boss_pocket = 8000.0 + (6.0 * 6.0 * 6.0 - 2.0 * 6.0 * 6.0) - math.pi * 16.0 * 20.0
    assert_shape_ok("2. Upstream Boss + Pocket (TNP Edit)", part_a, exp_pad_boss_pocket, exp_sheets=1)

    vsh_b = api.get_live_shape(part_a)
    fc_faces_after = len(part_a.Shape.Faces)
    v_faces_after = part_a.VerifiedFaceCount
    assert fc_faces_after != fc_faces_before and v_faces_after != v_faces_before, (
        "Expected face counts to shift after upstream Boss insertion"
    )
    assert vsh_b.check_toponame_sorted_x64(ctx), "x86-64 toponame_map_check_sorted failed"
    assert vsh_b.verify_lineage_x64(api.get_live_shape(pad_boss), api.get_live_shape(pocket_tool), 2, ctx), (
        "x86-64 toponame_check_lineage failed"
    )
    top_idx_b = vsh_b.resolve_element_x64(q_top, ctx)
    cyl_idx_b = vsh_b.resolve_element_x64(q_cyl, ctx)
    assert top_idx_b >= 0 and cyl_idx_b >= 0, "TNP x86-64 bsearch lost face after upstream edit!"
    assert top_idx_b == vsh_b.resolve_element(top_str)
    assert cyl_idx_b == vsh_b.resolve_element(cyl_str)
    print(
        f"[PASS] TNP Immunity (live x86-64 bsearch)    | Raw FC faces: {fc_faces_before}->{fc_faces_after}, "
        f"Exact faces: {v_faces_before}->{v_faces_after} | Top:{top_idx_a}->{top_idx_b}, Cyl:{cyl_idx_a}->{cyl_idx_b}"
    )

    # Verify native FreeCAD Part interoperability (Common with a native Part.makeBox!)
    native_clip = Part.makeBox(15, 20, 20)
    common_native = part_a.Shape.common(native_clip)
    assert common_native.isValid() and common_native.Volume > 4000.0
    print(f"[PASS] Native FreeCAD Part.common interop    | Vol={common_native.Volume:.3f} Valid={common_native.isValid()}")

    # Verify exact STEP AP214 & STL export from live VerifiedShape
    with tempfile.TemporaryDirectory() as td:
        stp_path = os.path.join(td, "part_b.step")
        stl_path = os.path.join(td, "part_b.stl")
        assert vsh_b.export_step(stp_path)
        ok_stp, rep = vsh_b.verify_step_watertight(stp_path)
        assert ok_stp, f"STEP watertight verify failed: {rep.fail_reason}"
        assert vsh_b.export_stl(stl_path, 16, ctx) and os.path.getsize(stl_path) > 84
        print(
            f"[PASS] STEP AP214 & Watertight STL export    | STEP faces={rep.n_advanced_faces} "
            f"naked={rep.n_naked_edges} broken_loops={rep.n_broken_loops} | STL={os.path.getsize(stl_path)}B"
        )

    # 3. T19: Internal spherical cavity (Box - Sphere, ZBG S=2)
    cav_sph = feat.make_verified_sphere(doc, "CavitySph_F4", 4, 10, 10, 10, 4, curve_segs=16)
    t19 = feat.make_verified_boolean(doc, "T19_BoxMinusSphere", 4, pad, cav_sph, "Cut", curve_segs=16)
    doc.recompute()
    exp_t19 = 8000.0 - (4.0 / 3.0) * math.pi * 64.0
    assert_shape_ok("3. T19 Box - Inner Sphere Cavity", t19, exp_t19, exp_sheets=2)

    # 4. T33b: OCCT #1875 Russian-doll (hol = Sph(10) - Sph(2), Cut Sph(5) & Fuse Sph(5))
    s10 = feat.make_verified_sphere(doc, "Sph10_F10", 10, 0, 0, 0, 10, curve_segs=16)
    s2 = feat.make_verified_sphere(doc, "Sph2_F11", 11, 0, 0, 0, 2, curve_segs=16)
    s5 = feat.make_verified_sphere(doc, "Sph5_F12", 12, 0, 0, 0, 5, curve_segs=16)
    hol = feat.make_verified_boolean(doc, "T33b_Hollow", 11, s10, s2, "Cut", curve_segs=16)
    t33b_cut = feat.make_verified_boolean(doc, "T33b_RussianDollCut", 12, hol, s5, "Cut", curve_segs=16)
    t33b_fuse = feat.make_verified_boolean(doc, "T33b_RussianDollFuse", 13, hol, s5, "Fuse", curve_segs=16)
    doc.recompute()
    assert_shape_ok("4a. T33b Russian-Doll Cut (S10\\S2)\\S5", t33b_cut, 3500.0 * math.pi / 3.0, exp_sheets=2)
    assert_shape_ok("4b. T33b Russian-Doll Fuse (S10\\S2)US5", t33b_fuse, 4000.0 * math.pi / 3.0, exp_sheets=1)

    # 5. T32: FreeCAD #29373 — 4 coplanar slanted right-triangular wedges (Vol = 1625)
    wx = [0.0, 10.0, 0.0]
    w_acc = feat.make_verified_wedge(doc, "T32_W0", 20, wx, [0.0, 0.0, 10.0], 0.0, 10.0, curve_segs=12)
    for k in range(1, 4):
        wk = feat.make_verified_wedge(
            doc, f"T32_W{k}", 20 + k, wx, [5.0 * k, 5.0 * k, 5.0 * k + 10.0], 0.0, 10.0, curve_segs=12
        )
        w_acc = feat.make_verified_boolean(doc, f"T32_Fuse{k}", 20 + k, w_acc, wk, "Fuse", curve_segs=12)
    doc.recompute()
    assert_shape_ok("5. T32 4 Coplanar Slanted Wedges", w_acc, 1625.0, rel_tol=1e-6, exp_sheets=1)

    # 6. T42a: FreeCAD #26097 — 6x60 deg dome pockets over Q(sqrt(3))
    dome_sph = feat.make_verified_sphere(doc, "T42a_Sph", 30, 0, 0, 0, 10, curve_segs=16)
    dome_bot = feat.make_verified_box(doc, "T42a_Bot", 31, -12, -12, -12, 12, 12, 0, curve_segs=16)
    hemi = feat.make_verified_boolean(doc, "T42a_Hemi", 31, dome_sph, dome_bot, "Cut", curve_segs=16)
    p0 = feat.make_verified_box(doc, "T42a_Pocket0", 32, 5, -1, -1, 12, 1, 5, curve_segs=16)
    acc6 = hemi
    for k in range(6):
        pk = feat.make_verified_transform_z(doc, f"T42a_Rot{k}", 40 + k, p0, "SQRT3", k * 4, curve_segs=16)
        acc6 = feat.make_verified_boolean(doc, f"T42a_Cut{k}", 40 + k, acc6, pk, "Cut", curve_segs=16)
    doc.recompute()
    assert_shape_ok("6. T42a 6x60deg Dome Pockets Q(sqrt3)", acc6, 1821.4760, rel_tol=0.02, exp_sheets=1)

    # 7. Save and reload a real .FCStd document, verify persistence + live recompute!
    fcstd_env = os.environ.get("VERIFIED_BREP_FCSTD_OUT")
    tmp_fcstd_ctx = None if fcstd_env else tempfile.TemporaryDirectory(prefix="vbrep_fcstd_")
    try:
        fcstd_path = fcstd_env or os.path.join(tmp_fcstd_ctx.name, "verified_live_demo.FCStd")
        doc.saveAs(fcstd_path)
        saved_size = os.path.getsize(fcstd_path)
        doc_name = doc.Name
        FreeCAD.closeDocument(doc_name)

        # Clear live handle cache to prove reload genuinely restores & recomputes from .FCStd!
        api._LIVE_SHAPES.clear()
        doc2 = FreeCAD.openDocument(fcstd_path)
        assert doc2 is not None, "Failed to reload .FCStd"
        reloaded_names = [
            ("Part_PadMinusPocket", exp_pad_boss_pocket),
            ("T19_BoxMinusSphere", exp_t19),
            ("T33b_RussianDollFuse", 4000.0 * math.pi / 3.0),
            ("T32_Fuse3", 1625.0),
            ("T42a_Cut5", 1821.4760),
        ]
        for oname, ev in reloaded_names:
            o = doc2.getObject(oname)
            assert o is not None and o.Shape.isValid() and o.CertRC == api.BREP_OK
            assert abs(o.Shape.Volume - ev) / ev < 0.02
        # Force a full live recompute after reload on Part_PadMinusPocket & verify TNP bsearch!
        p_re = doc2.getObject("Part_PadMinusPocket")
        p_re.touch()
        doc2.recompute()
        vsh_re = api.get_live_shape(p_re)
        assert vsh_re.resolve_element_x64(q_top, ctx) == top_idx_b
        assert vsh_re.resolve_element_x64(q_cyl, ctx) == cyl_idx_b
        print(
            f"[PASS] .FCStd Save/Reload + Live Recompute   | File={os.path.basename(fcstd_path)} ({saved_size}B), "
            f"Objects={len(doc2.Objects)}, TNP bsearch preserved!"
        )
        FreeCAD.closeDocument(doc2.Name)
    finally:
        if tmp_fcstd_ctx is not None:
            tmp_fcstd_ctx.cleanup()

    _st, tot_calls, dist_fns = ctx.get_stats()
    assert tot_calls > 0 and dist_fns > 0
    print("-" * 78)
    print(f"LIVE FREECAD 1.1.3 SUMMARY: ALL CHECKS PASSED")
    print(f"VERIFIED X86-64 LIVE TELEMETRY: total={tot_calls}, distinct={dist_fns}/43")
    print(f"DETAIL: {ctx.stats_string()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
else:
    # FreeCAD's freecadcmd executes passed scripts with __name__ == module basename
    _rc = main()
    if _rc != 0:
        sys.exit(_rc)
