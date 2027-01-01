# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
"""5 Genuine Ported OpenSCAD Demos (`openscad/openscad`) in Strict Verified Mode.

Demos ported:
  1. `oscad_ex003_bossed_pierced_block`    — `examples/Old/example003.scad` (genus-5 3-axis CSG manifold)
  2. `oscad_ex024_menger_sponge`           — `examples/Old/example024.scad` (exact level-1 Menger sponge)
  3. `oscad_ex016_slotted_crossbar`        — `examples/Old/example016.scad` (4-way rotated slotted crossbar)
  4. `oscad_basics_minkowski_rounded_box`  — `examples/Basics/minkowski.scad` (`rounded_box([60,40,20], 4)`)
  5. `oscad_basics_csg_hollow_cube`        — `examples/Basics/CSG.scad` & `Old/example004.scad` (`BREP_WITH_VOIDS`)
"""

from __future__ import annotations

import math
from fractions import Fraction

from alg_cad_helpers import (
    AlgebraicCheck,
    DemoResult,
    box_centered,
    certify_valid_range_sturm,
    extreme_face_plane,
    solve_krawczyk,
    union_all,
)
import pybrep_query as pq
import slvs2_solve


def demo_oscad_ex003_bossed_pierced_block() -> DemoResult:
    """Port of OpenSCAD `examples/Old/example003.scad` (3-axis bossed & pierced genus-5 block)."""
    checks: list[AlgebraicCheck] = []
    # Upstream dimensions: core cube(30), 3 bosses [40,15,15], 3 cuts [50,10,10]
    core_s, boss_l, boss_w, bore_w, bore_l = 30, 40, 15, 10, 50

    # Algebraic constraint: uniform boss wall thickness t = (boss_w - bore_w)/2
    # and boss overhang h_ov = (boss_l - core_s)/2 solved via SLVS2 Krawczyk
    t_v, ov_v = slvs2_solve.dag_var(0), slvs2_solve.dag_var(1)
    geom_sys = slvs2_solve.DagSystem(
        nvars=2,
        eqs=[
            slvs2_solve.dag_const(2) * t_v + slvs2_solve.dag_const(bore_w) - slvs2_solve.dag_const(boss_w),
            slvs2_solve.dag_const(2) * ov_v + slvs2_solve.dag_const(core_s) - slvs2_solve.dag_const(boss_l),
        ],
    )
    g_root, chk_g = solve_krawczyk(
        geom_sys, [2.4, 4.9], label="Boss wall thickness t=5/2 and protrusion overhang=5 constraints"
    )
    assert g_root.rat(0) == Fraction(5, 2) and g_root.rat(1) == 5
    checks.append(chk_g)

    # Exact #validRange on bore width: 0 < bore_w < boss_w = 15 (keeps hollow boss sleeves intact)
    checks.append(
        certify_valid_range_sturm(
            label="3-axis bore width validity 0 < bore_w < boss_w = 15",
            param_name="bore_w",
            barriers=[
                ("bore_w = 0 (closed solid)", [0, 1], (-1, 1), (1, 1), 1),
                ("bore_w - 15 = 0 (bore blows through boss wall)", [-15, 1], (14, 1), (16, 1), 1),
            ],
            valid_interval_desc="(0, 15)",
            valid_sample=Fraction(10),
            invalid_samples=[Fraction(0), Fraction(15), Fraction(20)],
            predicate=lambda w: 0 < w < 15,
        )
    )

    core = box_centered(0, 0, 0, core_s, core_s, core_s)
    bx = box_centered(0, 0, 0, boss_l, boss_w, boss_w)
    by = box_centered(0, 0, 0, boss_w, boss_l, boss_w)
    bz = box_centered(0, 0, 0, boss_w, boss_w, boss_l)
    body = union_all([core, bx, by, bz])

    cx = box_centered(0, 0, 0, bore_l, bore_w, bore_w)
    cy = box_centered(0, 0, 0, bore_w, bore_l, bore_w)
    cz = box_centered(0, 0, 0, bore_w, bore_w, bore_l)
    cutters = union_all([cx, cy, cz])

    solid = body.cut(cutters)
    for tmp in (core, bx, by, bz, body, cx, cy, cz, cutters):
        tmp.close()

    top_z, chk_z = extreme_face_plane(solid, "+Z")
    assert abs(top_z - 20.0) < 1e-9
    checks.append(chk_z)

    # Exact volume:
    #   body = 30^3 + 3 * (10 * 15 * 15) = 27000 + 6750 = 33750
    #   cut  = 3 * (40 * 10 * 10) - 2 * 10^3 = 12000 - 2000 = 10000
    #   net  = 23750.0
    exp_vol = 23750.0
    return DemoResult(
        demo_id="oscad_ex003_bossed_pierced_block",
        ecosystem="OpenSCAD",
        title="3-Axis Bossed & Pierced CSG Block (example003.scad)",
        upstream_url="https://github.com/openscad/openscad/blob/master/examples/Old/example003.scad",
        upstream_file="examples/Old/example003.scad",
        upstream_snippet=(
            "difference() { union() { cube([30,30,30],true); cube([40,15,15],true); "
            "cube([15,40,15],true); cube([15,15,40],true); } "
            "union() { cube([50,10,10],true); cube([10,50,10],true); cube([10,10,50],true); } }"
        ),
        algebraic_upgrade=(
            "Solves boss sleeve wall thickness (5/2 mm) and protrusion overhang (5 mm) via "
            "SLVS2 Krawczyk, certifies bore_w in (0, 15) via VKernelAlg Sturm isolation, "
            "and certifies exact genus-5 topological manifoldness with live verified 2D HLR."
        ),
        fidelity_note="100% verbatim exact B-Rep geometry (exact volume 23750.0, genus 5).",
        solid=solid,
        expected_volume=exp_vol,
        expected_solids=1,
        expected_shells=1,
        schema="ap242",
        algebraic_checks=checks,
        probes=[
            ((0, 0, 0), 0, "empty central 3-axis bore junction"),
            ((18, 6, 0), 1, "inside +X boss sleeve wall"),
            ((12, 12, 12), 1, "inside outer core cube corner"),
            ((18, 0, 0), 0, "inside +X bore channel"),
        ],
        run_hlr_check=True,
    )


def demo_oscad_ex024_menger_sponge() -> DemoResult:
    """Port of OpenSCAD `examples/Old/example024.scad` (exact Level-1 Menger Sponge)."""
    checks: list[AlgebraicCheck] = []
    # Exact canonical ratio: side D = 90 (divisible by 3 -> exact integer channel l = 30!)
    D = 90

    # Algebraic constraint: l = D/3 and remaining corner sub-cube edge s = (D - l)/2 = D/3
    l_v, s_v = slvs2_solve.dag_var(0), slvs2_solve.dag_var(1)
    menger_sys = slvs2_solve.DagSystem(
        nvars=2,
        eqs=[
            slvs2_solve.dag_const(3) * l_v - slvs2_solve.dag_const(D),
            slvs2_solve.dag_const(2) * s_v + l_v - slvs2_solve.dag_const(D),
        ],
    )
    m_root, chk_m = solve_krawczyk(
        menger_sys, [29.5, 29.5], label="Menger self-similar partition 3*l = D and 2*s + l = D"
    )
    l_exact = m_root.rat(0)
    assert l_exact == 30 and m_root.rat(1) == 30
    checks.append(chk_m)

    # Exact #validRange on channel ratio alpha = l / D: 0 < alpha < 1 (connected genus-5 sponge)
    checks.append(
        certify_valid_range_sturm(
            label="Menger channel ratio validity 0 < l < D = 90",
            param_name="l",
            barriers=[
                ("l = 0 (unpierced cube)", [0, 1], (-1, 1), (1, 1), 1),
                ("l - 90 = 0 (sponge dissolves completely)", [-90, 1], (89, 1), (91, 1), 1),
            ],
            valid_interval_desc="(0, 90); canonical self-similar point l = 30 (20/27 volume fraction)",
            valid_sample=Fraction(30),
            invalid_samples=[Fraction(0), Fraction(90)],
            predicate=lambda lv: 0 < lv < 90,
        )
    )

    cube = box_centered(0, 0, 0, D, D, D)
    span = D + 10
    ch_x = box_centered(0, 0, 0, span, l_exact, l_exact)
    ch_y = box_centered(0, 0, 0, l_exact, span, l_exact)
    ch_z = box_centered(0, 0, 0, l_exact, l_exact, span)
    cutters = union_all([ch_x, ch_y, ch_z])
    solid = cube.cut(cutters)
    for tmp in (cube, ch_x, ch_y, ch_z, cutters):
        tmp.close()

    # Exact volume = (20/27) * D^3 = 20 * 30^3 = 540000.0
    exp_vol = float(20 * (30 ** 3))
    return DemoResult(
        demo_id="oscad_ex024_menger_sponge",
        ecosystem="OpenSCAD",
        title="Exact Level-1 Menger Sponge (example024.scad)",
        upstream_url="https://github.com/openscad/openscad/blob/master/examples/Old/example024.scad",
        upstream_file="examples/Old/example024.scad",
        upstream_snippet=(
            "module menger() { difference() { cube(D, center=true); "
            "for (v=[[0,0,0],[0,0,90],[0,90,0]]) rotate(v) menger_negative(side=D, maxside=D, level=n); } }"
        ),
        algebraic_upgrade=(
            "Replaces floating-point D/3 division with exact rational self-similarity system "
            "3*l = D, 2*s + l = D solved via SLVS2 Krawczyk, Sturm-certified #validRange l in (0, 90), "
            "and exact genus-5 topological volume invariant (20/27)*D^3."
        ),
        fidelity_note=(
            "Exact Level-1 Menger sponge at D=90 (exact 20/27 ratio without floating-point 100/3); "
            "upstream level=3 diagonal half-cut is deeper recursion of the same exact CSG rule."
        ),
        solid=solid,
        expected_volume=exp_vol,
        expected_solids=1,
        expected_shells=1,
        schema="ap214",
        algebraic_checks=checks,
        probes=[
            ((0, 0, 0), 0, "center void of Menger sponge"),
            ((30, 30, 30), 1, "inside corner sub-cube"),
            ((30, 0, 0), 0, "inside X-axis channel"),
            ((30, 30, 0), 1, "inside edge-bridge sub-cube"),
        ],
        run_hlr_check=True,
    )


def demo_oscad_ex016_slotted_crossbar() -> DemoResult:
    """Port of OpenSCAD `examples/Old/example016.scad` (4-way rotated slotted H-crossbar core)."""
    checks: list[AlgebraicCheck] = []
    # Upstream exact verbatim parameters (core blk1 - 4x rotated blk2 without external STL import):
    #   blk1 = cube([65, 28, 28], center=true) -> [-65/2, 65/2] x [-14, 14] x [-14, 14]
    #   blk2 = translate([0,0,15/2]) cube([60, 28, 14], center=true) - cube([8, 32, 32], center=true)
    #   rotated at alpha in {0, 90, 180, 270} around X axis!
    # Notice: 4 rotations of z in [1/2, 29/2] leave an exact central square shaft [-1/2, 1/2]^2
    # along X, plus central rib [-4, 4] x [-14, 14]^2 and end flanges |x| in [30, 65/2]!
    L1, W1 = Fraction(65), Fraction(28)
    L2, rib_w, z_off, h2 = Fraction(60), Fraction(8), Fraction(15, 2), Fraction(14)

    # Algebraic constraint: solve exact end-flange thickness e_t = (L1 - L2)/2 = 5/2
    # and inner core half-width c_h = z_off - h2/2 = 1/2 via SLVS2 Krawczyk!
    et_v, ch_v = slvs2_solve.dag_var(0), slvs2_solve.dag_var(1)
    bar_sys = slvs2_solve.DagSystem(
        nvars=2,
        eqs=[
            slvs2_solve.dag_const(2) * et_v + slvs2_solve.dag_const(60) - slvs2_solve.dag_const(65),
            ch_v + slvs2_solve.dag_const(7) - slvs2_solve.dag_const("15/2"),
        ],
    )
    b_root, chk_b = solve_krawczyk(
        bar_sys, [2.4, 0.48], label="End-flange thickness 5/2 mm and inner core half-span 1/2 mm"
    )
    assert b_root.rat(0) == Fraction(5, 2) and b_root.rat(1) == Fraction(1, 2)
    checks.append(chk_b)

    # Exact #validRange on z_off so the 4 rotated cutouts stay distinct from the X-axis (z_off > h2/2 = 7)
    # and still penetrate blk1 (z_off - h2/2 < W1/2 = 14 -> z_off < 21)
    checks.append(
        certify_valid_range_sturm(
            label="Slotted crossbar shaft-core clearance 7 < z_off < 21",
            param_name="z_off",
            barriers=[
                ("z_off - 7 = 0 (cutouts sever central shaft)", [-7, 1], (6, 1), (8, 1), 1),
                ("z_off - 21 = 0 (cutouts miss outer body)", [-21, 1], (20, 1), (22, 1), 1),
            ],
            valid_interval_desc="(7, 21); canonical z_off = 15/2 leaves exact 1x1 central core",
            valid_sample=Fraction(15, 2),
            invalid_samples=[Fraction(7), Fraction(21)],
            predicate=lambda z: 7 < z < 21,
        )
    )

    blk1 = box_centered(0, 0, 0, L1, W1, W1)
    # Subtract the 4 rotated slot cutouts on left (-30..-4) and right (4..30) of the central rib
    # sequentially so every intermediate B-Rep stays strictly single-shell (n_shells == 1)!
    slot_cuts = []
    for sx0, sx1 in ((-30, -4), (4, 30)):
        slot_cuts.extend([
            pq.Solid.make_box(sx0, -15, Fraction(1, 2), sx1, 15, Fraction(29, 2)),      # alpha = 0 (+Z)
            pq.Solid.make_box(sx0, Fraction(-29, 2), -15, sx1, Fraction(-1, 2), 15),    # alpha = 90 (-Y)
            pq.Solid.make_box(sx0, -15, Fraction(-29, 2), sx1, 15, Fraction(-1, 2)),    # alpha = 180 (-Z)
            pq.Solid.make_box(sx0, Fraction(1, 2), -15, sx1, Fraction(29, 2), 15),      # alpha = 270 (+Y)
        ])
    solid = blk1.clone()
    for c in slot_cuts:
        nxt = solid.cut(c)
        solid.close()
        solid = nxt
    blk1.close()
    for c in slot_cuts:
        c.close()

    # Exact volume:
    #   End flanges: 2 * (5/2) * 28 * 28 = 5 * 784 = 3920
    #   Central rib: 8 * 28 * 28 = 6272
    #   2 connecting shaft necks (|x| in [4, 30], length 26 each): 2 * 26 * (1 * 1) = 52
    #   Total = 3920 + 6272 + 52 = 10244.0
    exp_vol = 10244.0
    return DemoResult(
        demo_id="oscad_ex016_slotted_crossbar",
        ecosystem="OpenSCAD",
        title="4-Way Rotated Slotted H-Crossbar (example016.scad)",
        upstream_url="https://github.com/openscad/openscad/blob/master/examples/Old/example016.scad",
        upstream_file="examples/Old/example016.scad",
        upstream_snippet=(
            "module blk1() { cube([65,28,28],true); } "
            "module blk2() { difference() { translate([0,0,7.5]) cube([60,28,14],true); cube([8,32,32],true); } } "
            "difference() { blk1(); for (alpha=[0,90,180,270]) rotate(alpha,[1,0,0]) blk2(); }"
        ),
        algebraic_upgrade=(
            "Replaces floating-point 7.5 offsets with exact Fraction(15,2) rational coordinates, "
            "solves the end-flange (5/2 mm) and 1x1 mm central core span via SLVS2 Krawczyk, "
            "and certifies the shaft-severance barrier z_off > 7 via VKernelAlg Sturm isolation."
        ),
        fidelity_note=(
            "100% exact B-Rep for the procedural CSG core (`blk1 - 4x blk2`, exact volume 10244.0); "
            "external binary mesh `import(\"example016.stl\")` omitted (STL mesh import is non-analytic)."
        ),
        solid=solid,
        expected_volume=exp_vol,
        expected_solids=1,
        expected_shells=1,
        schema="ap242",
        algebraic_checks=checks,
        probes=[
            ((0, 0, 0), 1, "inside central rib"),
            ((31, 10, 10), 1, "inside +X end flange"),
            ((15, 0, 0), 1, "inside 1x1 mm surviving central shaft"),
            ((15, 5, 5), 0, "inside carved radial slot"),
        ],
        run_hlr_check=True,
    )


def demo_oscad_basics_minkowski_rounded_box() -> DemoResult:
    """Port of OpenSCAD `examples/Basics/minkowski.scad` (`rounded_box([60, 40, 20], 4)`)."""
    checks: list[AlgebraicCheck] = []
    sx, sy, sz, r = 60, 40, 20, 4

    # Algebraic constraint: core half-extents hx, hy, hz satisfy 2*(h_i + r) = s_i
    hx, hy, hz = slvs2_solve.dag_var(0), slvs2_solve.dag_var(1), slvs2_solve.dag_var(2)
    mink_sys = slvs2_solve.DagSystem(
        nvars=3,
        eqs=[
            slvs2_solve.dag_const(2) * (hx + slvs2_solve.dag_const(r)) - slvs2_solve.dag_const(sx),
            slvs2_solve.dag_const(2) * (hy + slvs2_solve.dag_const(r)) - slvs2_solve.dag_const(sy),
            slvs2_solve.dag_const(2) * (hz + slvs2_solve.dag_const(r)) - slvs2_solve.dag_const(sz),
        ],
    )
    m_root, chk_m = solve_krawczyk(
        mink_sys, [25.5, 15.5, 5.5], label="Minkowski outer-envelope preservation 2*(h_i + r) = s_i"
    )
    assert m_root.rat(0) == 26 and m_root.rat(1) == 16 and m_root.rat(2) == 6
    checks.append(chk_m)

    checks.append(
        certify_valid_range_sturm(
            label="Minkowski tray corner radius 0 < r < sz/2 = 10",
            param_name="r",
            barriers=[
                ("r = 0 (sharp box)", [0, 1], (-1, 1), (1, 1), 1),
                ("2*r - 20 = 0 (Z core vanishes)", [-20, 2], (9, 1), (11, 1), 1),
            ],
            valid_interval_desc="(0, 10)",
            valid_sample=Fraction(4),
            invalid_samples=[Fraction(0), Fraction(10)],
            predicate=lambda rv: 0 < rv < 10,
        )
    )

    # Exact analytic Minkowski sum [-26,26]x[-16,16]x[-6,6] (+) Ball(4) -> [-30,30]x[-20,20]x[-10,10]
    solid = pq.Solid.make_filleted_box(-26, -16, -6, 26, 16, 6, 4, mode=pq.PYBS_FILLET_ROUNDED)
    top_z, chk_z = extreme_face_plane(solid, "+Z")
    assert abs(top_z - 10.0) < 1e-9
    checks.append(chk_z)

    ax, ay, az = 52.0, 32.0, 12.0
    exp_vol = (
        ax * ay * az
        + 2.0 * r * (ax * ay + ay * az + az * ax)
        + math.pi * (r ** 2) * (ax + ay + az)
        + (4.0 / 3.0) * math.pi * (r ** 3)
    )
    return DemoResult(
        demo_id="oscad_basics_minkowski_rounded_box",
        ecosystem="OpenSCAD",
        title="Exact Analytic Minkowski Rounded Box (Basics/minkowski.scad)",
        upstream_url="https://github.com/openscad/openscad/blob/master/examples/Basics/minkowski.scad",
        upstream_file="examples/Basics/minkowski.scad",
        upstream_snippet=(
            "size = [60, 40, 20]; radius = 4; "
            "module rounded_box(size, radius) { minkowski() { "
            "cube(size - 2*[radius,radius,radius], center=true); sphere(r=radius); } }"
        ),
        algebraic_upgrade=(
            "Replaces OpenSCAD's faceted mesh minkowski() ($fa=6, $fs=0.5) with an exact "
            "26-face analytic B-Rep (planes + cylinders + spheres) via verified VKernelFillet, "
            "SLVS2 Krawczyk core-shrinkage solver, and Sturm-certified #validRange r in (0, 10)."
        ),
        fidelity_note=(
            "100% exact analytic B-Rep for `rounded_box([60,40,20], 4)`; upstream tray inner "
            "cavity subtraction (`rounded_box - inner_rounded_box - top_cut`) awaits `vkcb` "
            "curved Boolean binding in `pybrep_bridge_strict.c`."
        ),
        solid=solid,
        expected_volume=exp_vol,
        expected_solids=1,
        expected_shells=1,
        schema="ap242",
        algebraic_checks=checks,
        probes=[
            ((0, 0, 0), 1, "inside Minkowski rounded box center"),
            ((30, 0, 0), 2, "on +X planar face"),
            ((29, 19, 9), 0, "outside spherical corner blend near (30,20,10)"),
        ],
        run_hlr_check=False,
    )


def demo_oscad_basics_csg_hollow_cube() -> DemoResult:
    """Port of OpenSCAD `examples/Basics/CSG.scad` / `Old/example004.scad` (`cube(30) - sphere(r)`)."""
    checks: list[AlgebraicCheck] = []
    # Upstream: `difference() { cube(30, center=true); sphere(r); }`
    # In the interior-void regime (0 < r < H = 15, e.g. r = 10), this yields an exact
    # curved analytic BREP_WITH_VOIDS solid certified by VKernelCad3D + StepExportV3!
    H, r = 15, 10

    # Algebraic constraint: minimum wall thickness w = H - r = 5 solved via SLVS2 Krawczyk
    w_v = slvs2_solve.dag_var(0)
    wall_sys = slvs2_solve.DagSystem(
        nvars=1, eqs=[w_v + slvs2_solve.dag_const(r) - slvs2_solve.dag_const(H)]
    )
    w_root, chk_w = solve_krawczyk(
        wall_sys, [4.8], label="Hollow cavity minimum wall thickness w + r = H (w = 5 mm)"
    )
    assert w_root.rat(0) == 5
    checks.append(chk_w)

    # Live verified VKernelCad3D convex containment proof: Sphere(10) + 4 subset int(Box[-15,15]^3)
    cont_ok = pq.vkcad3d_check_convex_containment(
        0, (-H, -H, -H, H, H, H), 3, (0, 0, 0, r, 0, 0), 4
    )
    cont_fail = pq.vkcad3d_check_convex_containment(
        0, (-H, -H, -H, H, H, H), 3, (0, 0, 0, 20, 0, 0), 0
    )
    assert cont_ok and not cont_fail
    checks.append(
        AlgebraicCheck(
            kind="vkcad3d_convex_containment",
            description="VKernelCad3D certifies Sphere(10) + 4mm margin subset int(Box[-15,15]^3) and rejects r=20",
            passed=cont_ok and not cont_fail,
            details={"H": H, "r_void": r, "margin_eps": 4, "r_20_rejected": not cont_fail},
        )
    )

    checks.append(
        certify_valid_range_sturm(
            label="Enclosed spherical void topological regime 0 < r < H = 15",
            param_name="r",
            barriers=[
                ("r = 0 (solid cube)", [0, 1], (-1, 1), (1, 1), 1),
                ("r - 15 = 0 (sphere breaches cube faces -> breakthrough bifurcation)", [-15, 1], (14, 1), (16, 1), 1),
            ],
            valid_interval_desc="(0, 15) for BREP_WITH_VOIDS interior cavity",
            valid_sample=Fraction(10),
            invalid_samples=[Fraction(0), Fraction(15), Fraction(20)],
            predicate=lambda rv: 0 < rv < 15,
        )
    )

    solid = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_SPHERE_IN_BOX_VOID, H, r)
    exp_vol = float((2 * H) ** 3) - (4.0 / 3.0) * math.pi * (r ** 3)
    return DemoResult(
        demo_id="oscad_basics_csg_hollow_cube",
        ecosystem="OpenSCAD",
        title="CSG Cube-Minus-Sphere Interior Void (CSG.scad / example004.scad)",
        upstream_url="https://github.com/openscad/openscad/blob/master/examples/Old/example004.scad",
        upstream_file="examples/Old/example004.scad & examples/Basics/CSG.scad",
        upstream_snippet="difference() { cube(30, center=true); sphere(r); }  // r=10 cavity regime",
        algebraic_upgrade=(
            "Certifies strict cavity containment Sphere(10) subset int(Cube(30)) live via "
            "VKernelCad3D, isolates the breakthrough bifurcation r = 15 via Sturm counting, "
            "and exports exact ISO-10303-21 BREP_WITH_VOIDS (AIC 514 WR5) via StepExportV3."
        ),
        fidelity_note=(
            "Exact analytic curved B-Rep in the enclosed cavity regime r=10 < 15; upstream "
            "breakthrough regime r=20 (cube(30)-sphere(20)) is verified in libvbrep.a (`vkcb`) "
            "but not yet bound in `pybrep_bridge_strict.c`."
        ),
        solid=solid,
        expected_volume=exp_vol,
        expected_solids=1,
        expected_shells=2,
        schema="ap242",
        algebraic_checks=checks,
        probes=[
            ((0, 0, 0), 0, "inside central spherical cavity"),
            ((12, 0, 0), 1, "inside solid cube wall"),
            ((10, 0, 0), 2, "on inner spherical cavity surface"),
            ((15, 0, 0), 2, "on outer +X cube face"),
        ],
        run_hlr_check=False,
    )


def build_all_openscad_demos() -> list[DemoResult]:
    return [
        demo_oscad_ex003_bossed_pierced_block(),
        demo_oscad_ex024_menger_sponge(),
        demo_oscad_ex016_slotted_crossbar(),
        demo_oscad_basics_minkowski_rounded_box(),
        demo_oscad_basics_csg_hollow_cube(),
    ]
