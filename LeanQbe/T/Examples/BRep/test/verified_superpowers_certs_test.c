/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit Test for ALL 19 Kernel-Verified Phase-2 B-Rep Superpowers
 * Certificate Checkers emitted by scripts/EmitBRepCertsAsm.lean:
 *   - NativeBRepMinkowskiCert (5 exported symbols)
 *   - NativeBRepProfilesCert  (9 exported symbols)
 *   - NativeBRepBezierCert    (5 exported symbols)
 *
 * Exercises positive geometric models AND adversarial counterexamples (including every
 * hardened 1P-review edge case) directly against kernel-verified x86-64 machine code.
 */
#include "brep_superpowers_certs_proto.h"

#include <limits.h>
#include <stdio.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *name) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", name);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", name);
    }
}

/* ============================================================================
 * Part 1: NativeBRepMinkowskiCert (5 / 5 live verified x86-64 symbols)
 * ============================================================================ */
static void test_minkowski_cert_x64(void) {
    printf("\n=== [1/3] NativeBRepMinkowskiCert (5 live verified x86-64 symbols) ===\n");

    /* 1. Offset plane: 3-4-5 normal N=(3,4,0), ||N||=5, r=2/1 -> d1 - d0 = 10 */
    BrepX64MinkOffsetCert pl;
    memset(&pl, 0, sizeof(pl));
    pl.kind = BREP_MINK_KIND_OFFSET_PLANE;
    pl.r_num = 2; pl.r_den = 1;
    pl.d0 = 15; pl.d1 = 25;
    pl.nx = 3; pl.ny = 4; pl.nz = 0;
    check(leanqbe_brep_mink_check_offset_plane(&pl) == 1ULL,
          "M1.1 offset_plane accepts exact 3-4-5 outward offset (r=2)");

    BrepX64MinkOffsetCert pl_bad = pl;
    pl_bad.d1 = 5; /* inward shift */
    check(leanqbe_brep_mink_check_offset_plane(&pl_bad) == 0ULL,
          "M1.2 offset_plane rejects inward shift (d1 < d0)");

    pl_bad = pl;
    pl_bad.d1 = 26; /* wrong distance */
    check(leanqbe_brep_mink_check_offset_plane(&pl_bad) == 0ULL,
          "M1.3 offset_plane rejects wrong offset distance");

    pl_bad = pl;
    pl_bad.d0 = INT64_MIN; /* signed overflow guard */
    check(leanqbe_brep_mink_check_offset_plane(&pl_bad) == 0ULL,
          "M1.4 offset_plane rejects INT64_MIN out-of-range");

    /* 2. Cylindrical edge blend: Z-axis A=(10,0,0), D=(0,0,1), r=5/1, N=(3,4,0), P=(13,4,0) */
    BrepX64MinkOffsetCert cyl;
    memset(&cyl, 0, sizeof(cyl));
    cyl.kind = BREP_MINK_KIND_CYL_EDGE;
    cyl.r_num = 5; cyl.r_den = 1;
    cyl.nx = 3; cyl.ny = 4; cyl.nz = 0;
    cyl.ax = 10; cyl.ay = 0; cyl.az = 0;
    cyl.dx = 0; cyl.dy = 0; cyl.dz = 1;
    cyl.px = 13; cyl.py = 4; cyl.pz = 0;
    check(leanqbe_brep_mink_check_cyl_edge(&cyl) == 1ULL,
          "M2.1 cyl_edge accepts exact 3-4-5 radial seam + G1 tangency");

    BrepX64MinkOffsetCert cyl_bad = cyl;
    cyl_bad.nx = -3; cyl_bad.ny = -4; /* anti-parallel inward normal */
    check(leanqbe_brep_mink_check_cyl_edge(&cyl_bad) == 0ULL,
          "M2.2 cyl_edge rejects anti-parallel inward normal");

    cyl_bad = cyl;
    cyl_bad.pz = 1; /* non-orthogonal to axis D=(0,0,1) */
    check(leanqbe_brep_mink_check_cyl_edge(&cyl_bad) == 0ULL,
          "M2.3 cyl_edge rejects non-orthogonal seam foot");

    /* 3. Spherical corner cap: V=(10,8,6), r=7/1, 2-3-6-7 vector (2,3,6), P=(12,11,12), N=(2,3,6) */
    BrepX64MinkOffsetCert sph;
    memset(&sph, 0, sizeof(sph));
    sph.kind = BREP_MINK_KIND_SPHERE_CORNER;
    sph.r_num = 7; sph.r_den = 1;
    sph.nx = 2; sph.ny = 3; sph.nz = 6;
    sph.ax = 10; sph.ay = 8; sph.az = 6;
    sph.px = 12; sph.py = 11; sph.pz = 12;
    check(leanqbe_brep_mink_check_sphere_corner(&sph) == 1ULL,
          "M3.1 sphere_corner accepts exact (2,3,6)/7 sphere incidence & G1 normal");

    BrepX64MinkOffsetCert sph_bad = sph;
    sph_bad.nx = 2; sph_bad.ny = 3; sph_bad.nz = 5; /* non-parallel normal */
    check(leanqbe_brep_mink_check_sphere_corner(&sph_bad) == 0ULL,
          "M3.2 sphere_corner rejects non-parallel normal");

    /* 4. Batch whole-shell offset certificate array */
    BrepX64MinkOffsetCert batch[3] = { pl, cyl, sph };
    check(leanqbe_brep_check_minkowski_offset(batch, 3ULL) == 1ULL,
          "M4.1 batch check_minkowski_offset accepts valid {plane, cyl, sphere} table");
    check(leanqbe_brep_check_minkowski_offset(batch, 0ULL) == 0ULL,
          "M4.2 batch check_minkowski_offset rejects empty table (n=0)");
    batch[2].kind = 99u; /* invalid kind */
    check(leanqbe_brep_check_minkowski_offset(batch, 3ULL) == 0ULL,
          "M4.3 batch check_minkowski_offset rejects unknown kind");

    /* 5. Morphological AABB monotonicity (DILATE, ERODE, OPEN_CLOSE, SHELL_CAVITY) */
    BrepX64MinkBoundsCert b;
    memset(&b, 0, sizeof(b));
    b.lo_a[0] = 0; b.lo_a[1] = 0; b.lo_a[2] = 0;
    b.hi_a[0] = 20; b.hi_a[1] = 16; b.hi_a[2] = 12;
    b.lo_b[0] = -2; b.lo_b[1] = -2; b.lo_b[2] = -2;
    b.hi_b[0] = 22; b.hi_b[1] = 18; b.hi_b[2] = 14;
    b.r = 2; b.op = BREP_MINK_OP_DILATE;
    check(leanqbe_brep_mink_check_bounds_monotone(&b) == 1ULL,
          "M5.1 bounds_monotone accepts DILATE [0,20]x[0,16]x[0,12] (+) B_2");

    b.lo_b[0] = 2; b.lo_b[1] = 2; b.lo_b[2] = 2;
    b.hi_b[0] = 18; b.hi_b[1] = 14; b.hi_b[2] = 10;
    b.op = BREP_MINK_OP_ERODE;
    check(leanqbe_brep_mink_check_bounds_monotone(&b) == 1ULL,
          "M5.2 bounds_monotone accepts ERODE [0,20]x[0,16]x[0,12] (-) B_2");

    b.lo_b[0] = 0; b.lo_b[1] = 0; b.lo_b[2] = 0;
    b.hi_b[0] = 20; b.hi_b[1] = 16; b.hi_b[2] = 12;
    b.op = BREP_MINK_OP_OPEN_CLOSE;
    check(leanqbe_brep_mink_check_bounds_monotone(&b) == 1ULL,
          "M5.3 bounds_monotone accepts OPEN_CLOSE outer-envelope invariance");

    b.lo_b[0] = 3; b.lo_b[1] = 2; b.lo_b[2] = 2;
    b.hi_b[0] = 17; b.hi_b[1] = 14; b.hi_b[2] = 10;
    b.op = BREP_MINK_OP_SHELL_CAVITY;
    check(leanqbe_brep_mink_check_bounds_monotone(&b) == 1ULL,
          "M5.4 bounds_monotone accepts SHELL_CAVITY clearance >= 2");

    b.lo_b[0] = 1; /* insufficient wall thickness < 2 */
    check(leanqbe_brep_mink_check_bounds_monotone(&b) == 0ULL,
          "M5.5 bounds_monotone rejects SHELL_CAVITY wall clearance < t");
}

/* ============================================================================
 * Part 2: NativeBRepProfilesCert (9 / 9 live verified x86-64 symbols)
 * ============================================================================ */
static void test_profiles_cert_x64(void) {
    printf("\n=== [2/3] NativeBRepProfilesCert (9 live verified x86-64 symbols) ===\n");

    /* 1. EntityArc2D exact equal-radius check: 3-4-5 circle centered at (1, 2), R = 5 */
    BrepX64Arc2DCert arc = { 1, 2, 6, 2, 4, 6, 1, 0 };
    check(leanqbe_brep_prof_check_arc2d_exact(&arc) == BREP_PROF_CERT_OK,
          "P1.1 arc2d_exact accepts exact 3-4-5 circular arc");
    arc.ex = 5; /* breaks equal radius */
    check(leanqbe_brep_prof_check_arc2d_exact(&arc) == BREP_PROF_CERT_FAIL,
          "P1.2 arc2d_exact rejects non-circular endpoint drift");

    /* 2. GroupLathe / GroupRevolve (r >= 0, z) half-plane profile bounds */
    BrepX64RevolveProfilePt prof[4] = { { 0, 0 }, { 5, 0 }, { 5, 10 }, { 0, 10 } };
    check(leanqbe_brep_prof_check_revolve_bounds(prof, 4ULL, 1LL) == BREP_PROF_CERT_OK,
          "P2.1 revolve_bounds accepts valid stepped cylinder/cap half-plane profile");
    BrepX64RevolveProfilePt prof_neg[3] = { { -1, 0 }, { 5, 0 }, { 5, 10 } };
    check(leanqbe_brep_prof_check_revolve_bounds(prof_neg, 3ULL, 0LL) == BREP_PROF_CERT_FAIL,
          "P2.2 revolve_bounds rejects axis-crossing r < 0");
    BrepX64RevolveProfilePt prof_axis[3] = { { 0, 0 }, { 0, 5 }, { 0, 10 } };
    check(leanqbe_brep_prof_check_revolve_bounds(prof_axis, 3ULL, 0LL) == BREP_PROF_CERT_FAIL,
          "P2.3 revolve_bounds rejects degenerate axis-only profile");

    /* 3. GroupMirror (det = -1) Householder reflection + 3-way restoration + helpers */
    BrepX64Basis3I64 eye = { { 1, 0, 0,  0, 1, 0,  0, 0, 1 } };
    check(leanqbe_brep_prof_basis3_bounded(&eye) == 1ULL,
          "P3.1 basis3_bounded accepts identity basis");
    check(leanqbe_brep_prof_basis3_det(&eye) == 1LL,
          "P3.2 basis3_det(I) == +1");

    /* Oblique Householder mirror across normal N=(1,1,1), ||N||^2=3, scale in_basis by 3:
     * in = 3*I, H_N(u) = (3*u - 2*(N.u)*N)/3 = (1,-2,-2), (-2,1,-2), (-2,-2,1) (det = -27)
     * Restored out = (raw.v, raw.u, raw.w) (det = +27) */
    BrepX64MirrorFrameCert mc;
    memset(&mc, 0, sizeof(mc));
    mc.nx = 1; mc.ny = 1; mc.nz = 1;
    mc.loop_reversed = 1;
    mc.in_basis  = (BrepX64Basis3I64){ { 3, 0, 0,   0, 3, 0,   0, 0, 3 } };
    mc.raw_basis = (BrepX64Basis3I64){ { 1, -2, -2,  -2, 1, -2,  -2, -2, 1 } };
    mc.out_basis = (BrepX64Basis3I64){ { -2, 1, -2,  1, -2, -2,  -2, -2, 1 } };
    check(leanqbe_brep_prof_basis3_det(&mc.in_basis) == 27LL &&
          leanqbe_brep_prof_basis3_det(&mc.raw_basis) == -27LL &&
          leanqbe_brep_prof_basis3_det(&mc.out_basis) == 27LL,
          "P3.3 exact oblique Householder dets (+27 -> -27 -> +27)");
    check(leanqbe_brep_prof_basis3_householder_ok(&mc) == 1ULL,
          "P3.4 basis3_householder_ok accepts oblique N=(1,1,1) reflection");
    check(leanqbe_brep_prof_basis3_restore_ok(&mc.raw_basis, &mc.out_basis) == 1ULL,
          "P3.5 basis3_restore_ok accepts (raw.v, raw.u, raw.w) UV swap restoration");
    check(leanqbe_brep_prof_check_mirror_det_flip(&mc) == BREP_PROF_CERT_OK,
          "P3.6 check_mirror_det_flip accepts oblique N=(1,1,1) det=-1 reflection + restore");

    /* Adversarial 1P-review P1-1 counterexample: N=(1,0,0), in=I, raw=diag(1,1,-1), out=I */
    BrepX64MirrorFrameCert fake;
    memset(&fake, 0, sizeof(fake));
    fake.nx = 1; fake.ny = 0; fake.nz = 0;
    fake.loop_reversed = 1;
    fake.in_basis  = eye;
    fake.raw_basis = (BrepX64Basis3I64){ { 1, 0, 0,  0, 1, 0,  0, 0, -1 } };
    fake.out_basis = eye;
    check(leanqbe_brep_prof_basis3_householder_ok(&fake) == 0ULL &&
          leanqbe_brep_prof_check_mirror_det_flip(&fake) == BREP_PROF_CERT_FAIL,
          "P3.7 [1P P1-1 regression] mirror_det_flip REJECTS wrong-axis raw=diag(1,1,-1) for N=(1,0,0)");

    /* 4. Dune 3D R02 Edge-Level TNP Lineage & Orientation-Flip Invariant Key Cmp */
    BrepX64EdgeLineageEntry e0 = { 1u, 10u, 20u, 0u, 0u, 1u, 0u, 1u };
    BrepX64EdgeLineageEntry e0_swap_flip = { 1u, 20u, 10u, 0u, 1u, 1u, 99u, 1u };
    BrepX64EdgeLineageEntry e1 = { 1u, 10u, 25u, 0u, 1u, 1u, 1u, 1u };
    BrepX64EdgeLineageEntry e2 = { 2u, 3u, 8u, 0u, 0u, 1u, 2u, 1u };

    check(leanqbe_brep_toponame_edge_key_cmp(&e0, &e0_swap_flip) == 1ULL,
          "P4.1 [1P P1-2 regression] edge_key_cmp treats swapped+flipped twin as EQUAL");
    check(leanqbe_brep_toponame_edge_key_cmp(&e0, &e1) == 0ULL &&
          leanqbe_brep_toponame_edge_key_cmp(&e1, &e0) == 2ULL,
          "P4.2 edge_key_cmp strict antisymmetric order (0=<, 2=>)");

    BrepX64EdgeLineageEntry good_tbl[3] = { e0, e1, e2 };
    check(leanqbe_brep_toponame_check_edge_lineage(good_tbl, 3ULL, 5ULL) == BREP_PROF_CERT_OK,
          "P4.3 check_edge_lineage accepts strictly sorted collision-free R02 table");

    /* Adversarial 1P-review P1-2 counterexample: twin {10,20,ori=0} & {20,10,ori=1} in same table */
    BrepX64EdgeLineageEntry twin_tbl[2] = { e0, e0_swap_flip };
    twin_tbl[1].edge_idx = 1u;
    check(leanqbe_brep_toponame_check_edge_lineage(twin_tbl, 2ULL, 5ULL) == BREP_PROF_CERT_FAIL,
          "P4.4 [1P P1-2 regression] check_edge_lineage REJECTS orientation-flipped twin duplicate");
}

/* ============================================================================
 * Part 3: NativeBRepBezierCert (5 / 5 live verified x86-64 symbols)
 * ============================================================================ */
static void test_bezier_cert_x64(void) {
    printf("\n=== [3/3] NativeBRepBezierCert (5 live verified x86-64 symbols) ===\n");

    /* 1. Rational cubic / bicubic Bezier control-net convex-hull box */
    BrepX64RatCtrlPt c4[4] = {
        { 0, 0, 0, 1 },
        { 2, 4, 0, 2 }, /* (1, 2, 0) */
        { 6, 4, 0, 2 }, /* (3, 2, 0) */
        { 4, 0, 0, 1 }
    };
    BrepX64BezierBox3 box = { 0, 4, 0, 2, 0, 1, 1, 0 };
    check(leanqbe_brep_bezier_check_ctrl_net_box(c4, 4ULL, &box) == BREP_BEZIER_OK,
          "B1.1 ctrl_net_box accepts rational cubic inside [0,4]x[0,2]x[0,1]");

    BrepX64BezierBox3 tight = { 0, 3, 0, 2, 0, 1, 1, 0 };
    check(leanqbe_brep_bezier_check_ctrl_net_box(c4, 4ULL, &tight) == BREP_BEZIER_FAIL,
          "B1.2 ctrl_net_box rejects control point outside AABB");

    /* 2. Exact midpoint de Casteljau: wx_sum = 0 + 3*2 + 3*6 + 4 = 28, wy_sum = 24, w_sum = 14 */
    BrepX64RatCtrlPt mid_ok = { 2, 12, 0, 1 }; /* wait: 28/14=2, 24/14=12/7 -> use w=7: (14,12,0,7) */
    mid_ok.wx = 14; mid_ok.wy = 12; mid_ok.wz = 0; mid_ok.w = 7;
    check(leanqbe_brep_bezier_check_de_casteljau_mid(c4, &mid_ok) == BREP_BEZIER_OK,
          "B2.1 de_casteljau_mid accepts exact rational midpoint (14/7, 12/7, 0)");

    BrepX64RatCtrlPt mid_bad = { 15, 12, 0, 7 };
    check(leanqbe_brep_bezier_check_de_casteljau_mid(c4, &mid_bad) == BREP_BEZIER_FAIL,
          "B2.2 de_casteljau_mid rejects off-curve midpoint");

    /* 3. Exact C0/G1 cubic Bezier join (like R05a 2-cubic involute flank!) */
    BrepX64RatCtrlPt seg_a[4] = {
        { 0, 0, 0, 1 }, { 1, 2, 0, 1 }, { 3, 4, 0, 1 }, { 5, 6, 0, 1 }
    };
    /* Outgoing tangent of seg_a at t=1 is (2, 2, 0); incoming of seg_b is (4, 4, 0) = 2*(2,2,0) */
    BrepX64RatCtrlPt seg_b[4] = {
        { 10, 12, 0, 2 }, { 9, 10, 0, 1 }, { 12, 11, 0, 1 }, { 15, 10, 0, 1 }
    };
    check(leanqbe_brep_bezier_check_c1_join(seg_a, seg_b) == BREP_BEZIER_OK,
          "B3.1 c1_join accepts exact rational C0 + positive G1 collinear join (w0=2)");

    BrepX64RatCtrlPt seg_b_kink[4] = {
        { 5, 6, 0, 1 }, { 7, 5, 0, 1 }, { 12, 11, 0, 1 }, { 15, 10, 0, 1 }
    };
    check(leanqbe_brep_bezier_check_c1_join(seg_a, seg_b_kink) == BREP_BEZIER_FAIL,
          "B3.2 c1_join rejects C0 kink with non-collinear tangents");

    /* 4. R08 hourglass lathe r = 0 pinch-singularity guard */
    BrepX64RatCtrlPt reg_prof[4] = {
        { 0, 0, 0, 1 }, { 4, 0, 3, 1 }, { 4, 0, 7, 1 }, { 0, 0, 10, 1 }
    };
    check(leanqbe_brep_lathe_check_pinch_guard(reg_prof, 4ULL) == BREP_LATHE_REGULAR,
          "B4.1 lathe_pinch_guard accepts regular profile with valid endpoint poles");

    BrepX64RatCtrlPt hourglass[5] = {
        { 6, 0, 0, 1 }, { 3, 0, 2, 1 }, { 0, 0, 5, 1 }, { 3, 0, 8, 1 }, { 6, 0, 10, 1 }
    };
    check(leanqbe_brep_lathe_check_pinch_guard(hourglass, 5ULL) == BREP_LATHE_PINCH_DETECTED,
          "B4.2 lathe_pinch_guard detects R08 interior r=0 hourglass waist (returns 2)");

    /* Adversarial 1P-review P1-1 regression: collapsed 2-point on-axis segment [r=0, r=0] */
    BrepX64RatCtrlPt collapsed_axis[2] = { { 0, 0, 0, 1 }, { 0, 0, 10, 1 } };
    check(leanqbe_brep_lathe_check_pinch_guard(collapsed_axis, 2ULL) == BREP_LATHE_INVALID,
          "B4.3 [1P P1-1 regression] lathe_pinch_guard REJECTS collapsed 2-pt on-axis segment");

    BrepX64RatCtrlPt cone_seg[2] = { { 0, 0, 0, 1 }, { 5, 0, 10, 1 } };
    check(leanqbe_brep_lathe_check_pinch_guard(cone_seg, 2ULL) == BREP_LATHE_REGULAR,
          "B4.4 lathe_pinch_guard accepts valid 2-pt cone segment (r0=0, r1=5)");

    /* 5. R03 fail-closed transcendental helix guard */
    check(leanqbe_brep_helix_check_rational_guard(1, 1, 1, 1) ==
              BREP_HELIX_FAIL_CLOSED_TRANSCENDENTAL,
          "B5.1 helix_rational_guard REJECTS constant-pitch transcendental helix (1,1,1,1)");
    check(leanqbe_brep_helix_check_rational_guard(1, 0, 1, 1) == BREP_HELIX_ALGEBRAIC_ADMISSIBLE &&
          leanqbe_brep_helix_check_rational_guard(0, 1, 1, 1) == BREP_HELIX_ALGEBRAIC_ADMISSIBLE &&
          leanqbe_brep_helix_check_rational_guard(1, 1, 0, 1) == BREP_HELIX_ALGEBRAIC_ADMISSIBLE &&
          leanqbe_brep_helix_check_rational_guard(1, 1, 1, 0) == BREP_HELIX_ALGEBRAIC_ADMISSIBLE,
          "B5.2 helix_rational_guard admits pure revolve, pure extrude, on-axis, and R05b rational twist");
}

int main(void) {
    printf("=== LeanQbe Phase-2 Superpowers Live Verified x86-64 Silicon Suite (19 Symbols) ===\n");
    test_minkowski_cert_x64();
    test_profiles_cert_x64();
    test_bezier_cert_x64();
    printf("\n========================================================================\n");
    printf("SUMMARY (19/19 Live Verified x86-64 Superpowers Cert Symbols): %d / %d PASS\n",
           g_pass, g_pass + g_fail);
    printf("========================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
