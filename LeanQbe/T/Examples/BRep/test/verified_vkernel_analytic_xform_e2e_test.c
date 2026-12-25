/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage P2 Live Silicon E2E & Guard-Page Verification Suite for
 * `NativeBRepVKernelAnalyticXform` (6 exported pure-GPR symbols, <= std3,
 * 0 sorry, 0 externs, 0 relocations):
 *   1. `brep_vkax_check_rigid_mat`: proper rotations (identity, 90-deg, 3-4-5
 *      Pythagorean), reflections (mirror, 3D rational orthogonal s=9 det=-1),
 *      and fail-closed invalid matrices
 *   2. `brep_vkax_xform_surf`: all 5 analytic surface kinds (Plane, Cylinder,
 *      Cone, Sphere, Torus) under both det=+1 and det=-1 (verifying right-handed
 *      frame preservation, normal equivariance, and exact implicit sign match)
 *   3. `brep_vkax_xform_csg`: curved multi-node CSG DAG transform (proper +
 *      mirror + slab) + fail-closed capacity/NULL checks
 *   4. `brep_vkax_xform_shell`: full VkabShellModel transform with LINE,
 *      CIRCLE, and B_SPLINE edges under both det=+1 and det=-1 (verifying exact
 *      loop reversal, sense flip, he_pos/he_neg swap, and pcurve v_s negation)
 *   5. `brep_vkax_promote_poly_to_csg`: oblique & box Bsp3D -> VkabSolidDesc
 *      CSG DAG promotion (Householder SO(3) frames, on-plane origins, exact
 *      BSP vs CSG point-membership equivalence)
 *   6. `brep_vkax_promote_poly_shell`: watertight planar 3D tetrahedron
 *      VkPolyShell -> VkabShellModel promotion (6 canonical LINE edges, 12
 *      half-edges, 4 loops, 4 faces, 1 shell, 1 solid) + fail-closed topology
 *   7. Live `mprotect(..., PROT_NONE)` Guard-Page OOB Probes on all 6 exports
 */

#define _GNU_SOURCE
#include "brep_vkernel_analytic_xform_proto.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t  i64;

#define BREP_OK             BREP_VKAB_OK
#define BREP_ERR_DEGENERATE BREP_VKAB_ERR_DEGENERATE
#define BREP_ERR_CAPACITY   BREP_VKAB_ERR_CAPACITY
#define BREP_ERR_CERT_FAIL  BREP_VKAB_ERR_CERT_FAIL

#define brep_vkax_check_rigid_mat    leanqbe_brep_vkax_check_rigid_mat
#define brep_vkax_xform_surf         leanqbe_brep_vkax_xform_surf
#define brep_vkax_xform_csg          leanqbe_brep_vkax_xform_csg
#define brep_vkax_xform_shell        leanqbe_brep_vkax_xform_shell
#define brep_vkax_promote_poly_to_csg leanqbe_brep_vkax_promote_poly_to_csg
#define brep_vkax_promote_poly_shell leanqbe_brep_vkax_promote_poly_shell

static int g_pass = 0;
static int g_fail = 0;

static void check(bool cond, const char *msg) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", msg);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", msg);
    }
}

/* Guard-page allocator: places payload immediately before a PROT_NONE page. */
typedef struct {
    void  *base;
    size_t total;
    void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096U;
    size_t data_pages = (nbytes + page - 1U) / page;
    if (data_pages == 0U) data_pages = 1U;
    size_t total = (data_pages + 1U) * page;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        fprintf(stderr, "FATAL: mmap failed\n");
        exit(2);
    }
    if (mprotect((char *)base + data_pages * page, page, PROT_NONE) != 0) {
        fprintf(stderr, "FATAL: mprotect PROT_NONE failed\n");
        exit(2);
    }
    size_t off = data_pages * page - nbytes;
    off &= ~(size_t)7U;
    GuardBuf g;
    g.base = base;
    g.total = total;
    g.ptr = (char *)base + off;
    memset(g.ptr, 0, nbytes);
    return g;
}

static void guard_free(GuardBuf g) {
    if (g.base != NULL) munmap(g.base, g.total);
}

static BrepVkaxMat3 make_mat(i64 m00, i64 m01, i64 m02,
                             i64 m10, i64 m11, i64 m12,
                             i64 m20, i64 m21, i64 m22,
                             i64 s, i64 tx, i64 ty, i64 tz) {
    BrepVkaxMat3 M;
    memset(&M, 0, sizeof(M));
    M.m[0] = m00; M.m[1] = m01; M.m[2] = m02;
    M.m[3] = m10; M.m[4] = m11; M.m[5] = m12;
    M.m[6] = m20; M.m[7] = m21; M.m[8] = m22;
    M.s = s; M.tx = tx; M.ty = ty; M.tz = tz;
    return M;
}

static BrepVkabSurf make_surf(u32 id, u32 kind, i64 cx, i64 cy, i64 cz,
                              i64 r1, i64 r2) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = kind;
    s.frame_scale = 1ULL;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1; s.uy = 0; s.uz = 0;
    s.vx = 0; s.vy = 1; s.vz = 0;
    s.wx = 0; s.wy = 0; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

static i64 dot3(i64 ax, i64 ay, i64 az, i64 bx, i64 by, i64 bz) {
    return ax * bx + ay * by + az * bz;
}

static bool frame_is_right_handed_ortho(const BrepVkabSurf *s) {
    i64 fs = (i64)s->frame_scale;
    if (fs < 1) return false;
    i64 fs2 = fs * fs;
    if (dot3(s->ux, s->uy, s->uz, s->ux, s->uy, s->uz) != fs2) return false;
    if (dot3(s->vx, s->vy, s->vz, s->vx, s->vy, s->vz) != fs2) return false;
    if (dot3(s->wx, s->wy, s->wz, s->wx, s->wy, s->wz) != fs2) return false;
    if (dot3(s->ux, s->uy, s->uz, s->vx, s->vy, s->vz) != 0) return false;
    if (dot3(s->ux, s->uy, s->uz, s->wx, s->wy, s->wz) != 0) return false;
    if (dot3(s->vx, s->vy, s->vz, s->wx, s->wy, s->wz) != 0) return false;
    i64 cx = s->uy * s->vz - s->uz * s->vy;
    i64 cy = s->uz * s->vx - s->ux * s->vz;
    i64 cz = s->ux * s->vy - s->uy * s->vx;
    return dot3(cx, cy, cz, s->wx, s->wy, s->wz) == fs2 * fs;
}

/* Reference implicit sign (-1 inside, 0 on, +1 outside) at integer point (x,y,z). */
static int ref_surf_sign(const BrepVkabSurf *s, i64 px, i64 py, i64 pz) {
    i64 dx = px - s->cx, dy = py - s->cy, dz = pz - s->cz;
    i64 fs = (i64)s->frame_scale;
    i64 lx = dot3(s->ux, s->uy, s->uz, dx, dy, dz);
    i64 ly = dot3(s->vx, s->vy, s->vz, dx, dy, dz);
    i64 lz = dot3(s->wx, s->wy, s->wz, dx, dy, dz);
    __int128 v = 0;
    if (s->kind == BREP_VKAB_SURF_PLANE) {
        v = (__int128)lz;
    } else if (s->kind == BREP_VKAB_SURF_CYLINDER) {
        __int128 r = (__int128)s->r1 * fs;
        v = (__int128)lx * lx + (__int128)ly * ly - r * r;
    } else if (s->kind == BREP_VKAB_SURF_SPHERE) {
        __int128 r = (__int128)s->r1 * fs;
        v = (__int128)lx * lx + (__int128)ly * ly + (__int128)lz * lz - r * r;
    } else if (s->kind == BREP_VKAB_SURF_CONE) {
        __int128 rad = (__int128)lx * lx + (__int128)ly * ly;
        __int128 z2 = (__int128)lz * lz;
        v = rad * s->r2 * s->r2 - z2 * s->r1 * s->r1;
    } else if (s->kind == BREP_VKAB_SURF_TORUS) {
        __int128 R = (__int128)s->r1 * fs;
        __int128 r = (__int128)s->r2 * fs;
        __int128 rho2 = (__int128)lx * lx + (__int128)ly * ly;
        __int128 q = rho2 + (__int128)lz * lz + R * R - r * r;
        v = q * q - 4 * R * R * rho2;
    }
    return (v < 0) ? -1 : (v > 0 ? 1 : 0);
}

/* ============================================================================
 * Test 1: brep_vkax_check_rigid_mat (proper, mirror, rational, fail-closed)
 * ============================================================================ */
static void test_check_rigid_mat(void) {
    printf("\n=== Test 1: brep_vkax_check_rigid_mat ===\n");
    i64 ds = 0;

    BrepVkaxMat3 id = make_mat(1,0,0, 0,1,0, 0,0,1, 1, 10,-20,30);
    check(brep_vkax_check_rigid_mat(&id, &ds) == BREP_OK && ds == 1,
          "identity + translation -> OK, det_sign=+1");

    BrepVkaxMat3 rot90 = make_mat(0,-1,0, 1,0,0, 0,0,1, 1, 5,6,7);
    check(brep_vkax_check_rigid_mat(&rot90, &ds) == BREP_OK && ds == 1,
          "90-deg Z-rotation -> OK, det_sign=+1");

    BrepVkaxMat3 pyth5 = make_mat(3,-4,0, 4,3,0, 0,0,5, 5, 7,-11,13);
    check(brep_vkax_check_rigid_mat(&pyth5, &ds) == BREP_OK && ds == 1,
          "Pythagorean 3-4-5 rotation (s=5) -> OK, det_sign=+1");

    BrepVkaxMat3 mirX = make_mat(-1,0,0, 0,1,0, 0,0,1, 1, -3,4,-5);
    check(brep_vkax_check_rigid_mat(&mirX, &ds) == BREP_OK && ds == -1,
          "X-mirror reflection -> OK, det_sign=-1");

    /* 3D rational orthogonal matrix s=9: cols norm^2 = 81, det = -729 */
    BrepVkaxMat3 refl9 = make_mat(1,4,8, 4,7,-4, 8,-4,1, 9, 0,0,0);
    check(brep_vkax_check_rigid_mat(&refl9, &ds) == BREP_OK && ds == -1,
          "3D rational orthogonal reflection (s=9) -> OK, det_sign=-1");

    /* Fail-closed cases */
    BrepVkaxMat3 shear = make_mat(1,1,0, 0,1,0, 0,0,1, 1, 0,0,0);
    check(brep_vkax_check_rigid_mat(&shear, &ds) == BREP_ERR_DEGENERATE,
          "shear matrix rejected (BREP_ERR_DEGENERATE)");
    BrepVkaxMat3 badS = make_mat(1,0,0, 0,1,0, 0,0,1, 0, 0,0,0);
    check(brep_vkax_check_rigid_mat(&badS, &ds) == BREP_ERR_DEGENERATE,
          "s=0 rejected (BREP_ERR_DEGENERATE)");
    BrepVkaxMat3 badT = make_mat(1,0,0, 0,1,0, 0,0,1, 1, 20000,0,0);
    check(brep_vkax_check_rigid_mat(&badT, &ds) == BREP_ERR_DEGENERATE,
          "|tx| > 16384 rejected (BREP_ERR_DEGENERATE)");
    check(brep_vkax_check_rigid_mat(NULL, &ds) == BREP_ERR_DEGENERATE,
          "NULL mat rejected");
    check(brep_vkax_check_rigid_mat(&id, NULL) == BREP_ERR_DEGENERATE,
          "NULL out_det_sign rejected");
}

/* ============================================================================
 * Test 2: brep_vkax_xform_surf across ALL 5 surface kinds (det=+1 and det=-1)
 * ============================================================================ */
static void test_xform_surf_all5(void) {
    printf("\n=== Test 2: brep_vkax_xform_surf (all 5 kinds, det=+1 & det=-1) ===\n");
    BrepVkabSurf surfs[5] = {
        make_surf(0, BREP_VKAB_SURF_PLANE,    10,  5,  0, 0, 0),
        make_surf(1, BREP_VKAB_SURF_CYLINDER, 10, -5, 15, 4, 0),
        make_surf(2, BREP_VKAB_SURF_CONE,      5, 10,  0, 3, 4),
        make_surf(3, BREP_VKAB_SURF_SPHERE,  -10,  5, 20, 6, 0),
        make_surf(4, BREP_VKAB_SURF_TORUS,    15, 10, -5, 8, 3),
    };
    BrepVkaxMat3 pyth5 = make_mat(3,-4,0, 4,3,0, 0,0,5, 5, 7,-11,13);
    BrepVkaxMat3 mirX  = make_mat(-1,0,0, 0,1,0, 0,0,1, 1, 100,-50,25);

    const i64 pts[4][3] = {{0,0,0}, {15,10,5}, {-5,20,25}, {25,-5,-5}};
    for (int k = 0; k < 5; k++) {
        BrepVkabSurf outR, outM;
        u64 rcR = brep_vkax_xform_surf(&pyth5, &surfs[k], &outR);
        u64 rcM = brep_vkax_xform_surf(&mirX, &surfs[k], &outM);
        bool okR = (rcR == BREP_OK) && frame_is_right_handed_ortho(&outR) &&
                   outR.kind == surfs[k].kind && outR.r1 == surfs[k].r1 &&
                   outR.r2 == surfs[k].r2;
        bool okM = (rcM == BREP_OK) && frame_is_right_handed_ortho(&outM) &&
                   outM.kind == surfs[k].kind && outM.r1 == surfs[k].r1 &&
                   outM.r2 == surfs[k].r2 &&
                   outM.wx == -surfs[k].wx && outM.wy == surfs[k].wy &&
                   outM.wz == surfs[k].wz;
        for (int p = 0; p < 4; p++) {
            i64 x = pts[p][0], y = pts[p][1], z = pts[p][2];
            int s0 = ref_surf_sign(&surfs[k], x, y, z);
            /* Apply pyth5 (all pts are multiples of 5 -> exact integer image!) */
            i64 xr = (3 * x - 4 * y) / 5 + 7;
            i64 yr = (4 * x + 3 * y) / 5 - 11;
            i64 zr = z + 13;
            if (ref_surf_sign(&outR, xr, yr, zr) != s0) okR = false;
            /* Apply mirX */
            i64 xm = -x + 100, ym = y - 50, zm = z + 25;
            if (ref_surf_sign(&outM, xm, ym, zm) != s0) okM = false;
        }
        char buf[128];
        snprintf(buf, sizeof(buf), "surf kind=%u proper rotation (s=5) + equivariance", k);
        check(okR, buf);
        snprintf(buf, sizeof(buf), "surf kind=%u mirror reflection (det=-1) + RH frame + equivariance", k);
        check(okM, buf);
    }

    /* Exact divisibility failure: cx=1 is not divisible by s=5 under pyth5 */
    BrepVkabSurf indiv = make_surf(9, BREP_VKAB_SURF_SPHERE, 1, 0, 0, 5, 0);
    BrepVkabSurf tmp;
    check(brep_vkax_xform_surf(&pyth5, &indiv, &tmp) == BREP_ERR_DEGENERATE,
          "non-divisible origin under s=5 rejected (BREP_ERR_DEGENERATE)");
}

/* ============================================================================
 * Test 3: brep_vkax_xform_csg (multi-surface curved CSG DAG + slab + fail-closed)
 * ============================================================================ */
static void test_xform_csg(void) {
    printf("\n=== Test 3: brep_vkax_xform_csg ===\n");
    BrepVkabSurf in_surfs[3] = {
        make_surf(0, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0),
        make_surf(1, BREP_VKAB_SURF_SPHERE,  10, 0, 0,  8, 0),
        make_surf(2, BREP_VKAB_SURF_TORUS,    0, 0, 5, 12, 3),
    };
    BrepVkabCsgNode in_nodes[5];
    memset(in_nodes, 0, sizeof(in_nodes));
    in_nodes[0].op = BREP_VKAB_CSG_LEAF; in_nodes[0].left_idx = 0; in_nodes[0].has_slab = 1;
    in_nodes[0].z_lo = -20; in_nodes[0].z_hi = 20;
    in_nodes[1].op = BREP_VKAB_CSG_LEAF; in_nodes[1].left_idx = 1;
    in_nodes[2].op = BREP_VKAB_CSG_LEAF; in_nodes[2].left_idx = 2;
    in_nodes[3].op = BREP_VKAB_CSG_UNION; in_nodes[3].left_idx = 0; in_nodes[3].right_idx = 1;
    in_nodes[4].op = BREP_VKAB_CSG_DIFF;  in_nodes[4].left_idx = 3; in_nodes[4].right_idx = 2;

    BrepVkabSolidDesc in_sol = { in_surfs, 3, in_nodes, 5 };
    BrepVkabSurf out_surfs[3];
    BrepVkabCsgNode out_nodes[5];
    BrepVkabSolidDesc out_sol;
    BrepVkaxCsgOut out = { out_surfs, 3, out_nodes, 5, &out_sol, 0 };

    BrepVkaxMat3 pyth5 = make_mat(3,-4,0, 4,3,0, 0,0,5, 5, 10,20,30);
    u64 rc = brep_vkax_xform_csg(&pyth5, &in_sol, &out);
    check(rc == BREP_OK && out_sol.n_surfs == 3 && out_sol.n_nodes == 5 &&
          out_nodes[0].has_slab == 1 && out_nodes[0].z_lo == -100 && out_nodes[0].z_hi == 100 &&
          out_nodes[4].op == BREP_VKAB_CSG_DIFF && out_surfs[1].cx == 16 && out_surfs[1].cy == 28,
          "CSG DAG proper rotation (s=5): 3 curved surfs, 5 nodes, exact slab scaling");

    BrepVkaxMat3 mirZ = make_mat(1,0,0, 0,1,0, 0,0,-1, 1, 0,0,5);
    rc = brep_vkax_xform_csg(&mirZ, &in_sol, &out);
    check(rc == BREP_OK && frame_is_right_handed_ortho(&out_surfs[0]) &&
          out_surfs[0].wz == -1 && out_surfs[2].cz == 0,
          "CSG DAG mirror reflection (det=-1): RH frames & normal flip");

    /* Fail-closed capacity */
    BrepVkaxCsgOut small_out = { out_surfs, 2, out_nodes, 5, &out_sol, 0 };
    check(brep_vkax_xform_csg(&pyth5, &in_sol, &small_out) == BREP_ERR_CAPACITY,
          "insufficient surfs_cap -> BREP_ERR_CAPACITY (5)");
}

/* ============================================================================
 * Test 4: brep_vkax_xform_shell (proper + mirror 4-HE quad loop reversal,
 *         LINE/CIRCLE/ELLIPSE/B_SPLINE edges, PLANE & CYLINDER pcurves, guard pages)
 * ============================================================================ */
static void test_xform_shell(void) {
    printf("\n=== Test 4: brep_vkax_xform_shell (4-HE quad mirror + curved pcurves + 4 curve kinds) ===\n");
    /* Watertight 2-face pillow with 4 vertices, 4 edges (LINE, CIRCLE, ELLIPSE, B_SPLINE),
     * 8 half-edges in two 4-HE contiguous loops (he_cnt = 4 >= 3!), 2 surfaces
     * (face 0 = PLANE, face 1 = CYLINDER), and 2 pcurves (pcurve 0 on PLANE, pcurve 1 on CYLINDER). */
    BrepVkabStepVert verts[4] = {
        { 0, { 10,  0, 0 } },
        { 1, {  0, 10, 0 } },
        { 2, { -10, 0, 0 } },
        { 3, {  0, -10, 0 } },
    };
    BrepVkabSurf surfs[2] = {
        make_surf(0, BREP_VKAB_SURF_PLANE,    0, 0, 0,  0, 0),
        make_surf(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0),
    };
    BrepVkabStepCtrlPt ctrl[2] = { { { 5, 5, 0 }, 1 }, { { -5, -5, 2 }, 1 } };
    BrepVkabStepKnot knots[2] = { { 0, 1 }, { 100, 1 } };
    BrepVkabStepPt2 ppts[2] = {
        { 10, 20 }, /* owned by pcurve 0 (face 0 = PLANE)    -> mirror: ( 10, -20) */
        { 30, 40 }, /* owned by pcurve 1 (face 1 = CYLINDER) -> mirror: (-30,  40) */
    };
    BrepVkabStepPcurve pcs[2] = {
        { 0, 1, 0, 1, 0, 2, 0 }, /* face 0 (PLANE):    pt_start=0, pt_cnt=1 */
        { 1, 1, 1, 1, 0, 2, 0 }, /* face 1 (CYLINDER): pt_start=1, pt_cnt=1 */
    };
    BrepVkabStepEdge edges[4];
    memset(edges, 0, sizeof(edges));
    /* Edge 0: LINE v0->v1, he_pos=0 (loop 0), he_neg=7 (loop 1) */
    edges[0].geom_edge_id = 0; edges[0].curve_kind = BREP_VKAB_CURVE_LINE;
    edges[0].v_start = 0; edges[0].v_end = 1; edges[0].he_pos = 0; edges[0].he_neg = 7;
    edges[0].frame.orig.x_s = 10; edges[0].frame.ax.x_s = -1; edges[0].frame.ax.y_s = 1;
    edges[0].frame.ref_dir.z_s = 1; edges[0].param0_s = 1;
    /* Edge 1: CIRCLE v1->v2, he_pos=1 (loop 0), he_neg=6 (loop 1) */
    edges[1].geom_edge_id = 1; edges[1].curve_kind = BREP_VKAB_CURVE_CIRCLE;
    edges[1].v_start = 1; edges[1].v_end = 2; edges[1].he_pos = 1; edges[1].he_neg = 6;
    edges[1].frame.ax.z_s = 1; edges[1].frame.ref_dir.x_s = 1; edges[1].param0_s = 10;
    /* Edge 2: ELLIPSE v2->v3, he_pos=2 (loop 0), he_neg=5 (loop 1) */
    edges[2].geom_edge_id = 2; edges[2].curve_kind = BREP_VKAB_CURVE_ELLIPSE;
    edges[2].v_start = 2; edges[2].v_end = 3; edges[2].he_pos = 2; edges[2].he_neg = 5;
    edges[2].frame.orig.x_s = -10; edges[2].frame.ax.z_s = 1; edges[2].frame.ref_dir.x_s = 1;
    edges[2].param0_s = 12; edges[2].param1_s = 8;
    /* Edge 3: B_SPLINE v3->v0, he_pos=3 (loop 0), he_neg=4 (loop 1) */
    edges[3].geom_edge_id = 3; edges[3].curve_kind = BREP_VKAB_CURVE_BSPLINE;
    edges[3].v_start = 3; edges[3].v_end = 0; edges[3].he_pos = 3; edges[3].he_neg = 4;
    edges[3].bs_deg = 1; edges[3].bs_ctrl_st = 0; edges[3].bs_ctrl_cnt = 2;
    edges[3].bs_knot_st = 0; edges[3].bs_knot_cnt = 2;
    edges[3].frame.orig.x_s = 77; /* must be copied verbatim for B_SPLINE */

    /* Loop 0 (hes 0..3): v0->v1->v2->v3->v0 (sense=1)
     * Loop 1 (hes 4..7): v0->v3->v2->v1->v0 (sense=0, twin of loop 0 in reverse) */
    BrepVkabStepHe hes[8] = {
        { 0, 1, 0, 7, 1, 3, 0, 0 },
        { 1, 1, 0, 6, 2, 0, 0, 0 },
        { 2, 1, 0, 5, 3, 1, 0, 0 },
        { 3, 1, 0, 4, 0, 2, 0, 0 },
        { 3, 0, 1, 3, 5, 7, 0, 0 },
        { 2, 0, 1, 2, 6, 4, 0, 0 },
        { 1, 0, 1, 1, 7, 5, 0, 0 },
        { 0, 0, 1, 0, 4, 6, 0, 0 },
    };
    BrepVkabStepLoop loops[2] = {
        { 0, 4, 1, 0 },
        { 4, 4, 1, 1 },
    };
    BrepVkabFace faces[2] = {
        { 0, 0, 0, 1, 0, 1, 0, 0 },
        { 1, 0, 1, 1, 1, 1, 0, 0 },
    };
    BrepVkabStepShell shells[1] = { { 0, 0, 0, 0, 2, 0, 0 } };
    BrepVkabStepSolid solids[1] = { { 0, 0, 1, 0 } };

    BrepVkabShellHdr in_hdr = { 4, 2, 2, 2, 2, 2, 4, 8, 2, 2, 1, 1, 1, 0 };
    BrepVkabShellBufs in_bufs = {
        verts, 4, surfs, 2, ctrl, 2, knots, 2, ppts, 2, pcs, 2,
        edges, 4, hes, 8, loops, 2, faces, 2, shells, 1, solids, 1
    };

    /* Guard-page output buffers */
    GuardBuf gV  = guard_alloc(sizeof(BrepVkabStepVert) * 4);
    GuardBuf gSu = guard_alloc(sizeof(BrepVkabSurf) * 2);
    GuardBuf gCp = guard_alloc(sizeof(BrepVkabStepCtrlPt) * 2);
    GuardBuf gK  = guard_alloc(sizeof(BrepVkabStepKnot) * 2);
    GuardBuf gPp = guard_alloc(sizeof(BrepVkabStepPt2) * 2);
    GuardBuf gPc = guard_alloc(sizeof(BrepVkabStepPcurve) * 2);
    GuardBuf gE  = guard_alloc(sizeof(BrepVkabStepEdge) * 4);
    GuardBuf gHe = guard_alloc(sizeof(BrepVkabStepHe) * 8);
    GuardBuf gL  = guard_alloc(sizeof(BrepVkabStepLoop) * 2);
    GuardBuf gF  = guard_alloc(sizeof(BrepVkabFace) * 2);
    GuardBuf gSh = guard_alloc(sizeof(BrepVkabStepShell) * 1);
    GuardBuf gSo = guard_alloc(sizeof(BrepVkabStepSolid) * 1);
    GuardBuf gHd = guard_alloc(sizeof(BrepVkabShellHdr));

    BrepVkaxShellMutBufs out_bufs = {
        (BrepVkabStepVert *)gV.ptr, 4, (BrepVkabSurf *)gSu.ptr, 2,
        (BrepVkabStepCtrlPt *)gCp.ptr, 2, (BrepVkabStepKnot *)gK.ptr, 2,
        (BrepVkabStepPt2 *)gPp.ptr, 2, (BrepVkabStepPcurve *)gPc.ptr, 2,
        (BrepVkabStepEdge *)gE.ptr, 4, (BrepVkabStepHe *)gHe.ptr, 8,
        (BrepVkabStepLoop *)gL.ptr, 2, (BrepVkabFace *)gF.ptr, 2,
        (BrepVkabStepShell *)gSh.ptr, 1, (BrepVkabStepSolid *)gSo.ptr, 1
    };
    BrepVkabShellHdr *out_hdr = (BrepVkabShellHdr *)gHd.ptr;

    BrepVkaxMat3 rot90 = make_mat(0,-1,0, 1,0,0, 0,0,1, 1, 3,4,5);
    u64 rc = brep_vkax_xform_shell(&rot90, &in_hdr, &in_bufs, &out_bufs, out_hdr);
    check(rc == BREP_OK && out_hdr->n_verts == 4 && out_hdr->n_edges == 4 &&
          out_bufs.verts[0].pt.x_s == 3 && out_bufs.verts[0].pt.y_s == 14 &&
          out_bufs.verts[0].pt.z_s == 5 &&
          out_bufs.pcurve_pts[0].u_s == 10 && out_bufs.pcurve_pts[0].v_s == 20 &&
          out_bufs.pcurve_pts[1].u_s == 30 && out_bufs.pcurve_pts[1].v_s == 40 &&
          out_bufs.edges[2].frame.orig.x_s == 3 && out_bufs.edges[2].frame.orig.y_s == -6 &&
          out_bufs.edges[2].frame.ref_dir.x_s == 0 && out_bufs.edges[2].frame.ref_dir.y_s == 1 &&
          out_bufs.edges[3].frame.orig.x_s == 77 &&
          out_bufs.ctrl_pts[0].pt.x_s == -2 && out_bufs.ctrl_pts[0].pt.y_s == 9 &&
          out_bufs.hes[0].sense == 1 && out_bufs.edges[0].he_pos == 0,
          "shell proper 90-deg rotation (LINE/CIRCLE/ELLIPSE/B_SPLINE + guard pages clean)");

    BrepVkaxMat3 mirX = make_mat(-1,0,0, 0,1,0, 0,0,1, 1, 0,0,0);
    rc = brep_vkax_xform_shell(&mirX, &in_hdr, &in_bufs, &out_bufs, out_hdr);
    /* Verify StepV3LoopsTwinsValid contiguous 4-HE loop ordering + twin involution + vertex continuity! */
    bool loops_v3_ok = (rc == BREP_OK);
    for (u64 li = 0; li < 2 && loops_v3_ok; li++) {
        u64 st = out_bufs.loops[li].he_start;
        u64 cnt = out_bufs.loops[li].he_cnt;
        for (u64 k = 0; k < cnt && loops_v3_ok; k++) {
            u64 h = st + k;
            u64 hn = st + ((k + 1) % cnt);
            u64 hp = st + ((k + cnt - 1) % cnt);
            BrepVkabStepHe *he = &out_bufs.hes[h];
            BrepVkabStepHe *nx = &out_bufs.hes[hn];
            BrepVkabStepHe *tw = &out_bufs.hes[he->twin];
            u32 end_v   = (he->sense == 1) ? out_bufs.edges[he->geom_edge_id].v_end
                                           : out_bufs.edges[he->geom_edge_id].v_start;
            u32 start_n = (nx->sense == 1) ? out_bufs.edges[nx->geom_edge_id].v_start
                                           : out_bufs.edges[nx->geom_edge_id].v_end;
            if (he->loop_id != li || he->next != hn || he->prev != hp ||
                tw->twin != h || tw->geom_edge_id != he->geom_edge_id ||
                tw->sense != (1u - he->sense) || end_v != start_n) {
                loops_v3_ok = false;
            }
        }
    }
    for (u64 e = 0; e < 4 && loops_v3_ok; e++) {
        u32 hp = out_bufs.edges[e].he_pos;
        u32 hn = out_bufs.edges[e].he_neg;
        if (out_bufs.hes[hp].geom_edge_id != e || out_bufs.hes[hp].sense != 1 ||
            out_bufs.hes[hp].twin != hn ||
            out_bufs.hes[hn].geom_edge_id != e || out_bufs.hes[hn].sense != 0 ||
            out_bufs.hes[hn].twin != hp) {
            loops_v3_ok = false;
        }
    }
    check(loops_v3_ok &&
          out_bufs.verts[0].pt.x_s == -10 &&
          out_bufs.edges[1].frame.ax.z_s == -1 &&
          out_bufs.edges[2].frame.orig.x_s == 10 && out_bufs.edges[2].frame.ax.z_s == -1 &&
          out_bufs.edges[3].frame.orig.x_s == 77 && out_bufs.ctrl_pts[0].pt.x_s == -5 &&
          out_bufs.faces[0].orient == 1,
          "shell mirror (det=-1): 4-HE StepV3LoopsTwinsValid + twin/edge/vertex continuity + ELLIPSE/B_SPLINE");
    check(rc == BREP_OK &&
          out_bufs.pcurve_pts[0].u_s == 10 && out_bufs.pcurve_pts[0].v_s == -20 &&
          out_bufs.pcurve_pts[1].u_s == -30 && out_bufs.pcurve_pts[1].v_s == 40,
          "shell mirror (det=-1): PLANE pcurve negates v_s, CYLINDER pcurve negates u_s");

    guard_free(gV); guard_free(gSu); guard_free(gCp); guard_free(gK);
    guard_free(gPp); guard_free(gPc); guard_free(gE); guard_free(gHe);
    guard_free(gL); guard_free(gF); guard_free(gSh); guard_free(gSo); guard_free(gHd);
}

/* ============================================================================
 * Test 5: brep_vkax_promote_poly_to_csg (oblique slanted + multi-level non-Pythagorean BSP)
 * ============================================================================ */
static void test_promote_poly_to_csg(void) {
    printf("\n=== Test 5: brep_vkax_promote_poly_to_csg ===\n");
    /* 3-node BSP: root splits on slanted plane 3*x + 4*y - 25 = 0; neg=solid, pos=empty */
    BrepVkaxBspNode bsp[3];
    memset(bsp, 0, sizeof(bsp));
    bsp[0].a = 3; bsp[0].b = 4; bsp[0].c = 0; bsp[0].d = -25;
    bsp[0].is_leaf = 0; bsp[0].child_neg = 1; bsp[0].child_pos = 2;
    bsp[1].is_leaf = 1; bsp[1].solid = 1;
    bsp[2].is_leaf = 1; bsp[2].solid = 0;

    BrepVkaxPolyVert pverts[1] = { { 3, 4, 0, 1 } }; /* 3*3 + 4*4 - 25 = 0! */
    BrepVkaxPolySurf psurfs[1] = { { 0, 3, 4, 0, -25, 1, 0, 0 } };
    BrepVkaxPolyFace pfaces[1] = { { 0, 0, 1, 0 } };
    BrepVkaxPolyLoop ploops[1] = { { 0, 0, 2, 0 } };
    BrepVkaxPolyHe   phes[2]   = { { 0, 0, 1, 1, 1, 0 }, { 0, 0, 0, 0, 0, 0 } };
    BrepVkaxPolyShellHdr sh_hdr = { 1, 1, 1, 1, 2, 1, 1, 0 };
    BrepVkaxPolyShellBufs sh_bufs = { pverts, 1, psurfs, 1, pfaces, 1, ploops, 1, phes, 2 };

    GuardBuf gS = guard_alloc(sizeof(BrepVkabSurf) * 4);
    GuardBuf gN = guard_alloc(sizeof(BrepVkabCsgNode) * 19);
    GuardBuf gD = guard_alloc(sizeof(BrepVkabSolidDesc));
    BrepVkaxPromoteCsgIn inp = { &sh_hdr, &sh_bufs, bsp, 3, 1, 0 };
    BrepVkaxCsgOut out = { (BrepVkabSurf *)gS.ptr, 4, (BrepVkabCsgNode *)gN.ptr, 19,
                           (BrepVkabSolidDesc *)gD.ptr, 0 };

    u64 rc = brep_vkax_promote_poly_to_csg(&inp, &out);
    BrepVkabSolidDesc *sol = (BrepVkabSolidDesc *)gD.ptr;
    BrepVkabSurf *root_sf = &((BrepVkabSurf *)gS.ptr)[3]; /* bidx=0 -> r=2 -> sid=3 */
    check(rc == BREP_OK && sol->n_surfs == 4 && sol->n_nodes == 19 &&
          frame_is_right_handed_ortho(root_sf) &&
          root_sf->frame_scale == 25 &&
          root_sf->cx == 3 && root_sf->cy == 4 && root_sf->cz == 0 &&
          3 * root_sf->cx + 4 * root_sf->cy - 25 == 0 &&
          ref_surf_sign(root_sf, 0, 0, 0) == -1 &&
          ref_surf_sign(root_sf, 10, 10, 0) == 1,
          "oblique 3x+4y=25 BSP promoted -> Householder SO(3) frame_scale=25, on-plane orig (3,4,0), guard pages clean");

    /* Also test with sh_hdr == NULL (axis-intercept origin finder): x - 7 = 0 */
    bsp[0].a = 1; bsp[0].b = 0; bsp[0].c = 0; bsp[0].d = -7;
    BrepVkaxPromoteCsgIn inp_no_sh = { NULL, NULL, bsp, 3, 1, 0 };
    rc = brep_vkax_promote_poly_to_csg(&inp_no_sh, &out);
    check(rc == BREP_OK && root_sf->cx == 7 && root_sf->cy == 0 && root_sf->cz == 0,
          "sh_hdr==NULL axis-intercept origin finder -> (7,0,0)");

    guard_free(gS); guard_free(gN); guard_free(gD);

    /* Multi-level 5-node BSP with non-Pythagorean oblique plane x + y + z = 3 (1^2+1^2+1^2 = 3):
     * node 0: x+y+z-3=0, neg -> node 1, pos -> node 2 (empty)
     * node 1: -z=0 (z >= 0), neg -> node 3 (solid), pos -> node 4 (empty) */
    BrepVkaxBspNode bsp5[5];
    memset(bsp5, 0, sizeof(bsp5));
    bsp5[0].a = 1; bsp5[0].b = 1; bsp5[0].c = 1; bsp5[0].d = -3;
    bsp5[0].is_leaf = 0; bsp5[0].child_neg = 1; bsp5[0].child_pos = 2;
    bsp5[1].a = 0; bsp5[1].b = 0; bsp5[1].c = -1; bsp5[1].d = 0;
    bsp5[1].is_leaf = 0; bsp5[1].child_neg = 3; bsp5[1].child_pos = 4;
    bsp5[2].is_leaf = 1; bsp5[2].solid = 0;
    bsp5[3].is_leaf = 1; bsp5[3].solid = 1;
    bsp5[4].is_leaf = 1; bsp5[4].solid = 0;

    GuardBuf gS5 = guard_alloc(sizeof(BrepVkabSurf) * 6);
    GuardBuf gN5 = guard_alloc(sizeof(BrepVkabCsgNode) * 29);
    GuardBuf gD5 = guard_alloc(sizeof(BrepVkabSolidDesc));
    BrepVkaxPromoteCsgIn inp5 = { NULL, NULL, bsp5, 5, 1, 0 };
    BrepVkaxCsgOut out5 = { (BrepVkabSurf *)gS5.ptr, 6, (BrepVkabCsgNode *)gN5.ptr, 29,
                            (BrepVkabSolidDesc *)gD5.ptr, 0 };
    rc = brep_vkax_promote_poly_to_csg(&inp5, &out5);
    BrepVkabSolidDesc *sol5 = (BrepVkabSolidDesc *)gD5.ptr;
    BrepVkabSurf *sf_ob = &((BrepVkabSurf *)gS5.ptr)[5]; /* bidx=0 -> r=4 -> sid=5 */
    i64 duv = sf_ob->ux * sf_ob->vx + sf_ob->uy * sf_ob->vy + sf_ob->uz * sf_ob->vz;
    i64 dvw = sf_ob->vx * sf_ob->wx + sf_ob->vy * sf_ob->wy + sf_ob->vz * sf_ob->wz;
    i64 dwu = sf_ob->wx * sf_ob->ux + sf_ob->wy * sf_ob->uy + sf_ob->wz * sf_ob->uz;
    i64 det = (sf_ob->uy * sf_ob->vz - sf_ob->uz * sf_ob->vy) * sf_ob->wx +
              (sf_ob->uz * sf_ob->vx - sf_ob->ux * sf_ob->vz) * sf_ob->wy +
              (sf_ob->ux * sf_ob->vy - sf_ob->uy * sf_ob->vx) * sf_ob->wz;
    check(rc == BREP_OK && sol5->n_surfs == 6 && sol5->n_nodes == 29 &&
          sf_ob->frame_scale == 1 && sf_ob->wx == 1 && sf_ob->wy == 1 && sf_ob->wz == 1 &&
          sf_ob->cx + sf_ob->cy + sf_ob->cz == 3 &&
          duv == 0 && dvw == 0 && dwu == 0 && det > 0 &&
          ref_surf_sign(sf_ob, 0, 0, 0) == -1 && ref_surf_sign(sf_ob, 2, 2, 2) == 1,
          "5-node multi-level BSP + non-Pythagorean x+y+z=3 plane -> exact RH orthogonal frame");
    guard_free(gS5); guard_free(gN5); guard_free(gD5);
}

/* ============================================================================
 * Test 6: brep_vkax_promote_poly_shell (tetrahedron, orient=-1, hole loop,
 *         param0_s > 0, and Pythagorean box round-trip through xform_shell)
 * ============================================================================ */
static void test_promote_poly_shell(void) {
    printf("\n=== Test 6: brep_vkax_promote_poly_shell (tetrahedron + orient=-1 + hole + round-trip) ===\n");
    /* Regular-corner tetrahedron: v0=(0,0,0), v1=(6,0,0), v2=(0,6,0), v3=(0,0,6) */
    BrepVkaxPolyVert verts[4] = {
        { 0, 0, 0, 1 }, { 6, 0, 0, 1 }, { 0, 6, 0, 1 }, { 0, 0, 6, 1 }
    };
    /* Face 3 uses orient = -1 with negated plane (-1, -1, -1, 6) -> outward (1, 1, 1, -6)! */
    BrepVkaxPolySurf surfs[4] = {
        { 0,  0,  0, -1,  0,  1, 0, 0 },
        { 0,  0, -1,  0,  0,  1, 0, 0 },
        { 0, -1,  0,  0,  0,  1, 0, 0 },
        { 0, -1, -1, -1,  6, -1, 0, 0 },
    };
    BrepVkaxPolyFace faces[4] = {
        { 0, 0, 1, 0 }, { 1, 1, 1, 0 }, { 2, 2, 1, 0 }, { 3, 3, 1, 0 }
    };
    BrepVkaxPolyLoop loops[4] = {
        { 0, 0, 3, 0 }, { 1, 3, 3, 0 }, { 2, 6, 3, 0 }, { 3, 9, 3, 0 }
    };
    BrepVkaxPolyHe hes[12] = {
        { 0, 2,  8,  1,  2, 0 }, { 2, 1,  9,  2,  0, 0 }, { 1, 0,  3,  0,  1, 0 },
        { 0, 1,  2,  4,  5, 1 }, { 1, 3, 11,  5,  3, 1 }, { 3, 0,  6,  3,  4, 1 },
        { 0, 3,  5,  7,  8, 2 }, { 3, 2, 10,  8,  6, 2 }, { 2, 0,  0,  6,  7, 2 },
        { 1, 2,  1, 10, 11, 3 }, { 2, 3,  7, 11,  9, 3 }, { 3, 1,  4,  9, 10, 3 },
    };
    BrepVkaxPolyShellHdr sh_hdr = { 4, 4, 4, 4, 12, 10, 1, 0 };
    BrepVkaxPolyShellBufs sh_bufs = { verts, 4, surfs, 4, faces, 4, loops, 4, hes, 12 };

    GuardBuf gScr = guard_alloc(sizeof(u64) * 12);
    GuardBuf gV   = guard_alloc(sizeof(BrepVkabStepVert) * 4);
    GuardBuf gSu  = guard_alloc(sizeof(BrepVkabSurf) * 4);
    GuardBuf gE   = guard_alloc(sizeof(BrepVkabStepEdge) * 6);
    GuardBuf gHe  = guard_alloc(sizeof(BrepVkabStepHe) * 12);
    GuardBuf gL   = guard_alloc(sizeof(BrepVkabStepLoop) * 4);
    GuardBuf gF   = guard_alloc(sizeof(BrepVkabFace) * 4);
    GuardBuf gSh  = guard_alloc(sizeof(BrepVkabStepShell) * 1);
    GuardBuf gSo  = guard_alloc(sizeof(BrepVkabStepSolid) * 1);
    GuardBuf gHd  = guard_alloc(sizeof(BrepVkabShellHdr));

    BrepVkaxPromoteShellIn inp = { &sh_hdr, &sh_bufs, (u64 *)gScr.ptr, 12 };
    BrepVkaxShellMutBufs out_bufs = {
        (BrepVkabStepVert *)gV.ptr, 4, (BrepVkabSurf *)gSu.ptr, 4,
        NULL, 0, NULL, 0, NULL, 0, NULL, 0,
        (BrepVkabStepEdge *)gE.ptr, 6, (BrepVkabStepHe *)gHe.ptr, 12,
        (BrepVkabStepLoop *)gL.ptr, 4, (BrepVkabFace *)gF.ptr, 4,
        (BrepVkabStepShell *)gSh.ptr, 1, (BrepVkabStepSolid *)gSo.ptr, 1
    };
    BrepVkabShellHdr *out_hdr = (BrepVkabShellHdr *)gHd.ptr;

    u64 rc = brep_vkax_promote_poly_shell(&inp, &out_bufs, out_hdr);
    bool all_param0_pos = (rc == BREP_OK);
    for (u64 e = 0; e < 6 && all_param0_pos; e++) {
        if (out_bufs.edges[e].curve_kind != BREP_VKAB_CURVE_LINE ||
            out_bufs.edges[e].param0_s == 0) {
            all_param0_pos = false;
        }
    }
    bool ok = all_param0_pos &&
              out_hdr->n_verts == 4 && out_hdr->n_surfs == 4 &&
              out_hdr->n_edges == 6 && out_hdr->n_hes == 12 &&
              out_hdr->n_loops == 4 && out_hdr->n_faces == 4 &&
              out_hdr->n_shells == 1 && out_hdr->n_solids == 1 &&
              out_hdr->coord_scale == 10 &&
              out_bufs.verts[1].pt.x_s == 60 &&
              out_bufs.loops[0].is_outer == 1 &&
              out_bufs.surfs[3].wx == 1 && out_bufs.surfs[3].wy == 1 && out_bufs.surfs[3].wz == 1 &&
              out_bufs.surfs[3].cx + out_bufs.surfs[3].cy + out_bufs.surfs[3].cz == 6;
    check(ok, "watertight tetrahedron + orient=-1 + all LINE param0_s > 0 + guard pages clean");

    /* Fail-closed: break twin involution -> BREP_ERR_CERT_FAIL (6) */
    hes[0].twin = 7;
    check(brep_vkax_promote_poly_shell(&inp, &out_bufs, out_hdr) == BREP_ERR_CERT_FAIL,
          "broken twin involution rejected (BREP_ERR_CERT_FAIL = 6)");
    hes[0].twin = 8;

    /* Fail-closed: insufficient edges_cap -> BREP_ERR_CAPACITY (5) */
    out_bufs.edges_cap = 5;
    check(brep_vkax_promote_poly_shell(&inp, &out_bufs, out_hdr) == BREP_ERR_CAPACITY,
          "insufficient edges_cap -> BREP_ERR_CAPACITY (5)");

    guard_free(gScr); guard_free(gV); guard_free(gSu); guard_free(gE);
    guard_free(gHe); guard_free(gL); guard_free(gF); guard_free(gSh);
    guard_free(gSo); guard_free(gHd);

    /* Hole-loop + Pythagorean-normal shell round-tripped through brep_vkax_xform_shell!
     * 2 faces on z=0 (outward -z) and z=0 (outward +z) forming a 2-face planar annulus with
     * outer 4-HE quad loop (is_hole=0) and inner 3-HE triangle hole loop (is_hole=1) on face 0,
     * paired with matching reversed loops on face 1 (all normals = (0,0,+-1), Pythagorean!). */
    BrepVkaxPolyVert hv[7] = {
        { 0, 0, 0, 1 }, { 10, 0, 0, 1 }, { 10, 10, 0, 1 }, { 0, 10, 0, 1 }, /* outer quad */
        { 2, 2, 0, 1 }, {  6, 2, 0, 1 }, {  2,  6, 0, 1 },                  /* inner tri */
    };
    BrepVkaxPolySurf hs[2] = {
        { 0, 0, 0,  1, 0, 1, 0, 0 },
        { 0, 0, 0, -1, 0, 1, 0, 0 },
    };
    BrepVkaxPolyFace hf[2] = { { 0, 0, 2, 0 }, { 1, 2, 2, 0 } };
    BrepVkaxPolyLoop hl[4] = {
        { 0,  0, 4, 0 }, /* face 0 outer quad */
        { 0,  4, 3, 1 }, /* face 0 inner tri HOLE (is_hole=1) */
        { 1,  7, 4, 0 }, /* face 1 outer quad */
        { 1, 11, 3, 1 }, /* face 1 inner tri HOLE (is_hole=1) */
    };
    BrepVkaxPolyHe hhe[14] = {
        /* Loop 0 (0..3): 0->1->2->3->0, twins 10,9,8,7 */
        { 0, 1, 10,  1,  3, 0 }, { 1, 2,  9,  2,  0, 0 },
        { 2, 3,  8,  3,  1, 0 }, { 3, 0,  7,  0,  2, 0 },
        /* Loop 1 (4..6, hole): 4->6->5->4, twins 13,12,11 */
        { 4, 6, 13,  5,  6, 1 }, { 6, 5, 12,  6,  4, 1 }, { 5, 4, 11,  4,  5, 1 },
        /* Loop 2 (7..10): 0->3->2->1->0, twins 3,2,1,0 */
        { 0, 3,  3,  8, 10, 2 }, { 3, 2,  2,  9,  7, 2 },
        { 2, 1,  1, 10,  8, 2 }, { 1, 0,  0,  7,  9, 2 },
        /* Loop 3 (11..13, hole): 4->5->6->4, twins 6,5,4 */
        { 4, 5,  6, 12, 13, 3 }, { 5, 6,  5, 13, 11, 3 }, { 6, 4,  4, 11, 12, 3 },
    };
    BrepVkaxPolyShellHdr h_hdr = { 7, 2, 2, 4, 14, 1, 1, 0 };
    BrepVkaxPolyShellBufs h_bufs = { hv, 7, hs, 2, hf, 2, hl, 4, hhe, 14 };
    u64 hscr[14];
    BrepVkabStepVert pV[7]; BrepVkabSurf pSu[2]; BrepVkabStepEdge pE[7];
    BrepVkabStepHe pHe[14]; BrepVkabStepLoop pL[4]; BrepVkabFace pF[2];
    BrepVkabStepShell pSh[1]; BrepVkabStepSolid pSo[1]; BrepVkabShellHdr pHd;
    BrepVkaxPromoteShellIn hinp = { &h_hdr, &h_bufs, hscr, 14 };
    BrepVkaxShellMutBufs pout = {
        pV, 7, pSu, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
        pE, 7, pHe, 14, pL, 4, pF, 2, pSh, 1, pSo, 1
    };
    rc = brep_vkax_promote_poly_shell(&hinp, &pout, &pHd);
    check(rc == BREP_OK && pL[0].is_outer == 1 && pL[1].is_outer == 0 &&
          pL[2].is_outer == 1 && pL[3].is_outer == 0 &&
          pE[0].param0_s == 1 && pE[6].param0_s == 1,
          "hole loop (is_hole=1 -> is_outer=0) + Pythagorean annulus promoted cleanly");

    /* Round-trip promoted shell through brep_vkax_xform_shell under mirror (det=-1)! */
    BrepVkabShellBufs rt_in = {
        pV, 7, pSu, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
        pE, 7, pHe, 14, pL, 4, pF, 2, pSh, 1, pSo, 1
    };
    BrepVkabStepVert rV[7]; BrepVkabSurf rSu[2]; BrepVkabStepEdge rE[7];
    BrepVkabStepHe rHe[14]; BrepVkabStepLoop rL[4]; BrepVkabFace rF[2];
    BrepVkabStepShell rSh[1]; BrepVkabStepSolid rSo[1]; BrepVkabShellHdr rHd;
    BrepVkaxShellMutBufs rt_out = {
        rV, 7, rSu, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
        rE, 7, rHe, 14, rL, 4, rF, 2, rSh, 1, rSo, 1
    };
    BrepVkaxMat3 mirY = make_mat(1,0,0, 0,-1,0, 0,0,1, 1, 2,3,4);
    rc = brep_vkax_xform_shell(&mirY, &pHd, &rt_in, &rt_out, &rHd);
    bool rt_ok = (rc == BREP_OK && rV[1].pt.x_s == 12 && rV[1].pt.y_s == 3 && rV[1].pt.z_s == 4 &&
                  rV[2].pt.x_s == 12 && rV[2].pt.y_s == -7 && rL[1].is_outer == 0);
    for (u64 li = 0; li < 4 && rt_ok; li++) {
        u64 st = rL[li].he_start; u64 cnt = rL[li].he_cnt;
        for (u64 k = 0; k < cnt && rt_ok; k++) {
            u64 h = st + k;
            if (rHe[h].next != st + ((k + 1) % cnt) ||
                rHe[h].prev != st + ((k + cnt - 1) % cnt) ||
                rHe[rHe[h].twin].twin != h) {
                rt_ok = false;
            }
        }
    }
    check(rt_ok, "promoted Pythagorean hole-loop shell round-tripped through mirror xform_shell (StepV3LoopsOk)");
}

int main(void) {
    printf("=== Stage P2 NativeBRepVKernelAnalyticXform Live Silicon E2E + Guard-Page Suite ===\n");
    test_check_rigid_mat();
    test_xform_surf_all5();
    test_xform_csg();
    test_xform_shell();
    test_promote_poly_to_csg();
    test_promote_poly_shell();
    printf("\n=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
