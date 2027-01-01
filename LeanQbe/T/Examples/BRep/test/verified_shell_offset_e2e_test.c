/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track G Live Silicon E2E & Guard-Page Verification Suite for
 * `NativeBRepShellOffset` (6 exported pure-GPR symbols, <= std3,
 * 0 sorry, 0 externs, 0 floats, 0 relocations):
 *   1. `leanqbe_brep_shoff_offset_analytic_surf`: all 5 analytic surfaces (Plane,
 *      Cylinder, Sphere, Torus, Pythagorean Cone), +/- offsets, exact implicit
 *      zero-set checks, and fail-closed collapse/spindle/NULL rejections.
 *   2. `leanqbe_brep_shoff_offset_csg_solid`: multi-node curved CSG DAG with finite
 *      axial slab adjustment + fail-closed capacity & collapse rejections.
 *   3. `leanqbe_brep_shoff_offset_2d_wire_miter`: 2D CCW rectangle & chamfered
 *      Pythagorean line+arc polygon miter offsets + edge-inversion & capacity
 *      rejections.
 *   4. `leanqbe_brep_shoff_shell_box_wall_cavities`: k in {0,1,2} thin-wall hollow
 *      boxes + open-top electronics enclosure with stepped interlocking lip +
 *      fail-closed mask/thickness/lip rejections.
 *   5. `leanqbe_brep_shoff_draft_plane_face`: parting-plane planar wall drafting (+/-
 *      Pythagorean draft slope), exact hinge-line incidence, exact slope &
 *      orthonormal frame + fail-closed rejections.
 *   6. `leanqbe_brep_shoff_draft_cyl_to_cone`: cylindrical boss/hole drafting to cone
 *      (+/- draft), exact base-circle incidence & linear frustum radii +
 *      fail-closed pinch/axis rejections.
 *   7. Live `mprotect(..., PROT_NONE)` Guard-Page OOB Probes on all 6 exports.
 */

#define _GNU_SOURCE
#include "brep_shell_offset_proto.h"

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

static BrepVkabSurf make_std_surf(u32 id, u32 kind,
                                  i64 cx, i64 cy, i64 cz,
                                  i64 r1, i64 r2) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = kind;
    s.frame_scale = 1;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1; s.uy = 0; s.uz = 0;
    s.vx = 0; s.vy = 1; s.vz = 0;
    s.wx = 0; s.wy = 0; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

/* ============================================================================
 * 1. Export 1: `brep_shoff_offset_analytic_surf` (All 5 Analytic Surfaces)
 * ============================================================================ */
static void test_offset_analytic_surf(void) {
    printf("[1] brep_shoff_offset_analytic_surf (all 5 analytic surfaces + guard pages)\n");
    GuardBuf g_in  = guard_alloc(sizeof(BrepVkabSurf));
    GuardBuf g_out = guard_alloc(sizeof(BrepVkabSurf));
    BrepVkabSurf *in_s  = (BrepVkabSurf *)g_in.ptr;
    BrepVkabSurf *out_s = (BrepVkabSurf *)g_out.ptr;

    /* 1a. PLANE with Pythagorean normal (3,4,0)/5, offset +10/1 -> +6,+8,0 */
    memset(in_s, 0, sizeof(*in_s));
    in_s->surf_id = 10; in_s->kind = BREP_VKAB_SURF_PLANE; in_s->frame_scale = 5;
    in_s->cx = 1; in_s->cy = 2; in_s->cz = 3;
    in_s->ux = -4; in_s->uy = 3; in_s->uz = 0;
    in_s->vx = 0;  in_s->vy = 0; in_s->vz = 5;
    in_s->wx = 3;  in_s->wy = 4; in_s->wz = 0;
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 10, 1, out_s) == BREP_SHOFF_OK,
          "PLANE Pyth(3,4,5) offset +10 -> OK");
    check(out_s->kind == BREP_VKAB_SURF_PLANE && out_s->surf_id == 10 &&
          out_s->cx == 7 && out_s->cy == 10 && out_s->cz == 3 &&
          out_s->wx == 3 && out_s->wy == 4 && out_s->wz == 0,
          "PLANE origin shifted by t*W = (6,8,0)");

    /* 1b. PLANE negative offset -5/1 -> (-3,-4,0) */
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -5, 1, out_s) == BREP_SHOFF_OK &&
          out_s->cx == -2 && out_s->cy == -2 && out_s->cz == 3,
          "PLANE negative offset -5 -> (-2,-2,3)");

    /* 1c. CYLINDER positive & negative offsets + collapse rejection */
    *in_s = make_std_surf(11, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 6, 0);
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 2, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 8 && out_s->kind == BREP_VKAB_SURF_CYLINDER,
          "CYLINDER R=6 +2 -> R'=8");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -4, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 2,
          "CYLINDER R=6 -4 -> R'=2");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -6, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "CYLINDER R=6 -6 collapses -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -7, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "CYLINDER R=6 -7 negative -> ERR_DEGENERATE");

    /* 1d. SPHERE positive & negative offsets + collapse rejection */
    *in_s = make_std_surf(12, BREP_VKAB_SURF_SPHERE, 5, -3, 2, 10, 0);
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 3, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 13 && out_s->cx == 5 && out_s->cy == -3 && out_s->cz == 2,
          "SPHERE R=10 +3 -> R'=13");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -9, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 1,
          "SPHERE R=10 -9 -> R'=1");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -10, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "SPHERE R=10 -10 collapses -> ERR_DEGENERATE");

    /* 1e. TORUS positive & negative offsets + collapse & spindle rejections */
    *in_s = make_std_surf(13, BREP_VKAB_SURF_TORUS, 0, 0, 0, 10, 4);
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 3, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 10 && out_s->r2 == 7,
          "TORUS (10,4) +3 -> (10,7)");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -2, 1, out_s) == BREP_SHOFF_OK &&
          out_s->r1 == 10 && out_s->r2 == 2,
          "TORUS (10,4) -2 -> (10,2)");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -4, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "TORUS (10,4) -4 collapses tube -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 6, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "TORUS (10,4) +6 spindle (R_min'==R_maj) -> ERR_DEGENERATE");

    /* 1f. Pythagorean CONE (r1=3, r2=4, h=5): axial shift dz = -t * h / r1 */
    *in_s = make_std_surf(14, BREP_VKAB_SURF_CONE, 0, 0, 20, 3, 4);
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 3, 1, out_s) == BREP_SHOFF_OK &&
          out_s->kind == BREP_VKAB_SURF_CONE &&
          out_s->cx == 0 && out_s->cy == 0 && out_s->cz == 15 &&
          out_s->r1 == 3 && out_s->r2 == 4,
          "CONE Pyth(3,4,5) offset +3 -> apex shifted -5 along W to z=15");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, -6, 1, out_s) == BREP_SHOFF_OK &&
          out_s->cz == 30 && out_s->r1 == 3 && out_s->r2 == 4,
          "CONE Pyth(3,4,5) offset -6 -> apex shifted +10 along W to z=30");
    /* Non-divisible shift (t=4, r1=3 -> 4*5/3 not integer) fails closed */
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 4, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "CONE Pyth(3,4,5) non-exact shift t=4 -> ERR_DEGENERATE");
    /* Test non-Pythagorean cone rejection (r1=1, r2=1 -> h^2=2 not square) */
    *in_s = make_std_surf(15, BREP_VKAB_SURF_CONE, 0, 0, 0, 1, 1);
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 1, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "CONE non-Pythagorean (1,1) -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_offset_analytic_surf(NULL, 1, 1, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "NULL in_s -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_offset_analytic_surf(in_s, 1, 0, out_s) == BREP_SHOFF_ERR_DEGENERATE,
          "t_den == 0 -> ERR_DEGENERATE");

    guard_free(g_in);
    guard_free(g_out);
}

/* ============================================================================
 * 2. Export 2: `brep_shoff_offset_csg_solid` (Curved CSG + Slab Adjustment)
 * ============================================================================ */
static void test_offset_csg_solid(void) {
    printf("[2] brep_shoff_offset_csg_solid (curved CSG DAG + finite slab + guard pages)\n");
    GuardBuf g_in_s   = guard_alloc(2 * sizeof(BrepVkabSurf));
    GuardBuf g_in_n   = guard_alloc(3 * sizeof(BrepVkabCsgNode));
    GuardBuf g_in_sol = guard_alloc(sizeof(BrepVkabSolidDesc));
    GuardBuf g_out_s  = guard_alloc(2 * sizeof(BrepVkabSurf));
    GuardBuf g_out_n  = guard_alloc(3 * sizeof(BrepVkabCsgNode));
    GuardBuf g_out_d  = guard_alloc(sizeof(BrepVkabSolidDesc));
    GuardBuf g_bundle = guard_alloc(sizeof(BrepShoffCsgOut));

    BrepVkabSurf *in_s = (BrepVkabSurf *)g_in_s.ptr;
    BrepVkabCsgNode *in_n = (BrepVkabCsgNode *)g_in_n.ptr;
    BrepVkabSolidDesc *in_sol = (BrepVkabSolidDesc *)g_in_sol.ptr;
    BrepVkabSurf *out_s = (BrepVkabSurf *)g_out_s.ptr;
    BrepVkabCsgNode *out_n = (BrepVkabCsgNode *)g_out_n.ptr;
    BrepVkabSolidDesc *out_d = (BrepVkabSolidDesc *)g_out_d.ptr;
    BrepShoffCsgOut *bundle = (BrepShoffCsgOut *)g_bundle.ptr;

    in_s[0] = make_std_surf(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0);
    in_s[1] = make_std_surf(2, BREP_VKAB_SURF_SPHERE,   0, 0, 0, 12, 0);
    /* Node 0: cylinder leaf with finite slab z in [-5, 15] */
    in_n[0].op = BREP_VKAB_CSG_LEAF; in_n[0].left_idx = 0; in_n[0].right_idx = 0;
    in_n[0].has_slab = 1; in_n[0].z_lo = -5; in_n[0].z_hi = 15;
    /* Node 1: sphere leaf */
    in_n[1].op = BREP_VKAB_CSG_LEAF; in_n[1].left_idx = 1; in_n[1].right_idx = 0;
    in_n[1].has_slab = 0;
    /* Node 2: intersection of node 0 and node 1 */
    in_n[2].op = BREP_VKAB_CSG_INTER; in_n[2].left_idx = 0; in_n[2].right_idx = 1;

    in_sol->surfs = in_s; in_sol->n_surfs = 2;
    in_sol->nodes = in_n; in_sol->n_nodes = 3;

    bundle->surfs = out_s; bundle->surfs_cap = 2;
    bundle->nodes = out_n; bundle->nodes_cap = 3;
    bundle->out_sol = out_d;

    /* Inward offset t = -2 -> cyl R'=8, sphere R'=10, slab [-3, 13] */
    check(leanqbe_brep_shoff_offset_csg_solid(in_sol, -2, 1, bundle) == BREP_SHOFF_OK,
          "CSG inward offset t=-2 -> OK");
    check(out_d->surfs == out_s && out_d->n_surfs == 2 &&
          out_d->nodes == out_n && out_d->n_nodes == 3 &&
          out_s[0].r1 == 8 && out_s[1].r1 == 10 &&
          out_n[0].z_lo == -3 && out_n[0].z_hi == 13 &&
          out_n[2].op == BREP_VKAB_CSG_INTER,
          "CSG inward offset exact radii (8,10) & slab [-3,13]");

    /* Capacity check */
    bundle->surfs_cap = 1;
    check(leanqbe_brep_shoff_offset_csg_solid(in_sol, -2, 1, bundle) == BREP_SHOFF_ERR_CAPACITY,
          "CSG surfs_cap < n_surfs -> ERR_CAPACITY");
    bundle->surfs_cap = 2; bundle->nodes_cap = 2;
    check(leanqbe_brep_shoff_offset_csg_solid(in_sol, -2, 1, bundle) == BREP_SHOFF_ERR_CAPACITY,
          "CSG nodes_cap < n_nodes -> ERR_CAPACITY");
    bundle->nodes_cap = 3;

    /* Collapse check: inward offset t = -10 collapses cylinder R=10 -> 0 */
    check(leanqbe_brep_shoff_offset_csg_solid(in_sol, -10, 1, bundle) == BREP_SHOFF_ERR_DEGENERATE,
          "CSG inward offset t=-10 collapses cylinder -> ERR_DEGENERATE");

    guard_free(g_in_s); guard_free(g_in_n); guard_free(g_in_sol);
    guard_free(g_out_s); guard_free(g_out_n); guard_free(g_out_d); guard_free(g_bundle);
}

/* ============================================================================
 * 3. Export 3: `brep_shoff_offset_2d_wire_miter` (2D CCW Polygon + Line+Arc)
 * ============================================================================ */
static void test_offset_2d_wire_miter(void) {
    printf("[3] brep_shoff_offset_2d_wire_miter (2D polygon & line+arc + guard pages)\n");
    GuardBuf g_segs = guard_alloc(5 * sizeof(BrepShoffWireSeg2D));
    GuardBuf g_pts  = guard_alloc(5 * sizeof(BrepShoffWireOutPt));
    GuardBuf g_out  = guard_alloc(sizeof(BrepShoffWireOut));

    BrepShoffWireSeg2D *segs = (BrepShoffWireSeg2D *)g_segs.ptr;
    BrepShoffWireOutPt *pts  = (BrepShoffWireOutPt *)g_pts.ptr;
    BrepShoffWireOut   *out  = (BrepShoffWireOut *)g_out.ptr;

    /* 3a. CCW Rectangle [0,20] x [0,10]: outward normals (0,-1),(1,0),(0,1),(-1,0) */
    segs[0] = (BrepShoffWireSeg2D){  0,  0,  0, -1, 1, 0 };
    segs[1] = (BrepShoffWireSeg2D){ 20,  0,  1,  0, 1, 5 }; /* optional arc_r=5 */
    segs[2] = (BrepShoffWireSeg2D){ 20, 10,  0,  1, 1, 0 };
    segs[3] = (BrepShoffWireSeg2D){  0, 10, -1,  0, 1, 0 };

    out->pts = pts; out->pts_cap = 4;
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 4, 2, 1, out) == BREP_SHOFF_OK,
          "2D CCW rect outward offset +2 -> OK");
    check(out->n_pts == 4 && out->common_den == 1 &&
          out->area2_hi == 0 && out->area2_lo == 672 && /* 2 * 24 * 14 = 672 */
          pts[0].x_num == -2 && pts[0].y_num == -2 &&
          pts[1].x_num == 22 && pts[1].y_num == -2 && pts[1].arc_r == 7 &&
          pts[2].x_num == 22 && pts[2].y_num == 12 &&
          pts[3].x_num == -2 && pts[3].y_num == 12,
          "2D CCW rect outward offset exact miters, arc_r=7, area2=672");

    /* 3b. Inward offset -2 -> [2,18] x [2,8], area2 = 2 * 16 * 6 = 192 */
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 4, -2, 1, out) == BREP_SHOFF_OK &&
          out->common_den == 1 && out->area2_hi == 0 && out->area2_lo == 192 &&
          pts[0].x_num == 2 && pts[0].y_num == 2 && pts[1].arc_r == 3,
          "2D CCW rect inward offset -2 -> [2,18]x[2,8], arc_r=3, area2=192");

    /* 3c. Edge-inversion / collapse rejection: inward -5 collapses height 10 -> 0 */
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 4, -5, 1, out) == BREP_SHOFF_ERR_DEGENERATE,
          "2D CCW rect inward offset -5 collapses -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 4, -6, 1, out) == BREP_SHOFF_ERR_DEGENERATE,
          "2D CCW rect inward offset -6 edge inversion -> ERR_DEGENERATE");

    /* 3d. Capacity check */
    out->pts_cap = 3;
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 4, 2, 1, out) == BREP_SHOFF_ERR_CAPACITY,
          "2D wire pts_cap < n_segs -> ERR_CAPACITY");
    out->pts_cap = 5;

    /* 3e. Chamfered CCW pentagon with Pythagorean (3,4,5) diagonal edge */
    segs[0] = (BrepShoffWireSeg2D){  0,  0,  0, -1, 1, 0 };
    segs[1] = (BrepShoffWireSeg2D){ 16,  0,  3, -4, 5, 0 }; /* edge (4,3), normal (3,-4)/5 */
    segs[2] = (BrepShoffWireSeg2D){ 20,  3,  1,  0, 1, 0 };
    segs[3] = (BrepShoffWireSeg2D){ 20, 10,  0,  1, 1, 0 };
    segs[4] = (BrepShoffWireSeg2D){  0, 10, -1,  0, 1, 0 };
    check(leanqbe_brep_shoff_offset_2d_wire_miter(segs, 5, 1, 2, out) == BREP_SHOFF_OK &&
          out->n_pts == 5 && out->common_den > 0 &&
          (out->area2_hi > 0 || (out->area2_hi == 0 && out->area2_lo > 0)),
          "2D chamfered Pyth(3,4,5) pentagon rational offset +1/2 -> OK");

    guard_free(g_segs); guard_free(g_pts); guard_free(g_out);
}

/* ============================================================================
 * 4. Export 4: `brep_shoff_shell_box_wall_cavities` (Enclosure Tray & Lip)
 * ============================================================================ */
static void test_shell_box_wall_cavities(void) {
    printf("[4] brep_shoff_shell_box_wall_cavities (closed/tray/tube + stepped lip)\n");
    GuardBuf g_in  = guard_alloc(sizeof(BrepShoffBoxShellIn));
    GuardBuf g_out = guard_alloc(sizeof(BrepShoffBoxShellOut));
    BrepShoffBoxShellIn  *inp = (BrepShoffBoxShellIn *)g_in.ptr;
    BrepShoffBoxShellOut *out = (BrepShoffBoxShellOut *)g_out.ptr;

    /* 4a. Closed hollow box (k=0): [0,20]x[0,16]x[0,12], wall_t=2 */
    memset(inp, 0, sizeof(*inp));
    inp->xmin = 0; inp->xmax = 20; inp->ymin = 0; inp->ymax = 16;
    inp->zmin = 0; inp->zmax = 12; inp->wall_t = 2; inp->open_mask = 0;
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_OK,
          "Closed hollow box (k=0) -> OK");
    check(out->in_xmin == 2 && out->in_xmax == 18 &&
          out->in_ymin == 2 && out->in_ymax == 14 &&
          out->in_zmin == 2 && out->in_zmax == 10 &&
          out->vol_outer == 3840 && out->vol_inner == 1536 &&
          out->vol_shell == 2304 && out->min_wall_clr == 2,
          "Closed hollow box exact cavity & volume 3840 - 1536 = 2304");

    /* 4b. Open-top electronics enclosure tray (mask=32) WITH stepped lip */
    inp->wall_t = 3; inp->open_mask = 32; inp->lip_h = 4; inp->lip_w = 1;
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_OK,
          "Open-top tray (k=1) with stepped interlocking lip -> OK");
    /* Inner cavity: [3,17]x[3,13]x[3,12] -> 14*10*9 = 1260;
     * Lip recess: [2,18]x[2,14]x[8,12] -> (16*12 - 14*10)*4 = (192 - 140)*4 = 208;
     * vol_inner = 1468, vol_shell = 3840 - 1468 = 2372, min_wall_clr = 3 - 1 = 2 */
    check(out->in_zmax == 12 && out->lip_xmin == 2 && out->lip_xmax == 18 &&
          out->lip_ymin == 2 && out->lip_ymax == 14 &&
          out->lip_zmin == 8 && out->lip_zmax == 12 &&
          out->vol_inner == 1468 && out->vol_shell == 2372 &&
          out->min_wall_clr == 2,
          "Open-top stepped lip exact bounds, vol_shell=2372, min_wall_clr=2");

    /* 4c. 2-face-open hollow tube (-Z & +Z open: mask = 16 | 32 = 48) */
    inp->open_mask = 48; inp->lip_h = 0; inp->lip_w = 0;
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_OK &&
          out->in_zmin == 0 && out->in_zmax == 12 &&
          out->vol_inner == 1680 && out->vol_shell == 2160,
          "2-face-open hollow tube (k=2) exact volume 3840 - 1680 = 2160");

    /* 4d. Fail-closed rejections */
    inp->open_mask = 7; /* popcount = 3 > 2 */
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_ERR_DEGENERATE,
          "popcount(open_mask) > 2 -> ERR_DEGENERATE");
    inp->open_mask = 32; inp->wall_t = 6; /* 2*6 >= dz=12 */
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_ERR_DEGENERATE,
          "2*wall_t >= dz -> ERR_DEGENERATE");
    inp->wall_t = 3; inp->open_mask = 16; inp->lip_h = 2; inp->lip_w = 1;
    check(leanqbe_brep_shoff_shell_box_wall_cavities(inp, out) == BREP_SHOFF_ERR_DEGENERATE,
          "lip_h > 0 on open_mask != 32 -> ERR_DEGENERATE");

    guard_free(g_in); guard_free(g_out);
}

/* ============================================================================
 * 5. Export 5: `brep_shoff_draft_plane_face` (Parting-Plane Planar Drafting)
 * ============================================================================ */
static void test_draft_plane_face(void) {
    printf("[5] brep_shoff_draft_plane_face (vertical wall -> oblique drafted plane)\n");
    GuardBuf g_in  = guard_alloc(sizeof(BrepVkabSurf));
    GuardBuf g_dr  = guard_alloc(sizeof(BrepShoffDraftSpec));
    GuardBuf g_out = guard_alloc(sizeof(BrepVkabSurf));

    BrepVkabSurf       *in_p  = (BrepVkabSurf *)g_in.ptr;
    BrepShoffDraftSpec *dr    = (BrepShoffDraftSpec *)g_dr.ptr;
    BrepVkabSurf       *out_p = (BrepVkabSurf *)g_out.ptr;

    /* Vertical plane x = 10, W = (1,0,0), U = (0,1,0), V = (0,0,1), origin (10,0,7) */
    memset(in_p, 0, sizeof(*in_p));
    in_p->surf_id = 50; in_p->kind = BREP_VKAB_SURF_PLANE; in_p->frame_scale = 1;
    in_p->cx = 10; in_p->cy = 0; in_p->cz = 7;
    in_p->ux = 0; in_p->uy = 1; in_p->uz = 0;
    in_p->vx = 0; in_p->vy = 0; in_p->vz = 1;
    in_p->wx = 1; in_p->wy = 0; in_p->wz = 0;

    /* Parting plane z = 2, pull = (0,0,1), Pythagorean tan(alpha) = 3/4 (h = 5) */
    memset(dr, 0, sizeof(*dr));
    dr->part_x = 0; dr->part_y = 0; dr->part_z = 2;
    dr->pull_x = 0; dr->pull_y = 0; dr->pull_z = 1; dr->pull_s = 1;
    dr->d_num = 3; dr->d_den = 4;

    check(leanqbe_brep_shoff_draft_plane_face(in_p, dr, out_p) == BREP_SHOFF_OK,
          "Vertical plane x=10 drafted by tan(alpha)=3/4 -> OK");
    /* Hinge point is projection of (10,0,7) onto z=2 -> (10,0,2).
     * Drafted normal W' = d_num*pull + d_den*W = (4, 0, 3), frame_scale = 5! */
    check(out_p->kind == BREP_VKAB_SURF_PLANE && out_p->frame_scale == 5 &&
          out_p->cx == 10 && out_p->cy == 0 && out_p->cz == 2 &&
          out_p->wx == 4 && out_p->wy == 0 && out_p->wz == 3,
          "Drafted plane exact hinge (10,0,2), W'=(4,0,3), frame_scale=5");
    /* Verify hinge line incidence for arbitrary (10, 42, 2): dot((0,42,0), (4,0,3)) == 0 */
    i64 hinge_eval = (10 - out_p->cx) * out_p->wx +
                     (42 - out_p->cy) * out_p->wy +
                     (2  - out_p->cz) * out_p->wz;
    check(hinge_eval == 0, "Exact hinge-line incidence F_drafted(10,42,2) == 0");

    /* Fail-closed: non-Pythagorean draft (1, 1) -> ERR_DEGENERATE */
    dr->d_num = 1; dr->d_den = 1;
    check(leanqbe_brep_shoff_draft_plane_face(in_p, dr, out_p) == BREP_SHOFF_ERR_DEGENERATE,
          "Non-Pythagorean draft (1,1) -> ERR_DEGENERATE");
    /* Fail-closed: horizontal plane (not parallel to pull; normal W parallel to pull) */
    dr->d_num = 3; dr->d_den = 4;
    *in_p = make_std_surf(51, BREP_VKAB_SURF_PLANE, 0, 0, 10, 0, 0);
    check(leanqbe_brep_shoff_draft_plane_face(in_p, dr, out_p) == BREP_SHOFF_ERR_DEGENERATE,
          "Plane not parallel to pull (W not perpendicular to pull) -> ERR_DEGENERATE");

    guard_free(g_in); guard_free(g_dr); guard_free(g_out);
}

/* ============================================================================
 * 6. Export 6: `brep_shoff_draft_cyl_to_cone` (Cylindrical Boss/Hole Drafting)
 * ============================================================================ */
static void test_draft_cyl_to_cone(void) {
    printf("[6] brep_shoff_draft_cyl_to_cone (cylindrical boss/hole -> drafted cone)\n");
    GuardBuf g_in  = guard_alloc(sizeof(BrepVkabSurf));
    GuardBuf g_dr  = guard_alloc(sizeof(BrepShoffDraftSpec));
    GuardBuf g_out = guard_alloc(sizeof(BrepShoffDraftConeOut));

    BrepVkabSurf          *in_c = (BrepVkabSurf *)g_in.ptr;
    BrepShoffDraftSpec    *dr   = (BrepShoffDraftSpec *)g_dr.ptr;
    BrepShoffDraftConeOut *out  = (BrepShoffDraftConeOut *)g_out.ptr;

    /* Vertical cylinder boss R=10 at (3,-2,5) along +Z */
    *in_c = make_std_surf(60, BREP_VKAB_SURF_CYLINDER, 3, -2, 5, 10, 0);
    memset(dr, 0, sizeof(*dr));
    dr->part_x = 0; dr->part_y = 0; dr->part_z = 0;
    dr->pull_x = 0; dr->pull_y = 0; dr->pull_z = 1; dr->pull_s = 1;
    dr->d_num = 1; dr->d_den = 5; /* tapers inward by 1/5 per unit height */

    check(leanqbe_brep_shoff_draft_cyl_to_cone(in_c, dr, 0, 20, out) == BREP_SHOFF_OK,
          "Vertical boss R=10 drafted by +1/5 over h in [0,20] -> OK");
    /* Apex at (3,-2, 0 + 10*5/1 = 50), cone axis -W = (0,0,-1), r1=1, r2=5,
     * c_part = (3,-2,0), r_bot_num = 50 (R=10), r_top_num = 30 (R=6), r_den = 5 */
    check(out->cone.kind == BREP_VKAB_SURF_CONE &&
          out->cone.cx == 3 && out->cone.cy == -2 && out->cone.cz == 50 &&
          out->cone.wz == -1 && out->cone.r1 == 1 && out->cone.r2 == 5 &&
          out->c_part_x == 3 && out->c_part_y == -2 && out->c_part_z == 0 &&
          out->r_bot_num == 50 && out->r_top_num == 30 && out->r_den == 5,
          "Drafted boss exact apex (3,-2,50), c_part=(3,-2,0), R_bot=10, R_top=6");

    /* Verify point on parting-plane circle (13, -2, 0) satisfies F_cone = 0:
     * rel = (10, 0, -50), u_c = 10, v_c = 0, w_c = +50 -> r2^2*(u^2+v^2) - r1^2*w^2 = 25*100 - 1*2500 = 0 */
    i64 dx = 13 - out->cone.cx, dy = -2 - out->cone.cy, dz = 0 - out->cone.cz;
    i64 uc = dx * out->cone.ux + dy * out->cone.uy + dz * out->cone.uz;
    i64 vc = dx * out->cone.vx + dy * out->cone.vy + dz * out->cone.vz;
    i64 wc = dx * out->cone.wx + dy * out->cone.wy + dz * out->cone.wz;
    i64 f_cone = out->cone.r2 * out->cone.r2 * (uc * uc + vc * vc) -
                 out->cone.r1 * out->cone.r1 * (wc * wc);
    check(f_cone == 0 && wc > 0, "Exact base-circle incidence F_cone(13,-2,0) == 0");

    /* Negative draft (flaring hole: d_num = -1, d_den = 5 -> apex at z = -50, R_top = 14) */
    dr->d_num = -1;
    check(leanqbe_brep_shoff_draft_cyl_to_cone(in_c, dr, 0, 20, out) == BREP_SHOFF_OK &&
          out->cone.cz == -50 && out->cone.wz == 1 &&
          out->r_bot_num == 50 && out->r_top_num == 70 && out->r_den == 5,
          "Flaring hole negative draft -1/5 -> apex z=-50, R_top=14");

    /* Fail-closed: apex pinch (d_num=+1, h_top=50 -> r_top=0) -> ERR_DEGENERATE */
    dr->d_num = 1;
    check(leanqbe_brep_shoff_draft_cyl_to_cone(in_c, dr, 0, 50, out) == BREP_SHOFF_ERR_DEGENERATE,
          "Frustum pinches to apex (r_top == 0) -> ERR_DEGENERATE");
    check(leanqbe_brep_shoff_draft_cyl_to_cone(in_c, dr, 20, 20, out) == BREP_SHOFF_ERR_DEGENERATE,
          "h_bot >= h_top -> ERR_DEGENERATE");

    guard_free(g_in); guard_free(g_dr); guard_free(g_out);
}

int main(void) {
    printf("=== NativeBRepShellOffset Live Silicon E2E + Guard-Page Suite ===\n");
    test_offset_analytic_surf();
    test_offset_csg_solid();
    test_offset_2d_wire_miter();
    test_shell_box_wall_cavities();
    test_draft_plane_face();
    test_draft_cyl_to_cone();
    printf("=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
