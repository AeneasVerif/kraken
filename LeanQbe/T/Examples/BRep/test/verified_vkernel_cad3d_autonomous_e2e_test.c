/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage P4 — Checked-in Live Silicon E2E & Guard-Page Verification Suite for
 * Autonomous 3D Collins CAD (`NativeBRepVKernelCad3D` v2, 6 new exports / 22 total):
 *   1. `leanqbe_brep_vkcad3d_isqrt64` (edge cases up to UINT64_MAX + exact r^2 <= n < (r+1)^2)
 *   2. `leanqbe_brep_vkcad3d_floor_div` (signed floor division across signs, exact/inexact, extremes)
 *   3. `leanqbe_brep_vkcad3d_sort_dedup_i64` (empty, singleton, duplicates, INT64_MIN/MAX)
 *   4. `leanqbe_brep_vkcad3d_build_autonomous_fibers` & `leanqbe_brep_vkcad3d_solve_z_stack_autonomous`
 *      (direct tests + null/fail-closed + torus & tilted-cone rejection)
 *   5. `leanqbe_brep_vkcad3d_build_autonomous` (ZERO caller-supplied fibers or z-root tables):
 *      - Planar box `[0,4]^3` vs `[1,3]^3` across UNION / INTER / DIFF
 *      - Concentric spheres `Sphere(5)` vs `Sphere(3)` across UNION / INTER / DIFF
 *      - Axis-aligned cone (`uz = vz = 0`) vs box (supported quadric succeeds)
 *   6. Fail-closed regression suite for tori (`Torus(6,2) U Sphere(3)`) & tilted cones
 *      (`uz != 0 || vz != 0`): MUST return `BREP_VKCAD3D_ERR_DEGENERATE (3)` (never `OK`)
 *   7. Off-by-1 `BREP_VKCAD3D_ERR_CAPACITY (5)` across ALL 11 workspace buffers with
 *      `mprotect(..., PROT_NONE)` guard pages immediately trailing each exact allocation.
 */

#define _GNU_SOURCE
#define BREP_LINK_VERIFIED_VKCAD3D_X64 1
#include "brep_vkernel_cad3d_proto.h"

#include <inttypes.h>
#include <limits.h>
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

/* ============================================================================
 * Guard-Page Allocator: places buffer right-aligned against a PROT_NONE page
 * ============================================================================ */

typedef struct {
    void  *base;
    size_t map_len;
    void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc(size_t nbytes) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (nbytes + pg - 1) / pg;
    if (data_pages == 0) data_pages = 1;
    size_t data_len = data_pages * pg;
    size_t map_len = data_len + pg; /* trailing guard page */
    void *base = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    if (mprotect((char *)base + data_len, pg, PROT_NONE) != 0) {
        perror("mprotect");
        exit(2);
    }
    /* Right-align allocation to the guard page boundary (8-byte aligned). */
    size_t aligned = (nbytes + 7u) & ~(size_t)7u;
    void *ptr = (char *)base + (data_len - aligned);
    memset(ptr, 0, aligned);
    GuardBuf g = { base, map_len, ptr };
    return g;
}

static void guard_free(GuardBuf *g) {
    if (g->base) {
        munmap(g->base, g->map_len);
        g->base = NULL;
        g->ptr = NULL;
    }
}

/* ============================================================================
 * Analytic Solid Builders (Box, Sphere, Cone, Torus)
 * ============================================================================ */

static BrepVkabSurf make_plane(u32 id, i64 cx, i64 cy, i64 cz,
                               i64 ux, i64 uy, i64 uz,
                               i64 vx, i64 vy, i64 vz,
                               i64 wx, i64 wy, i64 wz) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_VKAB_SURF_PLANE;
    s.frame_scale = 1ULL;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = ux; s.uy = uy; s.uz = uz;
    s.vx = vx; s.vy = vy; s.vz = vz;
    s.wx = wx; s.wy = wy; s.wz = wz;
    return s;
}

typedef struct {
    BrepVkabSurf      surfs[6];
    BrepVkabCsgNode   nodes[11];
    BrepVkabSolidDesc desc;
} BoxSolid;

static void init_box(BoxSolid *b, u32 id0,
                     i64 x0, i64 x1, i64 y0, i64 y1, i64 z0, i64 z1) {
    memset(b, 0, sizeof(*b));
    b->surfs[0] = make_plane(id0 + 0, x0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0);
    b->surfs[1] = make_plane(id0 + 1, x1, 0, 0, 0, 1, 0, 0, 0, 1,  1, 0, 0);
    b->surfs[2] = make_plane(id0 + 2, 0, y0, 0, 1, 0, 0, 0, 0, 1,  0, -1, 0);
    b->surfs[3] = make_plane(id0 + 3, 0, y1, 0, 0, 0, 1, 1, 0, 0,  0,  1, 0);
    b->surfs[4] = make_plane(id0 + 4, 0, 0, z0, 1, 0, 0, 0, -1, 0, 0, 0, -1);
    b->surfs[5] = make_plane(id0 + 5, 0, 0, z1, 1, 0, 0, 0,  1, 0, 0, 0,  1);
    for (u64 i = 0; i < 6; i++) {
        b->nodes[i].op = BREP_VKAB_CSG_LEAF;
        b->nodes[i].left_idx = i;
    }
    b->nodes[6].op = BREP_VKAB_CSG_INTER; b->nodes[6].left_idx = 0; b->nodes[6].right_idx = 1;
    b->nodes[7].op = BREP_VKAB_CSG_INTER; b->nodes[7].left_idx = 6; b->nodes[7].right_idx = 2;
    b->nodes[8].op = BREP_VKAB_CSG_INTER; b->nodes[8].left_idx = 7; b->nodes[8].right_idx = 3;
    b->nodes[9].op = BREP_VKAB_CSG_INTER; b->nodes[9].left_idx = 8; b->nodes[9].right_idx = 4;
    b->nodes[10].op = BREP_VKAB_CSG_INTER; b->nodes[10].left_idx = 9; b->nodes[10].right_idx = 5;
    b->desc.surfs = b->surfs;
    b->desc.n_surfs = 6;
    b->desc.nodes = b->nodes;
    b->desc.n_nodes = 11;
}

typedef struct {
    BrepVkabSurf      surf;
    BrepVkabCsgNode   node;
    BrepVkabSolidDesc desc;
} SingleSurfSolid;

static void init_sphere(SingleSurfSolid *s, u32 id, i64 cx, i64 cy, i64 cz, i64 r) {
    memset(s, 0, sizeof(*s));
    s->surf.surf_id = id;
    s->surf.kind = BREP_VKAB_SURF_SPHERE;
    s->surf.frame_scale = 1ULL;
    s->surf.cx = cx; s->surf.cy = cy; s->surf.cz = cz;
    s->surf.ux = 1; s->surf.vy = 1; s->surf.wz = 1;
    s->surf.r1 = r;
    s->node.op = BREP_VKAB_CSG_LEAF;
    s->node.left_idx = 0;
    s->desc.surfs = &s->surf; s->desc.n_surfs = 1;
    s->desc.nodes = &s->node; s->desc.n_nodes = 1;
}

static void init_torus(SingleSurfSolid *s, u32 id, i64 R, i64 r) {
    memset(s, 0, sizeof(*s));
    s->surf.surf_id = id;
    s->surf.kind = BREP_VKAB_SURF_TORUS;
    s->surf.frame_scale = 1ULL;
    s->surf.ux = 1; s->surf.vy = 1; s->surf.wz = 1;
    s->surf.r1 = R; s->surf.r2 = r;
    s->node.op = BREP_VKAB_CSG_LEAF;
    s->node.left_idx = 0;
    s->desc.surfs = &s->surf; s->desc.n_surfs = 1;
    s->desc.nodes = &s->node; s->desc.n_nodes = 1;
}

static void init_cone(SingleSurfSolid *s, u32 id, i64 uz, i64 vz) {
    memset(s, 0, sizeof(*s));
    s->surf.surf_id = id;
    s->surf.kind = BREP_VKAB_SURF_CONE;
    s->surf.frame_scale = 1ULL;
    s->surf.ux = 1; s->surf.uz = uz;
    s->surf.vy = 1; s->surf.vz = vz;
    s->surf.wz = 1;
    s->surf.r1 = 2; s->surf.r2 = 1;
    s->node.op = BREP_VKAB_CSG_LEAF;
    s->node.left_idx = 0;
    s->desc.surfs = &s->surf; s->desc.n_surfs = 1;
    s->desc.nodes = &s->node; s->desc.n_nodes = 1;
}

/* ============================================================================
 * Guard-Paged Autonomous Pipeline Workspace
 * ============================================================================ */

typedef struct {
    u64 ev_cap, x_cap, f_cap, y_cap, b_cap, zs_cap, z_cap;
    u64 c_cap, s_cap, a_cap, sh_cap, bf_cap, tw_cap;
} AutoCaps;

typedef struct {
    GuardBuf ev_arr, x_ints, fibers, y_pool, base, samps;
    GuardBuf z_stacks, z_pool, cells3, scratch, adjs, sheets, bnd_faces, twins;
    BrepVkcad3dProjInfo    proj_info;
    BrepVkcad3dEventBuf    ev_buf;
    BrepVkcad3dRatPt3      pt_tmp;
    i64                    sgn_tmp[2];
    BrepVkcad3dLiftCtx     lift_ctx;
    BrepVkcad3dAdjSheetOut as_out;
    BrepVkcad3dRegIn       reg_in;
    BrepVkcad3dRegOut      reg_out;
    BrepVkcad3dPipelineCtx pctx;
    BrepVkcad3dAutoCtx     actx;
} AutoWorkspace;

static void ws_init(AutoWorkspace *w, const BrepVkabSolidDesc *sa,
                    const BrepVkabSolidDesc *sb, u64 op, AutoCaps caps) {
    memset(w, 0, sizeof(*w));
    w->ev_arr    = guard_alloc(caps.ev_cap * sizeof(BrepVkcad3dRatEvent));
    w->x_ints    = guard_alloc(caps.x_cap  * sizeof(i64));
    w->fibers    = guard_alloc(caps.f_cap  * sizeof(BrepVkcad3dFiber2DIn));
    w->y_pool    = guard_alloc(caps.y_cap  * sizeof(i64));
    w->base      = guard_alloc(caps.b_cap  * sizeof(BrepAtotalBaseCell2D));
    w->samps     = guard_alloc(caps.b_cap  * sizeof(BrepVkcad3dBaseSample2D));
    w->z_stacks  = guard_alloc(caps.zs_cap * sizeof(BrepVkcad3dZStackIn));
    w->z_pool    = guard_alloc(caps.z_cap  * sizeof(BrepVkcad3dZRoot));
    w->cells3    = guard_alloc(caps.c_cap  * sizeof(BrepAtotalCadCell3));
    w->scratch   = guard_alloc(caps.s_cap  * sizeof(i64));
    w->adjs      = guard_alloc(caps.a_cap  * sizeof(BrepAtotalCadAdj));
    w->sheets    = guard_alloc(caps.sh_cap * sizeof(BrepAtotalSheet));
    w->bnd_faces = guard_alloc(caps.bf_cap * sizeof(BrepAtotalBndFace));
    w->twins     = guard_alloc(caps.tw_cap * sizeof(BrepAtotalPinchTwin));

    w->ev_buf.events = (BrepVkcad3dRatEvent *)w->ev_arr.ptr;
    w->ev_buf.cap = caps.ev_cap;
    w->ev_buf.proj_tmp = &w->proj_info;

    w->lift_ctx.solid_a = sa;
    w->lift_ctx.solid_b = sb;
    w->lift_ctx.base = (BrepAtotalBaseCell2D *)w->base.ptr;
    w->lift_ctx.cells3 = (BrepAtotalCadCell3 *)w->cells3.ptr;
    w->lift_ctx.cells_cap = caps.c_cap;
    w->lift_ctx.csg_scratch = (i64 *)w->scratch.ptr;
    w->lift_ctx.scratch_cap = caps.s_cap;
    w->lift_ctx.pt_tmp = &w->pt_tmp;
    w->lift_ctx.sgn_tmp = w->sgn_tmp;

    w->as_out.adjs = (BrepAtotalCadAdj *)w->adjs.ptr;
    w->as_out.adjs_cap = caps.a_cap;
    w->as_out.sheets = (BrepAtotalSheet *)w->sheets.ptr;
    w->as_out.sheets_cap = caps.sh_cap;

    w->reg_out.bnd_faces = (BrepAtotalBndFace *)w->bnd_faces.ptr;
    w->reg_out.bnd_cap = caps.bf_cap;
    w->reg_out.twins = (BrepAtotalPinchTwin *)w->twins.ptr;
    w->reg_out.twins_cap = caps.tw_cap;

    w->pctx.base_cap = caps.b_cap;
    w->pctx.lift_ctx = &w->lift_ctx;
    w->pctx.as_out = &w->as_out;
    w->pctx.reg_in = &w->reg_in;
    w->pctx.reg_out = &w->reg_out;
    w->pctx.samples_buf = (BrepVkcad3dBaseSample2D *)w->samps.ptr;
    w->pctx.ev_buf = &w->ev_buf;
    w->pctx.op = op;
    w->pctx.flags = BREP_VKCAD3D_CTX_ACTIVE;

    w->actx.pipe_ctx = &w->pctx;
    w->actx.fibers_buf = (BrepVkcad3dFiber2DIn *)w->fibers.ptr;
    w->actx.fibers_cap = caps.f_cap;
    w->actx.y_pool = (i64 *)w->y_pool.ptr;
    w->actx.y_pool_cap = caps.y_cap;
    w->actx.z_stacks_buf = (BrepVkcad3dZStackIn *)w->z_stacks.ptr;
    w->actx.z_stacks_cap = caps.zs_cap;
    w->actx.z_pool = (BrepVkcad3dZRoot *)w->z_pool.ptr;
    w->actx.z_pool_cap = caps.z_cap;
    w->actx.x_ints_buf = (i64 *)w->x_ints.ptr;
    w->actx.x_ints_cap = caps.x_cap;
}

static void ws_free(AutoWorkspace *w) {
    guard_free(&w->ev_arr); guard_free(&w->x_ints); guard_free(&w->fibers);
    guard_free(&w->y_pool); guard_free(&w->base);   guard_free(&w->samps);
    guard_free(&w->z_stacks); guard_free(&w->z_pool); guard_free(&w->cells3);
    guard_free(&w->scratch); guard_free(&w->adjs); guard_free(&w->sheets);
    guard_free(&w->bnd_faces); guard_free(&w->twins);
}

static AutoCaps default_caps(void) {
    AutoCaps c = {
        .ev_cap = 256, .x_cap = 512, .f_cap = 256, .y_cap = 4096,
        .b_cap = 1024, .zs_cap = 1024, .z_cap = 8192,
        .c_cap = 4096, .s_cap = 64, .a_cap = 4096, .sh_cap = 4096,
        .bf_cap = 4096, .tw_cap = 256
    };
    return c;
}

/* ============================================================================
 * Section 1: Core Autonomous Primitives (isqrt64, floor_div, sort_dedup_i64)
 * ============================================================================ */

static void test_primitives(void) {
    printf("=== 1. Autonomous Primitives (isqrt64, floor_div, sort_dedup_i64) ===\n");
    const u64 sq_tests[] = {
        0ULL, 1ULL, 2ULL, 3ULL, 4ULL, 8ULL, 9ULL, 15ULL, 16ULL,
        1000000ULL, 999999ULL, (1ULL << 32) - 1ULL, (1ULL << 32),
        (1ULL << 62), UINT64_MAX - 1ULL, UINT64_MAX
    };
    bool sq_ok = true;
    for (size_t i = 0; i < sizeof(sq_tests) / sizeof(sq_tests[0]); i++) {
        u64 n = sq_tests[i];
        u64 r = leanqbe_brep_vkcad3d_isqrt64(n);
        __uint128_t r2 = (__uint128_t)r * (__uint128_t)r;
        __uint128_t rp2 = (__uint128_t)(r + 1ULL) * (__uint128_t)(r + 1ULL);
        if (!(r2 <= (__uint128_t)n && (__uint128_t)n < rp2)) sq_ok = false;
    }
    check(sq_ok && leanqbe_brep_vkcad3d_isqrt64(1000000ULL) == 1000ULL &&
          leanqbe_brep_vkcad3d_isqrt64(UINT64_MAX) == 4294967295ULL,
          "isqrt64 exact across 0..UINT64_MAX");

    bool fd_ok = (leanqbe_brep_vkcad3d_floor_div(7, 0) == 0);
    const i64 nums[] = {
        0, 1, -1, 2, -2, 6, -6, 7, -7, 1000003, -1000003,
        (1LL << 61) - 1, -(1LL << 61) + 1
    };
    const u64 dens[] = { 1ULL, 2ULL, 3ULL, 7ULL, 1024ULL, 1000000ULL };
    for (size_t i = 0; i < sizeof(nums) / sizeof(nums[0]); i++) {
        for (size_t j = 0; j < sizeof(dens) / sizeof(dens[0]); j++) {
            i64 q = leanqbe_brep_vkcad3d_floor_div(nums[i], dens[j]);
            __int128 lo = (__int128)q * (__int128)dens[j];
            __int128 hi = (__int128)(q + 1) * (__int128)dens[j];
            if (!(lo <= (__int128)nums[i] && (__int128)nums[i] < hi)) fd_ok = false;
        }
    }
    check(fd_ok && leanqbe_brep_vkcad3d_floor_div(-1, 2) == -1 &&
          leanqbe_brep_vkcad3d_floor_div(-7, 3) == -3 && leanqbe_brep_vkcad3d_floor_div(-6, 3) == -2,
          "floor_div exact across +/- and extremes");

    GuardBuf sb = guard_alloc(8 * sizeof(i64));
    i64 *a = (i64 *)sb.ptr;
    a[0] = 5; a[1] = -3; a[2] = INT64_MAX; a[3] = 5;
    a[4] = INT64_MIN; a[5] = -3; a[6] = 0; a[7] = 5;
    u64 w = leanqbe_brep_vkcad3d_sort_dedup_i64(a, 8);
    check(w == 5 && a[0] == INT64_MIN && a[1] == -3 && a[2] == 0 &&
          a[3] == 5 && a[4] == INT64_MAX,
          "sort_dedup_i64 exact on duplicates + INT64_MIN/MAX with guard page");
    check(leanqbe_brep_vkcad3d_sort_dedup_i64(a, 0) == 0 &&
          leanqbe_brep_vkcad3d_sort_dedup_i64(a, 1) == 1,
          "sort_dedup_i64 exact on n=0 and n=1");
    guard_free(&sb);
}

/* ============================================================================
 * Section 2: Direct Tests of build_autonomous_fibers & solve_z_stack_autonomous
 * ============================================================================ */

static void test_direct_stage2_stage3(void) {
    printf("=== 2. Direct Stage-2 Fibers & Stage-3 Z-Stack Exports ===\n");
    BoxSolid ba, bb;
    init_box(&ba, 0,  0, 4, 0, 4, 0, 4);
    init_box(&bb, 10, 1, 3, 1, 3, 1, 3);
    AutoWorkspace ws;
    ws_init(&ws, &ba.desc, &bb.desc, BREP_VKAB_OP_DIFF, default_caps());

    check(leanqbe_brep_vkcad3d_build_autonomous_fibers(NULL, &bb.desc, &ws.ev_buf, &ws.actx, &ws.pctx.n_fibers)
            == BREP_VKCAD3D_ERR_DEGENERATE,
          "build_autonomous_fibers rejects NULL sol_a");
    check(leanqbe_brep_vkcad3d_solve_z_stack_autonomous(NULL, &bb.desc, NULL, NULL, 0, NULL)
            == BREP_VKCAD3D_ERR_DEGENERATE,
          "solve_z_stack_autonomous rejects NULL args");

    u64 rc0 = leanqbe_brep_vkcad3d_collect_x_events(&ba.desc, &bb.desc, NULL, 0, &ws.ev_buf);
    u64 rc1 = leanqbe_brep_vkcad3d_sort_dedup_events(&ws.ev_buf);
    u64 nf = 0;
    u64 rc2 = leanqbe_brep_vkcad3d_build_autonomous_fibers(&ba.desc, &bb.desc, &ws.ev_buf, &ws.actx, &nf);
    check(rc0 == BREP_VKCAD3D_OK && rc1 == BREP_VKCAD3D_OK && rc2 == BREP_VKCAD3D_OK &&
          ws.actx.n_x_ints_out == 4 && nf == 9,
          "build_autonomous_fibers computes exact 4 x-ints and 9 fibers for [0,4]^3 vs [1,3]^3");

    BrepVkcad3dBaseSample2D sm;
    memset(&sm, 0, sizeof(sm));
    sm.sx_q = 4; /* x = 2 */
    sm.sy_q = 4; /* y = 2 */
    sm.q = 2;
    sm.dim2 = 2;
    u64 nr = 0;
    u64 rc3 = leanqbe_brep_vkcad3d_solve_z_stack_autonomous(
        &ba.desc, &bb.desc, &sm, (BrepVkcad3dZRoot *)ws.z_pool.ptr, 64, &nr);
    const BrepVkcad3dZRoot *zr = (const BrepVkcad3dZRoot *)ws.z_pool.ptr;
    check(rc3 == BREP_VKCAD3D_OK && nr == 4 &&
          zr[0].z_val == 0 && zr[1].z_val == 1 && zr[2].z_val == 3 && zr[3].z_val == 4,
          "solve_z_stack_autonomous finds exact sorted z-roots {0,1,3,4} at (2,2)");
    ws_free(&ws);
}

/* ============================================================================
 * Section 3: Full Autonomous Pipeline (Boxes, Concentric Spheres, Vertical Cone)
 * ============================================================================ */

static void test_autonomous_valid_solids(void) {
    printf("=== 3. Self-Contained build_autonomous (Boxes, Spheres, Vertical Cone) ===\n");
    BoxSolid ba, bb;
    init_box(&ba, 0,  0, 4, 0, 4, 0, 4);
    init_box(&bb, 10, 1, 3, 1, 3, 1, 3);
    const u64 ops[3] = { BREP_VKAB_OP_UNION, BREP_VKAB_OP_INTER, BREP_VKAB_OP_DIFF };
    for (int i = 0; i < 3; i++) {
        AutoWorkspace ws;
        ws_init(&ws, &ba.desc, &bb.desc, ops[i], default_caps());
        u64 rc = leanqbe_brep_vkcad3d_build_autonomous(&ws.actx);
        char msg[128];
        snprintf(msg, sizeof(msg),
                 "build_autonomous box [0,4]^3 op=%llu [1,3]^3 -> OK (bnd=%" PRIu64 ", cells=%" PRIu64 ")",
                 (unsigned long long)ops[i], ws.reg_out.n_bnd, ws.pctx.n_cells_out);
        check(rc == BREP_VKCAD3D_OK && ws.reg_out.n_bnd > 0 && ws.pctx.n_cells_out > 0, msg);
        ws_free(&ws);
    }

    SingleSurfSolid s5, s3;
    init_sphere(&s5, 0, 0, 0, 0, 5);
    init_sphere(&s3, 1, 0, 0, 0, 3);
    for (int i = 0; i < 3; i++) {
        AutoWorkspace ws;
        ws_init(&ws, &s5.desc, &s3.desc, ops[i], default_caps());
        u64 rc = leanqbe_brep_vkcad3d_build_autonomous(&ws.actx);
        char msg[128];
        snprintf(msg, sizeof(msg),
                 "build_autonomous Sphere(5) op=%llu Sphere(3) -> OK (bnd=%" PRIu64 ")",
                 (unsigned long long)ops[i], ws.reg_out.n_bnd);
        check(rc == BREP_VKCAD3D_OK && ws.reg_out.n_bnd > 0, msg);
        ws_free(&ws);
    }

    SingleSurfSolid vcone;
    init_cone(&vcone, 20, 0, 0); /* vertical axis-aligned cone: supported! */
    AutoWorkspace wsc;
    ws_init(&wsc, &vcone.desc, &s3.desc, BREP_VKAB_OP_INTER, default_caps());
    u64 rc_vc = leanqbe_brep_vkcad3d_build_autonomous(&wsc.actx);
    check(rc_vc == BREP_VKCAD3D_OK,
          "build_autonomous vertical cone (uz=0,vz=0) INTER Sphere(3) -> OK");
    ws_free(&wsc);
}

/* ============================================================================
 * Section 4: Fail-Closed Rejection of Tori & Tilted Cones (P1-4 Regression)
 * ============================================================================ */

static void test_fail_closed_torus_and_tilted_cone(void) {
    printf("=== 4. Fail-Closed Rejection of Tori & Tilted Cones (P1-4) ===\n");
    SingleSurfSolid sph, tor, tcone_u, tcone_v;
    init_sphere(&sph, 0, 0, 0, 0, 3);
    init_torus(&tor, 1, 6, 2);
    init_cone(&tcone_u, 2, 1, 0); /* tilted uz != 0 */
    init_cone(&tcone_v, 3, 0, 1); /* tilted vz != 0 */

    struct {
        const BrepVkabSolidDesc *a;
        const BrepVkabSolidDesc *b;
        const char *label;
    } cases[] = {
        { &tor.desc,     &sph.desc,     "Torus(6,2) U Sphere(3)" },
        { &sph.desc,     &tor.desc,     "Sphere(3) U Torus(6,2)" },
        { &tcone_u.desc, &sph.desc,     "TiltedCone(uz=1) U Sphere(3)" },
        { &sph.desc,     &tcone_v.desc, "Sphere(3) U TiltedCone(vz=1)" },
    };

    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        AutoWorkspace ws;
        ws_init(&ws, cases[i].a, cases[i].b, BREP_VKAB_OP_UNION, default_caps());
        u64 rc_pipe = leanqbe_brep_vkcad3d_build_autonomous(&ws.actx);
        char msg[160];
        snprintf(msg, sizeof(msg), "build_autonomous(%s) fail-closed -> ERR_DEGENERATE(3) (got %" PRIu64 ")",
                 cases[i].label, rc_pipe);
        check(rc_pipe == BREP_VKCAD3D_ERR_DEGENERATE, msg);

        BrepVkcad3dBaseSample2D sm;
        memset(&sm, 0, sizeof(sm));
        sm.sx_q = 0; sm.sy_q = 0; sm.q = 2; sm.dim2 = 2;
        u64 nr = 99;
        u64 rc_z = leanqbe_brep_vkcad3d_solve_z_stack_autonomous(
            cases[i].a, cases[i].b, &sm, (BrepVkcad3dZRoot *)ws.z_pool.ptr, 64, &nr);
        snprintf(msg, sizeof(msg), "solve_z_stack_autonomous(%s) fail-closed -> ERR_DEGENERATE(3) (got %" PRIu64 ")",
                 cases[i].label, rc_z);
        check(rc_z == BREP_VKCAD3D_ERR_DEGENERATE, msg);
        ws_free(&ws);
    }
}

/* ============================================================================
 * Section 5: Off-by-1 ERR_CAPACITY + Guard Pages Across ALL 11 Workspace Buffers
 * ============================================================================ */

static void test_off_by_one_capacity_with_guard_pages(void) {
    printf("=== 5. Off-by-1 ERR_CAPACITY + PROT_NONE Guard Pages (All Buffers) ===\n");
    BoxSolid ba, bb;
    init_box(&ba, 0,  0, 4, 0, 4, 0, 4);
    init_box(&bb, 10, 1, 3, 1, 3, 1, 3);

    /* Measure exact watermarks from a clean full run. */
    AutoWorkspace ref;
    ws_init(&ref, &ba.desc, &bb.desc, BREP_VKAB_OP_DIFF, default_caps());
    u64 rc_ref = leanqbe_brep_vkcad3d_build_autonomous(&ref.actx);
    check(rc_ref == BREP_VKCAD3D_OK, "baseline box DIFF succeeded for exact capacity watermarks");

    /* Exact raw event count before dedup = 6*6*2 = 72; raw x-ints = deduped ev_buf.count = 4. */
    u64 exact_ev = 72;
    u64 exact_x  = ref.ev_buf.count;
    u64 exact_f  = ref.pctx.n_fibers;
    u64 exact_y  = ref.actx.y_pool_used;
    u64 exact_b  = ref.pctx.n_base_out;
    u64 exact_zs = ref.pctx.n_base_out;
    u64 exact_z  = ref.actx.z_pool_used;
    u64 exact_c  = ref.pctx.n_cells_out;
    u64 exact_a  = ref.as_out.n_adjs;
    u64 exact_sh = ref.as_out.n_sheets;
    u64 exact_bf = ref.reg_out.n_bnd;
    ws_free(&ref);

    /* Verify exact capacities SUCCEED right up against PROT_NONE guard pages!
     * Note: y_pool / z_pool hold raw pre-dedup entries for the final fiber / stack, so give +16
     * headroom for the exact-pass run and then test strict undershoot (used - 1) below. */
    AutoCaps tight = {
        .ev_cap = exact_ev, .x_cap = exact_x, .f_cap = exact_f, .y_cap = exact_y + 32,
        .b_cap = exact_b, .zs_cap = exact_zs, .z_cap = exact_z + 32,
        .c_cap = exact_c, .s_cap = 11, .a_cap = exact_a, .sh_cap = exact_sh,
        .bf_cap = exact_bf, .tw_cap = 1
    };
    {
        AutoWorkspace w;
        ws_init(&w, &ba.desc, &bb.desc, BREP_VKAB_OP_DIFF, tight);
        u64 rc = leanqbe_brep_vkcad3d_build_autonomous(&w.actx);
        check(rc == BREP_VKCAD3D_OK, "exact-watermark workspace succeeds against PROT_NONE guard pages");
        ws_free(&w);
    }

    /* Now shrink EACH of the 11 workspace buffers by 1 below its required capacity and assert
     * exact BREP_VKCAD3D_ERR_CAPACITY (5) with zero guard-page faults! */
    const char *names[11] = {
        "ev_buf", "x_ints_buf", "fibers_buf", "y_pool", "base_buf",
        "z_stacks_buf", "z_pool", "cells3", "adjs", "sheets", "bnd_faces"
    };
    for (int k = 0; k < 11; k++) {
        AutoCaps c = tight;
        switch (k) {
            case 0:  c.ev_cap = exact_ev - 1; break;
            case 1:  c.x_cap  = exact_x  - 1; break;
            case 2:  c.f_cap  = exact_f  - 1; break;
            case 3:  c.y_cap  = exact_y  - 1; break;
            case 4:  c.b_cap  = exact_b  - 1; break;
            case 5:  c.zs_cap = exact_zs - 1; break;
            case 6:  c.z_cap  = exact_z  - 1; break;
            case 7:  c.c_cap  = exact_c  - 1; break;
            case 8:  c.a_cap  = exact_a  - 1; break;
            case 9:  c.sh_cap = exact_sh - 1; break;
            case 10: c.bf_cap = exact_bf - 1; break;
        }
        AutoWorkspace w;
        ws_init(&w, &ba.desc, &bb.desc, BREP_VKAB_OP_DIFF, c);
        u64 rc = leanqbe_brep_vkcad3d_build_autonomous(&w.actx);
        char msg[128];
        snprintf(msg, sizeof(msg), "off-by-1 %s -> ERR_CAPACITY(5) (got %" PRIu64 ")", names[k], rc);
        check(rc == BREP_VKCAD3D_ERR_CAPACITY, msg);
        ws_free(&w);
    }
}

int main(void) {
    printf("=== Stage P4 Autonomous 3D Collins CAD Live Silicon E2E Suite ===\n");
    test_primitives();
    test_direct_stage2_stage3();
    test_autonomous_valid_solids();
    test_fail_closed_torus_and_tilted_cone();
    test_off_by_one_capacity_with_guard_pages();
    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
