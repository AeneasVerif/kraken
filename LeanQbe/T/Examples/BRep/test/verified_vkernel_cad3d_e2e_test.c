/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Wave G4 — Flagship Zero-`brep_exact_core.c` Live Silicon E2E & Guard-Page
 * Verification Suite for `NativeBRepVKernelCad3D` (16 exported pure-GPR symbols,
 * <= std3, 0 sorry, 0 relocations):
 *   1. Exact 128-bit cross-multiplication, all 5 analytic surfaces, q in [1,4]
 *      rational evaluation & bottom-up CSG DAG classification
 *   2. Box-Sphere constructive 3D Collins CAD pipeline (`build_and_regularize`)
 *      across UNION / INTER / DIFF (Stages 1 -> 2 -> 3 -> 4)
 *   3. Steinmetz Cyl-Cyl & Viviani Sphere-Cyl Stage-1 projection + CAD build
 *   4. External Tangent Spheres (Requicha `cl(int(RawOp))` zero-measure kill)
 *   5. Cone-Cylinder & Pythagorean Torus-Sphere constructive 3D CAD
 *   6. Nested Cavity `BREP_WITH_VOIDS`, `d=3` Triple-Surface Vertex Star, &
 *      `2k`-Sheet (`k=2`) Non-Manifold Pinch Twin Involution
 *   7. Gap-4a Host-Glue #1: `check_convex_containment` (`B subset int(A)`)
 *   8. Gap-4a Host-Glue #2: `promote_poly_to_pbt` (`VkPolyShell+Bsp3D -> Pbt`)
 *   9. Gap-4a Host-Glue #3: `check_2d_loop_simple` (Line/Arc/Circle + holes)
 *  10. Live `mprotect(..., PROT_NONE)` Guard-Page OOB Probes + Fail-Closed Suite
 *      + Weak-Link Unlinked NULL Check
 */

#define _GNU_SOURCE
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

#if defined(BREP_EXPECT_WEAK_UNLINKED)
int main(void) {
    printf("=== Wave G4 NativeBRepVKernelCad3D Weak-Link Unlinked Check ===\n");
    check(leanqbe_brep_vkcad3d_cmp_mul128 == NULL, "weak cmp_mul128 == NULL");
    check(leanqbe_brep_vkcad3d_check_surf == NULL, "weak check_surf == NULL");
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q == NULL, "weak eval_surf_sign_q == NULL");
    check(leanqbe_brep_vkcad3d_classify_csg_q == NULL, "weak classify_csg_q == NULL");
    check(leanqbe_brep_vkcad3d_project_z_pair == NULL, "weak project_z_pair == NULL");
    check(leanqbe_brep_vkcad3d_collect_x_events == NULL, "weak collect_x_events == NULL");
    check(leanqbe_brep_vkcad3d_sort_dedup_events == NULL, "weak sort_dedup_events == NULL");
    check(leanqbe_brep_vkcad3d_build_base_2d == NULL, "weak build_base_2d == NULL");
    check(leanqbe_brep_vkcad3d_lift_one_stack == NULL, "weak lift_one_stack == NULL");
    check(leanqbe_brep_vkcad3d_build_adjs_and_sheets == NULL, "weak build_adjs_and_sheets == NULL");
    check(leanqbe_brep_vkcad3d_regularize_and_extract == NULL, "weak regularize_and_extract == NULL");
    check(leanqbe_brep_vkcad3d_verify_pinch_and_stars == NULL, "weak verify_pinch_and_stars == NULL");
    check(leanqbe_brep_vkcad3d_build_and_regularize == NULL, "weak build_and_regularize == NULL");
    check(leanqbe_brep_vkcad3d_check_convex_containment == NULL, "weak check_convex_containment == NULL");
    check(leanqbe_brep_vkcad3d_promote_poly_to_pbt == NULL, "weak promote_poly_to_pbt == NULL");
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple == NULL, "weak check_2d_loop_simple == NULL");
    printf("Weak-link summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#else

/* ============================================================================
 * Helpers: Analytic Surfaces, CSG Solids, & Guard-Page Allocator
 * ============================================================================ */

static BrepVkabSurf make_surf_id(u32 id, u32 kind, i64 cx, i64 cy, i64 cz,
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

/* Build an axis-aligned box [x0,x1] x [y0,y1] x [z0,z1] as a 6-plane CSG INTER DAG. */
typedef struct {
    BrepVkabSurf      surfs[6];
    BrepVkabCsgNode   nodes[11];
    BrepVkabSolidDesc desc;
} BoxSolid;

static void init_box_solid(BoxSolid *b, i64 x0, i64 x1, i64 y0, i64 y1, i64 z0, i64 z1) {
    memset(b, 0, sizeof(*b));
    /* Outward normals: +X at x1, -X at x0, +Y at y1, -Y at y0, +Z at z1, -Z at z0 */
    b->surfs[0] = make_plane(0, x1, 0, 0,  0, 1, 0,  0, 0, 1,  1, 0, 0);
    b->surfs[1] = make_plane(1, x0, 0, 0,  0, 0, 1,  0, 1, 0, -1, 0, 0);
    b->surfs[2] = make_plane(2, 0, y1, 0,  0, 0, 1,  1, 0, 0,  0, 1, 0);
    b->surfs[3] = make_plane(3, 0, y0, 0,  1, 0, 0,  0, 0, 1,  0,-1, 0);
    b->surfs[4] = make_plane(4, 0, 0, z1,  1, 0, 0,  0, 1, 0,  0, 0, 1);
    b->surfs[5] = make_plane(5, 0, 0, z0,  0, 1, 0,  1, 0, 0,  0, 0,-1);
    for (u64 i = 0; i < 6; i++) {
        b->nodes[i].op = BREP_VKAB_CSG_LEAF;
        b->nodes[i].left_idx = i;
    }
    b->nodes[6].op = BREP_VKAB_CSG_INTER; b->nodes[6].left_idx = 0; b->nodes[6].right_idx = 1;
    b->nodes[7].op = BREP_VKAB_CSG_INTER; b->nodes[7].left_idx = 2; b->nodes[7].right_idx = 3;
    b->nodes[8].op = BREP_VKAB_CSG_INTER; b->nodes[8].left_idx = 4; b->nodes[8].right_idx = 5;
    b->nodes[9].op = BREP_VKAB_CSG_INTER; b->nodes[9].left_idx = 6; b->nodes[9].right_idx = 7;
    b->nodes[10].op = BREP_VKAB_CSG_INTER; b->nodes[10].left_idx = 8; b->nodes[10].right_idx = 9;
    b->desc.surfs = b->surfs; b->desc.n_surfs = 6;
    b->desc.nodes = b->nodes; b->desc.n_nodes = 11;
}

typedef struct {
    BrepVkabSurf      surfs[1];
    BrepVkabCsgNode   nodes[1];
    BrepVkabSolidDesc desc;
} SingleSurfSolid;

static void init_sphere_solid(SingleSurfSolid *s, i64 cx, i64 cy, i64 cz, i64 r) {
    memset(s, 0, sizeof(*s));
    s->surfs[0] = make_surf_id(0, BREP_VKAB_SURF_SPHERE, cx, cy, cz, r, 0);
    s->nodes[0].op = BREP_VKAB_CSG_LEAF;
    s->nodes[0].left_idx = 0;
    s->desc.surfs = s->surfs; s->desc.n_surfs = 1;
    s->desc.nodes = s->nodes; s->desc.n_nodes = 1;
}

static void init_torus_solid(SingleSurfSolid *t, i64 cx, i64 cy, i64 cz, i64 R, i64 r) {
    memset(t, 0, sizeof(*t));
    t->surfs[0] = make_surf_id(0, BREP_VKAB_SURF_TORUS, cx, cy, cz, R, r);
    t->nodes[0].op = BREP_VKAB_CSG_LEAF;
    t->nodes[0].left_idx = 0;
    t->desc.surfs = t->surfs; t->desc.n_surfs = 1;
    t->desc.nodes = t->nodes; t->desc.n_nodes = 1;
}

static void init_cone_solid(SingleSurfSolid *c, i64 cx, i64 cy, i64 cz, i64 r1, i64 r2) {
    memset(c, 0, sizeof(*c));
    c->surfs[0] = make_surf_id(0, BREP_VKAB_SURF_CONE, cx, cy, cz, r1, r2);
    c->nodes[0].op = BREP_VKAB_CSG_LEAF;
    c->nodes[0].left_idx = 0;
    c->desc.surfs = c->surfs; c->desc.n_surfs = 1;
    c->desc.nodes = c->nodes; c->desc.n_nodes = 1;
}

/* Capped cylinder along axis W=(0,0,1) or X=(1,0,0): infinite cyl INTER z-planes. */
typedef struct {
    BrepVkabSurf      surfs[3];
    BrepVkabCsgNode   nodes[5];
    BrepVkabSolidDesc desc;
} CappedCylSolid;

static void init_cyl_z_solid(CappedCylSolid *c, i64 cx, i64 cy, i64 r, i64 z0, i64 z1) {
    memset(c, 0, sizeof(*c));
    c->surfs[0] = make_surf_id(0, BREP_VKAB_SURF_CYLINDER, cx, cy, 0, r, 0);
    c->surfs[1] = make_plane(1, 0, 0, z1,  1, 0, 0,  0, 1, 0,  0, 0, 1);
    c->surfs[2] = make_plane(2, 0, 0, z0,  0, 1, 0,  1, 0, 0,  0, 0,-1);
    for (u64 i = 0; i < 3; i++) { c->nodes[i].op = BREP_VKAB_CSG_LEAF; c->nodes[i].left_idx = i; }
    c->nodes[3].op = BREP_VKAB_CSG_INTER; c->nodes[3].left_idx = 0; c->nodes[3].right_idx = 1;
    c->nodes[4].op = BREP_VKAB_CSG_INTER; c->nodes[4].left_idx = 3; c->nodes[4].right_idx = 2;
    c->desc.surfs = c->surfs; c->desc.n_surfs = 3;
    c->desc.nodes = c->nodes; c->desc.n_nodes = 5;
}

static void init_cyl_x_solid(CappedCylSolid *c, i64 cy, i64 cz, i64 r, i64 x0, i64 x1) {
    memset(c, 0, sizeof(*c));
    c->surfs[0] = make_plane(0, 0, cy, cz,  0, 1, 0,  0, 0, 1,  1, 0, 0);
    c->surfs[0].kind = BREP_VKAB_SURF_CYLINDER;
    c->surfs[0].r1 = r;
    c->surfs[1] = make_plane(1, x1, 0, 0,  0, 1, 0,  0, 0, 1,  1, 0, 0);
    c->surfs[2] = make_plane(2, x0, 0, 0,  0, 0, 1,  0, 1, 0, -1, 0, 0);
    for (u64 i = 0; i < 3; i++) { c->nodes[i].op = BREP_VKAB_CSG_LEAF; c->nodes[i].left_idx = i; }
    c->nodes[3].op = BREP_VKAB_CSG_INTER; c->nodes[3].left_idx = 0; c->nodes[3].right_idx = 1;
    c->nodes[4].op = BREP_VKAB_CSG_INTER; c->nodes[4].left_idx = 3; c->nodes[4].right_idx = 2;
    c->desc.surfs = c->surfs; c->desc.n_surfs = 3;
    c->desc.nodes = c->nodes; c->desc.n_nodes = 5;
}

/* Guard-page right-aligned allocation: reading/writing 1 byte past `nbytes` SIGSEGVs! */
typedef struct {
    void  *base;
    size_t map_len;
    void  *ptr;
} GuardAlloc;

static GuardAlloc guard_alloc(size_t nbytes, size_t align) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (nbytes + ps - 1u) / ps;
    if (data_pages == 0u) data_pages = 1u;
    size_t map_len = (data_pages + 1u) * ps;
    void *base = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect((char *)base + data_pages * ps, ps, PROT_NONE) != 0) {
        perror("mprotect"); exit(2);
    }
    size_t off = (data_pages * ps - nbytes) & ~(align - 1u);
    GuardAlloc g = { base, map_len, (char *)base + off };
    return g;
}

static void guard_free(GuardAlloc g) {
    munmap(g.base, g.map_len);
}

/* ============================================================================
 * Benchmark 1: 128-bit Compare, All 5 Surfaces, Rational q in [1,4], CSG DAG
 * ============================================================================ */

static void test_bench1_core_and_csg(void) {
    printf("[1] Core 128-bit arithmetic, all 5 analytic surfaces, & CSG DAG (q in [1,4])\n");
    check(leanqbe_brep_vkcad3d_cmp_mul128(3000000000LL, 3000000000LL,
                                          2999999999LL, 3000000001LL) == 1,
          "cmp_mul128(3e9*3e9 > (3e9-1)*(3e9+1)) == +1");
    check(leanqbe_brep_vkcad3d_cmp_mul128(-3000000000LL, 3000000000LL,
                                          -3000000000LL, 3000000000LL) == 0,
          "cmp_mul128 exact negative tie == 0");
    check(leanqbe_brep_vkcad3d_cmp_mul128(INT64_MAX, 2LL, INT64_MAX, 3LL) == -1,
          "cmp_mul128(INT64_MAX*2 < INT64_MAX*3) == -1");
    check(leanqbe_brep_vkcad3d_cmp_mul128(INT64_MIN + 1, -2LL, INT64_MAX, 2LL) == 0,
          "cmp_mul128((INT64_MIN+1)*(-2) == INT64_MAX*2) == 0");

    BrepVkabSurf pl = make_plane(0, 0, 0, 5, 1,0,0, 0,1,0, 0,0,1);
    BrepVkabSurf cy = make_surf_id(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0);
    BrepVkabSurf co = make_surf_id(2, BREP_VKAB_SURF_CONE, 0, 0, 0, 3, 4);
    BrepVkabSurf sp = make_surf_id(3, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 10, 0);
    BrepVkabSurf to = make_surf_id(4, BREP_VKAB_SURF_TORUS, 0, 0, 0, 21, 13);

    check(leanqbe_brep_vkcad3d_check_surf(&pl) == BREP_VKCAD3D_OK &&
          leanqbe_brep_vkcad3d_check_surf(&cy) == BREP_VKCAD3D_OK &&
          leanqbe_brep_vkcad3d_check_surf(&co) == BREP_VKCAD3D_OK &&
          leanqbe_brep_vkcad3d_check_surf(&sp) == BREP_VKCAD3D_OK &&
          leanqbe_brep_vkcad3d_check_surf(&to) == BREP_VKCAD3D_OK,
          "check_surf accepts all 5 valid analytic surfaces");

    /* Rational q=2 & q=4 evaluations */
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(&pl, 0, 0, 10, 2, 0) == 0 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&pl, 0, 0, 9, 2, 0) == -1 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&pl, 0, 0, 11, 2, 1) == -1,
          "eval_surf_sign_q Plane q=2 on/below/inward");
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(&cy, 12, 16, 7, 2, 0) == 0 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&cy, 11, 16, 7, 2, 0) == -1,
          "eval_surf_sign_q Cylinder (6,8) on R=10 at q=2");
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(&co, 6, 0, 8, 2, 0) == 0 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&co, 5, 0, 8, 2, 0) == -1,
          "eval_surf_sign_q Cone (3/4 slope) at (3,0,4) q=2");
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(&sp, 12, 16, 0, 2, 0) == 0 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&sp, 12, 16, 1, 2, 0) == 1,
          "eval_surf_sign_q Sphere R=10 at q=2");
    /* Torus (R=21, r=13): rho=16, z=12 => (16-21)^2 + 12^2 = 25 + 144 = 169 = 13^2! */
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(&to, 64, 0, 48, 4, 0) == 0 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&to, 84, 0, 0, 4, 0) == -1 &&
          leanqbe_brep_vkcad3d_eval_surf_sign_q(&to, 0, 0, 0, 4, 0) == 1,
          "eval_surf_sign_q Pythagorean Torus(21,13) at q=4 exact on/in/out");

    BoxSolid box;
    init_box_solid(&box, -10, 10, -10, 10, -10, 10);
    i64 scratch[16];
    i64 sgn = 99;
    BrepVkcad3dRatPt3 pt_in  = { 19, 0, 0, 2 }; /* (9.5, 0, 0) inside [-10,10]^3 */
    BrepVkcad3dRatPt3 pt_on  = { 20, 0, 0, 2 }; /* (10, 0, 0) on boundary */
    BrepVkcad3dRatPt3 pt_out = { 21, 0, 0, 2 }; /* (10.5, 0, 0) outside */
    check(leanqbe_brep_vkcad3d_classify_csg_q(&box.desc, &pt_in, scratch, 16, &sgn) == 1 && sgn == -1,
          "classify_csg_q Box interior (19/2,0,0) == -1");
    check(leanqbe_brep_vkcad3d_classify_csg_q(&box.desc, &pt_on, scratch, 16, &sgn) == 1 && sgn == 0,
          "classify_csg_q Box boundary (20/2,0,0) == 0");
    check(leanqbe_brep_vkcad3d_classify_csg_q(&box.desc, &pt_out, scratch, 16, &sgn) == 1 && sgn == 1,
          "classify_csg_q Box exterior (21/2,0,0) == +1");
}

/* ============================================================================
 * Benchmark 2-5: Constructive 3D Collins CAD Pipeline (`build_and_regularize`)
 * ============================================================================ */

static void run_cad_pipeline_case(const char *label,
                                  const BrepVkabSolidDesc *sol_a,
                                  const BrepVkabSolidDesc *sol_b,
                                  const BrepVkcad3dFiber2DIn *fibers, u64 n_fibers,
                                  const BrepVkcad3dZStackIn *z_stacks,
                                  u64 op,
                                  u64 exp_base, u64 exp_cells, u64 exp_bnd,
                                  bool check_killed_pos) {
    BrepVkcad3dRatEvent evs[512];
    BrepVkcad3dProjInfo ptmp;
    BrepVkcad3dEventBuf ev_buf;
    memset(&ev_buf, 0, sizeof(ev_buf));
    ev_buf.events = evs; ev_buf.cap = 512; ev_buf.proj_tmp = &ptmp;

    BrepAtotalBaseCell2D    base[256];
    BrepVkcad3dBaseSample2D samps[256];
    BrepAtotalCadCell3      cells[1024];
    i64                     csg_scr[64];
    BrepVkcad3dRatPt3       pt_tmp;
    i64                     sgn_tmp[2];
    BrepVkcad3dLiftCtx      lctx;
    memset(&lctx, 0, sizeof(lctx));
    lctx.solid_a = sol_a; lctx.solid_b = sol_b;
    lctx.base = base; lctx.samples = samps;
    lctx.z_stacks = z_stacks;
    lctx.cells3 = cells; lctx.cells_cap = 1024;
    lctx.csg_scratch = csg_scr; lctx.scratch_cap = 64;
    lctx.pt_tmp = &pt_tmp; lctx.sgn_tmp = sgn_tmp;

    BrepAtotalCadAdj adjs[1024];
    BrepAtotalSheet  sheets[1024];
    BrepVkcad3dAdjSheetOut as_out;
    memset(&as_out, 0, sizeof(as_out));
    as_out.adjs = adjs; as_out.adjs_cap = 1024;
    as_out.sheets = sheets; as_out.sheets_cap = 1024;

    BrepVkcad3dRegIn  rin;
    BrepAtotalBndFace bnd[1024];
    BrepAtotalPinchTwin twins[256];
    BrepVkcad3dRegOut rout;
    memset(&rin, 0, sizeof(rin));
    memset(&rout, 0, sizeof(rout));
    rout.bnd_faces = bnd; rout.bnd_cap = 1024;
    rout.twins = twins; rout.twins_cap = 256;

    BrepVkcad3dPipelineCtx pctx;
    memset(&pctx, 0, sizeof(pctx));
    pctx.fibers = fibers; pctx.n_fibers = n_fibers;
    pctx.lift_ctx = &lctx; pctx.as_out = &as_out;
    pctx.reg_in = &rin; pctx.reg_out = &rout;
    pctx.samples_buf = samps; pctx.base_cap = 256;
    pctx.op = op; pctx.ev_buf = &ev_buf;
    pctx.flags = BREP_VKCAD3D_CTX_ACTIVE;

    u64 rc = leanqbe_brep_vkcad3d_build_and_regularize(&pctx);
    bool ok = (rc == BREP_VKCAD3D_OK) &&
              (ev_buf.count > 0ULL) &&
              (pctx.n_base_out == exp_base) &&
              (pctx.n_cells_out == exp_cells) &&
              (rout.n_bnd == exp_bnd) &&
              (!check_killed_pos || rout.n_killed_low > 0ULL);
    char msg[256];
    snprintf(msg, sizeof(msg),
             "%s (rc=%" PRIu64 " ev=%" PRIu64 " base=%" PRIu64 " cells=%" PRIu64
             " bnd=%" PRIu64 " killed=%" PRIu64 ")",
             label, rc, ev_buf.count, pctx.n_base_out, pctx.n_cells_out,
             rout.n_bnd, rout.n_killed_low);
    check(ok, msg);
}

static void test_bench2_to_5_cad_booleans(void) {
    printf("[2-5] Exact Pythagorean 3D Collins CAD Booleans (Box-Sphere, Steinmetz, Viviani, Tangent, Torus-Sphere, Cone-Cyl)\n");
    static const i64 y_box[2] = { -10, 10 };
    static const i64 y_empty[1] = { 0 };
    static const BrepVkcad3dZRoot zr_empty[1] = { { 0, 0 } };

    /* Bench 2: Box[-10,10]^3 vs Sphere(R=5) on exact Pythagorean fiber (3, 0):
     * At (3, 0), Sphere(5) has exact roots 3^2 + 0^2 + z^2 = 25 => z = +/-4,
     * and Box[-10,10]^3 has exact z-faces z = +/-10.
     * At event fiber (0, 0), exact roots are z = +/-10, +/-5.
     * Base cells = 1 + 5 + 5 = 11; cells = 1 + (4 + 9) + (4 + 9) = 27. */
    BrepVkcad3dFiber2DIn fibs_bs[3] = {
        { -30, 1, y_empty, 0 }, /* x = -15 open interval (outside both) */
        {   0, 0, y_box,   2 }, /* x = 0 event fiber: b=3 is (0,0) */
        {   6, 1, y_box,   2 }  /* x = +3 open interval: b=8 is (3,0), dim2=2 */
    };
    static const BrepVkcad3dZRoot zr_bs_x0[4] = {
        { -10, 5 }, { -5, 0 }, { 5, 0 }, { 10, 4 }
    };
    static const BrepVkcad3dZRoot zr_bs_x3[4] = {
        { -10, 5 }, { -4, 0 }, { 4, 0 }, { 10, 4 }
    };
    BrepVkcad3dZStackIn zs_bs[11];
    for (int i = 0; i < 11; i++) {
        if (i == 3) { zs_bs[i].roots = zr_bs_x0; zs_bs[i].n_roots = 4; }
        else if (i == 8) { zs_bs[i].roots = zr_bs_x3; zs_bs[i].n_roots = 4; }
        else { zs_bs[i].roots = zr_empty; zs_bs[i].n_roots = 0; }
    }
    BoxSolid box;
    SingleSurfSolid sph5;
    init_box_solid(&box, -10, 10, -10, 10, -10, 10);
    init_sphere_solid(&sph5, 0, 0, 0, 5);
    /* Exact boundary sheet counts on b=8: DIFF=4 (both +/-10 and +/-4),
     * INTER=2 (+/-4 sphere caps), UNION=2 (+/-10 box caps, internal +/-4 cancelled). */
    run_cad_pipeline_case("Box[-10,10]^3 DIFF Sphere(5) at (3,0) z=+/-4,+/-10",
                          &box.desc, &sph5.desc, fibs_bs, 3, zs_bs,
                          BREP_VKAB_OP_DIFF, 11, 27, 4, false);
    run_cad_pipeline_case("Box[-10,10]^3 INTER Sphere(5) at (3,0) z=+/-4,+/-10",
                          &box.desc, &sph5.desc, fibs_bs, 3, zs_bs,
                          BREP_VKAB_OP_INTER, 11, 27, 2, false);
    run_cad_pipeline_case("Box[-10,10]^3 UNION Sphere(5) at (3,0) z=+/-4,+/-10",
                          &box.desc, &sph5.desc, fibs_bs, 3, zs_bs,
                          BREP_VKAB_OP_UNION, 11, 27, 2, false);

    /* Bench 3a: Steinmetz Orthogonal Cyl_Z(R=5) INTER Cyl_X(R=5) at exact (0, 3):
     * y_vals={0,6} => b=2 has sy_q=6 (y=3, dim2=2); Cyl_X(5) has exact roots
     * 3^2 + z^2 = 25 => z = +/-4, Cyl_Z(5) caps at z = +/-10.
     * Base cells = 5; cells = 4*1 + 9 = 13; INTER exact bnd = 2 (z = +/-4). */
    CappedCylSolid cz, cx;
    init_cyl_z_solid(&cz, 0, 0, 5, -10, 10);
    init_cyl_x_solid(&cx, 0, 0, 5, -10, 10);
    static const i64 y_st[2] = { 0, 6 };
    BrepVkcad3dFiber2DIn fibs_st[1] = { { 0, 1, y_st, 2 } }; /* x = 0, b=2 at (0, 3) */
    static const BrepVkcad3dZRoot zr_st[4] = {
        { -10, 2 }, { -4, 0 }, { 4, 0 }, { 10, 1 }
    };
    BrepVkcad3dZStackIn zs_st[5];
    for (int i = 0; i < 5; i++) {
        zs_st[i].roots = (i == 2) ? zr_st : zr_empty;
        zs_st[i].n_roots = (i == 2) ? 4 : 0;
    }
    run_cad_pipeline_case("Steinmetz Cyl_Z(5) INTER Cyl_X(5) at (0,3) z=+/-4",
                          &cz.desc, &cx.desc, fibs_st, 1, zs_st,
                          BREP_VKAB_OP_INTER, 5, 13, 2, false);

    /* Bench 3b: Viviani Sphere(R=10) DIFF OffcenterCyl(x0=4, r=2) at (-6, 0):
     * Strictly outside cylinder hole ((-6-4)^2 = 100 > 4) and inside sphere disk
     * with exact Pythagorean 6-8-10 roots (-6)^2 + 0^2 + z^2 = 100 => z = +/-8!
     * Base cells = 5; cells = 4*1 + 5 = 9; DIFF exact bnd = 2 (> 0). */
    SingleSurfSolid sph10;
    CappedCylSolid vcyl;
    init_sphere_solid(&sph10, 0, 0, 0, 10);
    init_cyl_z_solid(&vcyl, 4, 0, 2, -12, 12);
    static const i64 y_viv[2] = { -8, 8 };
    BrepVkcad3dFiber2DIn fibs_viv[1] = { { -12, 1, y_viv, 2 } }; /* x = -6, b=2 at (-6, 0) */
    static const BrepVkcad3dZRoot zr_viv[2] = { { -8, 0 }, { 8, 0 } };
    BrepVkcad3dZStackIn zs_viv[5];
    for (int i = 0; i < 5; i++) {
        zs_viv[i].roots = (i == 2) ? zr_viv : zr_empty;
        zs_viv[i].n_roots = (i == 2) ? 2 : 0;
    }
    run_cad_pipeline_case("Viviani Sphere(10) DIFF Cyl(x0=4,r=2) at (-6,0) z=+/-8",
                          &sph10.desc, &vcyl.desc, fibs_viv, 1, zs_viv,
                          BREP_VKAB_OP_DIFF, 5, 9, 2, false);

    /* Bench 4: External Tangent Spheres S1(-5,0,0,r=5) & S2(+5,0,0,r=5):
     * At (-5,0) exact S1 roots z = +/-5; at tangent vertex (0,0,0) BOTH spheres
     * have sign=0 (Raw INTER = 1 on 0D cell); at (+5,0) exact S2 roots z = +/-5.
     * Requicha cl(int(RawOp)) MUST kill the 0D tangent artifact (`n_killed_low > 0`)!
     * Base cells = 5 + 3 + 5 = 13; cells = 9 + 5 + 9 = 23; INTER exact bnd = 0. */
    SingleSurfSolid ts1, ts2;
    init_sphere_solid(&ts1, -5, 0, 0, 5);
    init_sphere_solid(&ts2,  5, 0, 0, 5);
    static const i64 y_tan5[2] = { -5, 5 };
    static const i64 y_zero[1] = { 0 };
    BrepVkcad3dFiber2DIn fibs_tan[3] = {
        { -10, 1, y_tan5, 2 }, /* x = -5 (center of S1): b=2 at (-5, 0), dim2=2 */
        {   0, 0, y_zero, 1 }, /* x = 0 tangent plane: b=6 at (0, 0), dim2=0 */
        {  10, 1, y_tan5, 2 }  /* x = +5 (center of S2): b=10 at (+5, 0), dim2=2 */
    };
    static const BrepVkcad3dZRoot zr_tan5[2] = { { -5, 0 }, { 5, 0 } };
    static const BrepVkcad3dZRoot zr_zero[1] = { { 0, 0 } };
    BrepVkcad3dZStackIn zs_tan[13];
    for (int i = 0; i < 13; i++) {
        if (i == 2 || i == 10) { zs_tan[i].roots = zr_tan5; zs_tan[i].n_roots = 2; }
        else if (i == 6) { zs_tan[i].roots = zr_zero; zs_tan[i].n_roots = 1; }
        else { zs_tan[i].roots = zr_empty; zs_tan[i].n_roots = 0; }
    }
    run_cad_pipeline_case("Tangent Spheres INTER (0D tangent killed, exact z=+/-5,0)",
                          &ts1.desc, &ts2.desc, fibs_tan, 3, zs_tan,
                          BREP_VKAB_OP_INTER, 13, 23, 0, true);

    /* Bench 5a: Pythagorean Sphere(20) INTER Torus(21,13) at (16, 0):
     * Sphere: 16^2 + z^2 = 20^2 => z = +/-12; Torus: (16-21)^2 + z^2 = 13^2 => z = +/-12!
     * Bench 5b: Pythagorean Sphere(20) DIFF Torus(21,13) at (0, 0): exact z = +/-20. */
    SingleSurfSolid sph20, tor;
    init_sphere_solid(&sph20, 0, 0, 0, 20);
    init_torus_solid(&tor, 0, 0, 0, 21, 13);
    static const i64 y_12[2] = { -12, 12 };
    BrepVkcad3dFiber2DIn fibs_tor[1] = { { 32, 1, y_12, 2 } }; /* x = 16, b=2 at (16, 0) */
    static const BrepVkcad3dZRoot zr_tor[2] = { { -12, 0 }, { 12, 0 } };
    BrepVkcad3dZStackIn zs_tor[5];
    for (int i = 0; i < 5; i++) {
        zs_tor[i].roots = (i == 2) ? zr_tor : zr_empty;
        zs_tor[i].n_roots = (i == 2) ? 2 : 0;
    }
    run_cad_pipeline_case("Pythagorean Sphere(20) INTER Torus(21,13) at (16,0) z=+/-12",
                          &sph20.desc, &tor.desc, fibs_tor, 1, zs_tor,
                          BREP_VKAB_OP_INTER, 5, 9, 2, false);
    static const i64 y_20[2] = { -20, 20 };
    BrepVkcad3dFiber2DIn fibs_tor_d[1] = { { 0, 1, y_20, 2 } }; /* x = 0, b=2 at (0, 0) */
    static const BrepVkcad3dZRoot zr_tor_d[2] = { { -20, 0 }, { 20, 0 } };
    BrepVkcad3dZStackIn zs_tor_d[5];
    for (int i = 0; i < 5; i++) {
        zs_tor_d[i].roots = (i == 2) ? zr_tor_d : zr_empty;
        zs_tor_d[i].n_roots = (i == 2) ? 2 : 0;
    }
    run_cad_pipeline_case("Pythagorean Sphere(20) DIFF Torus(21,13) at (0,0) z=+/-20",
                          &sph20.desc, &tor.desc, fibs_tor_d, 1, zs_tor_d,
                          BREP_VKAB_OP_DIFF, 5, 9, 2, false);

    /* Bench 5c: Pythagorean Cone(3/4 slope) INTER Cyl_Z(6, z in [-10,10]) at (3, 0):
     * Cone 16*(3^2+0^2) - 9*z^2 = 0 => exact z = +/-4; Cyl caps at z = +/-10.
     * Both double-nappe intervals (-10,-4) and (4,10) kept => exact bnd = 4! */
    SingleSurfSolid cone34;
    CappedCylSolid cyl6;
    init_cone_solid(&cone34, 0, 0, 0, 3, 4);
    init_cyl_z_solid(&cyl6, 0, 0, 6, -10, 10);
    static const i64 y_6[2] = { -6, 6 };
    BrepVkcad3dFiber2DIn fibs_cc[1] = { { 6, 1, y_6, 2 } }; /* x = 3, b=2 at (3, 0) */
    static const BrepVkcad3dZRoot zr_cc[4] = {
        { -10, 2 }, { -4, 0 }, { 4, 0 }, { 10, 1 }
    };
    BrepVkcad3dZStackIn zs_cc[5];
    for (int i = 0; i < 5; i++) {
        zs_cc[i].roots = (i == 2) ? zr_cc : zr_empty;
        zs_cc[i].n_roots = (i == 2) ? 4 : 0;
    }
    run_cad_pipeline_case("Pythagorean Cone(3/4) INTER Cyl_Z(6) at (3,0) z=+/-4,+/-10",
                          &cone34.desc, &cyl6.desc, fibs_cc, 1, zs_cc,
                          BREP_VKAB_OP_INTER, 5, 13, 4, false);
}

/* ============================================================================
 * Benchmark 6: Triple-Surface Vertex Star + 2k-Sheet Non-Manifold Pinch (k=2)
 * ============================================================================ */

static void test_bench6_pinch_and_stars(void) {
    printf("[6] 2k-sheet cellular pinch (k=2) & d=3 triple-surface vertex-star balance\n");
    /* 4 alternating open 3D cells around a branch: keep_3d = [1, 0, 1, 0] */
    BrepAtotalCadCell3 cells[4];
    memset(cells, 0, sizeof(cells));
    for (u32 i = 0; i < 4; i++) {
        cells[i].cell_id = i;
        cells[i].keep_3d = (i % 2u == 0u) ? 1u : 0u;
        cells[i].flags = BREP_ATOTAL_FLAG_ACTIVE;
    }
    BrepAtotalSheet sheets[2];
    memset(sheets, 0, sizeof(sheets));
    sheets[0].sheet_id = 0; sheets[0].cell_id = 0; sheets[0].cell_below = 0;
    sheets[0].cell_above = 1; sheets[0].uv_loop_id = 1; sheets[0].flags = 1u;
    sheets[1].sheet_id = 1; sheets[1].cell_id = 2; sheets[1].cell_below = 2;
    sheets[1].cell_above = 3; sheets[1].uv_loop_id = 2; sheets[1].flags = 1u;

    BrepAtotalBranch branches[1];
    memset(branches, 0, sizeof(branches));
    branches[0].branch_id = 0; branches[0].sector_first = 0; branches[0].sector_deg = 4;
    branches[0].v0 = 0; branches[0].v1 = 0; branches[0].flags = 1u;

    /* 4 strictly jet-ordered sectors around the 4-sheet pinch branch */
    BrepAtotalJetSector secs[4];
    memset(secs, 0, sizeof(secs));
    const i64 tx[4] = { 1, 0, -1, 0 };
    const i64 ty[4] = { 0, 1, 0, -1 };
    for (u32 k = 0; k < 4; k++) {
        secs[k].tx = tx[k]; secs[k].ty = ty[k];
        secs[k].jet_ord = 1;
        secs[k].cell_below = k;
        secs[k].cell_above = (k + 1u) % 4u;
        secs[k].face_id = 100u + k;
        secs[k].branch_id = 0;
    }

    /* d=3 triple-surface vertex with balanced in/out incidences per sheet */
    BrepAtotalVertStar verts[1];
    memset(verts, 0, sizeof(verts));
    verts[0].vert_id = 0; verts[0].surf_valence = 3;
    verts[0].inc_first = 0; verts[0].inc_count = 4;
    verts[0].vert_kind = 1; verts[0].flags = BREP_ATOTAL_FLAG_ACTIVE;

    BrepAtotalVertIncid incs[4];
    memset(incs, 0, sizeof(incs));
    /* Sheet 0: idx 0 (dir=0, pair=1) <-> idx 1 (dir=1, pair=0) */
    incs[0].vert_id = 0; incs[0].branch_id = 0; incs[0].sheet_id = 0;
    incs[0].dir_in = 0; incs[0].pair_idx = 1; incs[0].flags = 1u;
    incs[1].vert_id = 0; incs[1].branch_id = 0; incs[1].sheet_id = 0;
    incs[1].dir_in = 1; incs[1].pair_idx = 0; incs[1].flags = 1u;
    /* Sheet 1: idx 2 (dir=0, pair=3) <-> idx 3 (dir=1, pair=2) */
    incs[2].vert_id = 0; incs[2].branch_id = 0; incs[2].sheet_id = 1;
    incs[2].dir_in = 0; incs[2].pair_idx = 3; incs[2].flags = 1u;
    incs[3].vert_id = 0; incs[3].branch_id = 0; incs[3].sheet_id = 1;
    incs[3].dir_in = 1; incs[3].pair_idx = 2; incs[3].flags = 1u;

    BrepVkcad3dRegIn rin;
    memset(&rin, 0, sizeof(rin));
    rin.sheets = sheets; rin.n_sheets = 2;
    rin.branches = branches; rin.n_branches = 1;
    rin.sectors = secs; rin.n_sectors = 4;
    rin.verts = verts; rin.n_verts = 1;
    rin.incids = incs; rin.n_incids = 4;

    BrepAtotalPinchTwin twins[8];
    BrepVkcad3dRegOut rout;
    memset(&rout, 0, sizeof(rout));
    rout.twins = twins; rout.twins_cap = 8;

    u64 rc = leanqbe_brep_vkcad3d_verify_pinch_and_stars(cells, 4, &rin, &rout);
    bool inv_ok = (rc == BREP_VKCAD3D_OK) && (rout.n_twins == 4ULL);
    for (u32 i = 0; inv_ok && i < 4; i++) {
        u32 j = twins[i].twin_slot;
        if (j >= 4u || j == i || twins[j].twin_slot != i) inv_ok = false;
    }
    check(inv_ok, "verify_pinch_and_stars 4-sheet pinch fixed-point-free involution + d=3 star OK");

    /* Unbalanced vertex star (both dir_in=0) MUST fail closed with CERT_FAIL (6) */
    incs[1].dir_in = 0;
    u64 rc_bad = leanqbe_brep_vkcad3d_verify_pinch_and_stars(cells, 4, &rin, &rout);
    check(rc_bad == BREP_VKCAD3D_ERR_CERT_FAIL,
          "verify_pinch_and_stars rejects unbalanced d=3 vertex star (rc=6)");
}

/* ============================================================================
 * Benchmark 7: Gap-4a Host-Glue #1 — `check_convex_containment`
 * ============================================================================ */

static BrepVkcad3dPrimDesc make_prim_box(i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1) {
    BrepVkcad3dPrimDesc p;
    memset(&p, 0, sizeof(p));
    p.kind = BREP_VKCAD3D_PRIM_BOX; p.frame_scale = 1;
    p.bmin_x = x0; p.bmin_y = y0; p.bmin_z = z0;
    p.bmax_x = x1; p.bmax_y = y1; p.bmax_z = z1;
    return p;
}

static BrepVkcad3dPrimDesc make_prim_sphere(i64 cx, i64 cy, i64 cz, i64 r) {
    BrepVkcad3dPrimDesc p;
    memset(&p, 0, sizeof(p));
    p.kind = BREP_VKCAD3D_PRIM_SPHERE; p.frame_scale = 1;
    p.cx = cx; p.cy = cy; p.cz = cz; p.r1 = r;
    p.bmin_x = cx - r; p.bmin_y = cy - r; p.bmin_z = cz - r;
    p.bmax_x = cx + r; p.bmax_y = cy + r; p.bmax_z = cz + r;
    return p;
}

static BrepVkcad3dPrimDesc make_prim_cyl(i64 cx, i64 cy, i64 cz, i64 r, i64 z0, i64 z1) {
    BrepVkcad3dPrimDesc p;
    memset(&p, 0, sizeof(p));
    p.kind = BREP_VKCAD3D_PRIM_CYLINDER; p.frame_scale = 1;
    p.cx = cx; p.cy = cy; p.cz = cz;
    p.ux = 1; p.vy = 1; p.wz = 1;
    p.r1 = r; p.z0 = z0; p.z1 = z1;
    p.bmin_x = cx - r; p.bmin_y = cy - r; p.bmin_z = cz + z0;
    p.bmax_x = cx + r; p.bmax_y = cy + r; p.bmax_z = cz + z1;
    return p;
}

static BrepVkcad3dPrimDesc make_prim_torus(i64 cx, i64 cy, i64 cz, i64 R, i64 r) {
    BrepVkcad3dPrimDesc p;
    memset(&p, 0, sizeof(p));
    p.kind = BREP_VKCAD3D_PRIM_TORUS; p.frame_scale = 1;
    p.cx = cx; p.cy = cy; p.cz = cz;
    p.r1 = R; p.r2 = r;
    p.bmin_x = cx - (R + r); p.bmin_y = cy - (R + r); p.bmin_z = cz - (R + r);
    p.bmax_x = cx + (R + r); p.bmax_y = cy + (R + r); p.bmax_z = cz + (R + r);
    return p;
}

static void test_bench7_convex_containment(void) {
    printf("[7] Gap-4a Host-Glue #1: exact closed-form convex containment B subset int(A)\n");
    BrepVkcad3dPrimDesc big_box = make_prim_box(-50, -50, -50, 50, 50, 50);
    BrepVkcad3dPrimDesc big_sph = make_prim_sphere(0, 0, 0, 50);
    BrepVkcad3dPrimDesc big_cyl = make_prim_cyl(0, 0, 0, 50, -50, 50);
    BrepVkcad3dPrimDesc sm_box  = make_prim_box(-10, -10, -10, 10, 10, 10);
    BrepVkcad3dPrimDesc sm_sph  = make_prim_sphere(5, 0, 0, 10);
    BrepVkcad3dPrimDesc sm_cyl  = make_prim_cyl(0, 0, 0, 10, -10, 10);
    BrepVkcad3dPrimDesc sm_tor  = make_prim_torus(0, 0, 0, 20, 5);
    BrepVkcad3dPrimDesc touch_sph = make_prim_sphere(40, 0, 0, 10); /* touches R=50 */

    check(leanqbe_brep_vkcad3d_check_convex_containment(&big_box, &sm_sph, 2) == 1,
          "Sphere(5,0,0,r=10) + eps=2 subset int(Box[-50,50]^3)");
    check(leanqbe_brep_vkcad3d_check_convex_containment(&big_sph, &sm_tor, 1) == 1,
          "Torus(20,5) + eps=1 subset int(Sphere(50))");
    check(leanqbe_brep_vkcad3d_check_convex_containment(&big_cyl, &sm_box, 1) == 1,
          "Box[-10,10]^3 + eps=1 subset int(Cyl(R=50,z=[-50,50]))");
    check(leanqbe_brep_vkcad3d_check_convex_containment(&big_sph, &sm_cyl, 1) == 1,
          "Cyl(R=10,z=[-10,10]) + eps=1 subset int(Sphere(50))");
    check(leanqbe_brep_vkcad3d_check_convex_containment(&big_sph, &touch_sph, 0) == 3,
          "Boundary-touching Sphere(40,0,0,r=10) NOT strictly inside Sphere(50)");
    check(leanqbe_brep_vkcad3d_check_convex_containment(&sm_tor, &sm_sph, 0) == 3,
          "Non-convex Torus A rejected fail-closed (rc=3)");
}

/* ============================================================================
 * Benchmark 8: Gap-4a Host-Glue #2 — `promote_poly_to_pbt`
 * ============================================================================ */

static void test_bench8_promote_poly_to_pbt(void) {
    printf("[8] Gap-4a Host-Glue #2: verified VkPolyShell + Bsp3D -> BrepPbtArena promoter\n");
    /* Single triangular face on z=0 with 1 internal BSP node + 2 leaf nodes */
    BrepVkcad3dPolyVert verts[3] = {
        { 0, 0, 0, 1 }, { 10, 0, 0, 1 }, { 0, 10, 0, 1 }
    };
    BrepVkcad3dPolySurf surfs[1] = {
        { 0, 0, 0, 1, 0, -1, 0, 0 } /* orient = -1 -> flipped plane (0,0,-1,0) */
    };
    BrepVkcad3dPolyFace faces[1] = { { 0, 0, 1, 0 } };
    BrepVkcad3dPolyLoop loops[1] = { { 0, 0, 3, 0 } };
    BrepVkcad3dPolyHe hes[3] = {
        { 0, 1, 0, 1, 2, 0 },
        { 1, 2, 0, 2, 0, 0 },
        { 2, 0, 0, 0, 1, 0 }
    };
    BrepVkcad3dPolyHdr hdr = { 3, 1, 1, 1, 3, 1, 1, 0 };
    BrepVkcad3dPolyBufs bufs = { verts, 3, surfs, 1, faces, 1, loops, 1, hes, 3 };
    BrepVkcad3dBspNode bsp[3] = {
        { 1, 0, 0, -5, 0, 0, 1, 2 },
        { 0, 0, 0, 0,  1, 1, 0, 0 },
        { 0, 0, 0, 0,  1, 0, 0, 0 }
    };
    BrepVkcad3dPromoteIn inp = { &hdr, &bufs, bsp, 3, 1, 0 };

    u64 limbs[64];
    BrepVkcad3dPbtNum tmp_num;
    BrepVkcad3dPbtArena ar = { limbs, 0, 64, &tmp_num };
    BrepVkcad3dPbtHomPt pverts[16];
    BrepVkcad3dPbtNum eval_buf[16];
    BrepVkcad3dPbtPoly ptmp;
    BrepVkcad3dPbtCtx pctx = { &ar, pverts, 0, 16, eval_buf, 16, &ptmp, 0 };
    BrepVkcad3dPbtPlane planes[8];
    BrepVkcad3dPbtBspNode pnodes[8];
    BrepVkcad3dPbtPoly ppolys[8];
    BrepVkcad3dPromoteOut out = { &pctx, planes, 8, 0, pnodes, 8, ppolys, 8, 0, 0 };

    u64 rc = leanqbe_brep_vkcad3d_promote_poly_to_pbt(&inp, &out);
    check(rc == BREP_VKCAD3D_OK && out.n_planes == 2ULL && out.n_polys == 1ULL &&
          pctx.v_len == 3ULL && ppolys[0].src_solid == 1ULL &&
          ppolys[0].v_count == 3ULL && planes[1].c.neg == 1ULL &&
          limbs[planes[1].c.off] == 1ULL,
          "promote_poly_to_pbt exact BSP + negated plane + 3 hom-pts promoted");

    /* Capacity overflow check (`limbs` cap too small -> ERR_CAPACITY = 5) */
    ar.len = 0; ar.cap = 2; out.n_planes = 0; pctx.v_len = 0;
    check(leanqbe_brep_vkcad3d_promote_poly_to_pbt(&inp, &out) == BREP_VKCAD3D_ERR_CAPACITY,
          "promote_poly_to_pbt fails closed on arena overflow (rc=5)");
}

/* ============================================================================
 * Benchmark 9: Gap-4a Host-Glue #3 — `check_2d_loop_simple`
 * ============================================================================ */

static void test_bench9_2d_loop_simple(void) {
    printf("[9] Gap-4a Host-Glue #3: exact 2D line/arc/circle loop simplicity & nesting\n");
    /* CCW outer square [-20,20]^2 + CW inner square [-5,5]^2 */
    BrepVkcad3dLoop2D loops[2] = { { 0, 4, 0, 0 }, { 4, 4, 1, 0 } };
    BrepVkcad3dSeg2D segs[8] = {
        { 0, 0, -20, -20,  20, -20, 0, 0, 0, 1 },
        { 0, 0,  20, -20,  20,  20, 0, 0, 0, 1 },
        { 0, 0,  20,  20, -20,  20, 0, 0, 0, 1 },
        { 0, 0, -20,  20, -20, -20, 0, 0, 0, 1 },
        { 0, 1,  -5,  -5,  -5,   5, 0, 0, 0, 0 },
        { 0, 1,  -5,   5,   5,   5, 0, 0, 0, 0 },
        { 0, 1,   5,   5,   5,  -5, 0, 0, 0, 0 },
        { 0, 1,   5,  -5,  -5,  -5, 0, 0, 0, 0 }
    };
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(loops, 2, segs, 8, 1) == 1,
          "check_2d_loop_simple accepts CCW outer square + CW inner hole");

    /* Hole moved outside outer square -> MUST fail closed (rc=6) */
    segs[4].x0 += 100; segs[4].x1 += 100; segs[5].x0 += 100; segs[5].x1 += 100;
    segs[6].x0 += 100; segs[6].x1 += 100; segs[7].x0 += 100; segs[7].x1 += 100;
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(loops, 2, segs, 8, 1) == 6,
          "check_2d_loop_simple rejects hole outside outer loop (rc=6)");

    /* Self-intersecting bowtie -> MUST fail closed (rc=6) */
    BrepVkcad3dLoop2D bow_lp[1] = { { 0, 4, 0, 0 } };
    BrepVkcad3dSeg2D bow_sg[4] = {
        { 0, 0, 0, 0, 10, 10, 0, 0, 0, 1 },
        { 0, 0, 10, 10, 10, 0, 0, 0, 0, 1 },
        { 0, 0, 10, 0, 0, 10, 0, 0, 0, 1 },
        { 0, 0, 0, 10, 0, 0, 0, 0, 0, 1 }
    };
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(bow_lp, 1, bow_sg, 4, 0) == 6,
          "check_2d_loop_simple rejects self-intersecting bowtie (rc=6)");

    /* Full CCW circle (R=20) with CW inner circle hole (R=5) */
    BrepVkcad3dLoop2D cir_lp[2] = { { 0, 1, 0, 0 }, { 1, 1, 1, 0 } };
    BrepVkcad3dSeg2D cir_sg[2] = {
        { BREP_VKCAD3D_SEG_CIRCLE, 0, 20, 0, 20, 0, 0, 0, 20, 1 },
        { BREP_VKCAD3D_SEG_CIRCLE, 1,  5, 0,  5, 0, 0, 0,  5, 0 }
    };
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(cir_lp, 2, cir_sg, 2, 1) == 1,
          "check_2d_loop_simple accepts concentric CCW outer circle + CW inner circle");
}

/* ============================================================================
 * Benchmark 10: Live `mprotect(PROT_NONE)` Guard-Page OOB Probes + Fail-Closed
 * ============================================================================ */

static void test_bench10_guard_pages_and_fail_closed(void) {
    printf("[10] Live mprotect(PROT_NONE) guard-page OOB probes & NULL fail-closed suite\n");
    /* Guard-page probe on check_surf, check_convex_containment, check_2d_loop_simple,
     * project_z_pair, and sort_dedup_events: exact-sized right-aligned buffers! */
    GuardAlloc ga_sa = guard_alloc(sizeof(BrepVkabSurf), 8);
    GuardAlloc ga_sb = guard_alloc(sizeof(BrepVkabSurf), 8);
    GuardAlloc ga_ev = guard_alloc(7 * sizeof(BrepVkcad3dRatEvent), 8);
    GuardAlloc ga_pi = guard_alloc(sizeof(BrepVkcad3dProjInfo), 8);
    *(BrepVkabSurf *)ga_sa.ptr = make_surf_id(0, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 10, 0);
    *(BrepVkabSurf *)ga_sb.ptr = make_surf_id(1, BREP_VKAB_SURF_SPHERE, 6, 0, 0, 10, 0);
    u64 rc_p = leanqbe_brep_vkcad3d_project_z_pair(
        (const BrepVkabSurf *)ga_sa.ptr, (const BrepVkabSurf *)ga_sb.ptr,
        (BrepVkcad3dRatEvent *)ga_ev.ptr, 7, (BrepVkcad3dProjInfo *)ga_pi.ptr);
    check(rc_p == BREP_VKCAD3D_OK && ((BrepVkcad3dProjInfo *)ga_pi.ptr)->has_rad_plane == 1 &&
          ((BrepVkcad3dProjInfo *)ga_pi.ptr)->n_emitted == 7ULL,
          "Guard-page project_z_pair zero OOB reads/writes + 7 events + radical plane");

    /* Exact capacity overflow before write on 1-slot guard-paged event buffer */
    GuardAlloc ga_ev1 = guard_alloc(1 * sizeof(BrepVkcad3dRatEvent), 8);
    u64 rc_cap = leanqbe_brep_vkcad3d_project_z_pair(
        (const BrepVkabSurf *)ga_sa.ptr, (const BrepVkabSurf *)ga_sb.ptr,
        (BrepVkcad3dRatEvent *)ga_ev1.ptr, 1, (BrepVkcad3dProjInfo *)ga_pi.ptr);
    check(rc_cap == BREP_VKCAD3D_ERR_CAPACITY,
          "Guard-page project_z_pair fails closed BEFORE OOB write (rc=5)");
    guard_free(ga_ev1); guard_free(ga_pi); guard_free(ga_ev);
    guard_free(ga_sb); guard_free(ga_sa);

    /* Guard-page probe on check_convex_containment */
    GuardAlloc ga_pa = guard_alloc(sizeof(BrepVkcad3dPrimDesc), 8);
    GuardAlloc ga_pb = guard_alloc(sizeof(BrepVkcad3dPrimDesc), 8);
    *(BrepVkcad3dPrimDesc *)ga_pa.ptr = make_prim_sphere(0, 0, 0, 40);
    *(BrepVkcad3dPrimDesc *)ga_pb.ptr = make_prim_box(-10, -10, -10, 10, 10, 10);
    check(leanqbe_brep_vkcad3d_check_convex_containment(
              (const BrepVkcad3dPrimDesc *)ga_pa.ptr,
              (const BrepVkcad3dPrimDesc *)ga_pb.ptr, 1) == BREP_VKCAD3D_OK,
          "Guard-page check_convex_containment zero OOB reads");
    guard_free(ga_pb); guard_free(ga_pa);

    /* Guard-page probe on check_2d_loop_simple */
    GuardAlloc ga_lp = guard_alloc(sizeof(BrepVkcad3dLoop2D), 8);
    GuardAlloc ga_sg = guard_alloc(sizeof(BrepVkcad3dSeg2D), 8);
    *(BrepVkcad3dLoop2D *)ga_lp.ptr = (BrepVkcad3dLoop2D){ 0, 1, 0, 0 };
    *(BrepVkcad3dSeg2D *)ga_sg.ptr =
        (BrepVkcad3dSeg2D){ BREP_VKCAD3D_SEG_CIRCLE, 0, 10, 0, 10, 0, 0, 0, 10, 1 };
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(
              (const BrepVkcad3dLoop2D *)ga_lp.ptr, 1,
              (const BrepVkcad3dSeg2D *)ga_sg.ptr, 1, 1) == BREP_VKCAD3D_OK,
          "Guard-page check_2d_loop_simple zero OOB reads");
    guard_free(ga_sg); guard_free(ga_lp);

    /* Guard-page + direct non-trivial probes on all 6 intermediate stage exports:
     * collect_x_events, sort_dedup_events, build_base_2d, lift_one_stack,
     * build_adjs_and_sheets, regularize_and_extract */
    SingleSurfSolid gp_s5, gp_s3;
    init_sphere_solid(&gp_s5, 0, 0, 0, 5);
    init_sphere_solid(&gp_s3, 0, 0, 0, 3);
    GuardAlloc ga_sola = guard_alloc(sizeof(BrepVkabSolidDesc), 8);
    GuardAlloc ga_solb = guard_alloc(sizeof(BrepVkabSolidDesc), 8);
    GuardAlloc ga_sfa  = guard_alloc(sizeof(BrepVkabSurf), 8);
    GuardAlloc ga_sfb  = guard_alloc(sizeof(BrepVkabSurf), 8);
    GuardAlloc ga_nda  = guard_alloc(sizeof(BrepVkabCsgNode), 8);
    GuardAlloc ga_ndb  = guard_alloc(sizeof(BrepVkabCsgNode), 8);
    *(BrepVkabSurf *)ga_sfa.ptr = gp_s5.surfs[0];
    *(BrepVkabSurf *)ga_sfb.ptr = gp_s3.surfs[0];
    *(BrepVkabCsgNode *)ga_nda.ptr = gp_s5.nodes[0];
    *(BrepVkabCsgNode *)ga_ndb.ptr = gp_s3.nodes[0];
    *(BrepVkabSolidDesc *)ga_sola.ptr = (BrepVkabSolidDesc){
        (const BrepVkabSurf *)ga_sfa.ptr, 1, (const BrepVkabCsgNode *)ga_nda.ptr, 1
    };
    *(BrepVkabSolidDesc *)ga_solb.ptr = (BrepVkabSolidDesc){
        (const BrepVkabSurf *)ga_sfb.ptr, 1, (const BrepVkabCsgNode *)ga_ndb.ptr, 1
    };
    /* 1. collect_x_events + 2. sort_dedup_events on right-aligned buffers */
    GuardAlloc ga_exev = guard_alloc(2 * sizeof(BrepVkcad3dRatEvent), 8);
    ((BrepVkcad3dRatEvent *)ga_exev.ptr)[0] = (BrepVkcad3dRatEvent){ 5, 1, 0x10ULL, 1 };
    ((BrepVkcad3dRatEvent *)ga_exev.ptr)[1] = (BrepVkcad3dRatEvent){ -5, 1, 0x20ULL, 1 };
    GuardAlloc ga_cevs = guard_alloc(8 * sizeof(BrepVkcad3dRatEvent), 8);
    GuardAlloc ga_cpt  = guard_alloc(sizeof(BrepVkcad3dProjInfo), 8);
    GuardAlloc ga_cbuf = guard_alloc(sizeof(BrepVkcad3dEventBuf), 8);
    *(BrepVkcad3dEventBuf *)ga_cbuf.ptr = (BrepVkcad3dEventBuf){
        (BrepVkcad3dRatEvent *)ga_cevs.ptr, 8, 0, (BrepVkcad3dProjInfo *)ga_cpt.ptr, 0, 0
    };
    u64 rc_col = leanqbe_brep_vkcad3d_collect_x_events(
        (const BrepVkabSolidDesc *)ga_sola.ptr, (const BrepVkabSolidDesc *)ga_solb.ptr,
        (const BrepVkcad3dRatEvent *)ga_exev.ptr, 2, (BrepVkcad3dEventBuf *)ga_cbuf.ptr);
    u64 col_cnt = ((BrepVkcad3dEventBuf *)ga_cbuf.ptr)->count;
    check(rc_col == BREP_VKCAD3D_OK && col_cnt == 8ULL,
          "Guard-page collect_x_events exact 8 raw events (6 proj + 2 extra), zero OOB");
    u64 rc_sd = leanqbe_brep_vkcad3d_sort_dedup_events((BrepVkcad3dEventBuf *)ga_cbuf.ptr);
    u64 sd_cnt = ((BrepVkcad3dEventBuf *)ga_cbuf.ptr)->count;
    BrepVkcad3dRatEvent *sdevs = (BrepVkcad3dRatEvent *)ga_cevs.ptr;
    bool sd_ok = (rc_sd == BREP_VKCAD3D_OK) && (sd_cnt == 5ULL) &&
                 (sdevs[0].num * (i64)sdevs[1].den < sdevs[1].num * (i64)sdevs[0].den) &&
                 ((sdevs[0].src_mask & 0x20ULL) == 0x20ULL) &&
                 ((sdevs[4].src_mask & 0x10ULL) == 0x10ULL);
    check(sd_ok, "Guard-page sort_dedup_events dedups 8->5 strictly sorted & merges src_mask");
    guard_free(ga_cbuf); guard_free(ga_cpt); guard_free(ga_cevs); guard_free(ga_exev);

    /* 3. build_base_2d on right-aligned buffers (1 fiber, y_vals={-5,-3,3,5} -> 9 base cells) */
    GuardAlloc ga_yv   = guard_alloc(4 * sizeof(i64), 8);
    ((i64 *)ga_yv.ptr)[0] = -5; ((i64 *)ga_yv.ptr)[1] = -3;
    ((i64 *)ga_yv.ptr)[2] =  3; ((i64 *)ga_yv.ptr)[3] =  5;
    GuardAlloc ga_fib  = guard_alloc(sizeof(BrepVkcad3dFiber2DIn), 8);
    *(BrepVkcad3dFiber2DIn *)ga_fib.ptr =
        (BrepVkcad3dFiber2DIn){ 0, 1, (const i64 *)ga_yv.ptr, 4 };
    GuardAlloc ga_base = guard_alloc(9 * sizeof(BrepAtotalBaseCell2D), 8);
    GuardAlloc ga_samp = guard_alloc(9 * sizeof(BrepVkcad3dBaseSample2D), 8);
    GuardAlloc ga_nb   = guard_alloc(sizeof(u64), 8);
    u64 rc_b2d = leanqbe_brep_vkcad3d_build_base_2d(
        (const BrepVkcad3dFiber2DIn *)ga_fib.ptr, 1,
        (BrepAtotalBaseCell2D *)ga_base.ptr, (BrepVkcad3dBaseSample2D *)ga_samp.ptr,
        9, (u64 *)ga_nb.ptr);
    check(rc_b2d == BREP_VKCAD3D_OK && *(u64 *)ga_nb.ptr == 9ULL &&
          ((BrepVkcad3dBaseSample2D *)ga_samp.ptr)[2].sy_q == -8 &&
          ((BrepVkcad3dBaseSample2D *)ga_samp.ptr)[4].sy_q == 0 &&
          ((BrepVkcad3dBaseSample2D *)ga_samp.ptr)[6].sy_q == 8,
          "Guard-page build_base_2d exact 9 base cells & Pythagorean q=2 samples");

    /* 4. lift_one_stack on right-aligned buffers (lift all 9 base cells of Sphere(5)\Sphere(3)) */
    GuardAlloc ga_zr4  = guard_alloc(4 * sizeof(BrepVkcad3dZRoot), 8);
    ((BrepVkcad3dZRoot *)ga_zr4.ptr)[0] = (BrepVkcad3dZRoot){ -5, 0 };
    ((BrepVkcad3dZRoot *)ga_zr4.ptr)[1] = (BrepVkcad3dZRoot){ -3, 0 };
    ((BrepVkcad3dZRoot *)ga_zr4.ptr)[2] = (BrepVkcad3dZRoot){  3, 0 };
    ((BrepVkcad3dZRoot *)ga_zr4.ptr)[3] = (BrepVkcad3dZRoot){  5, 0 };
    GuardAlloc ga_zr2  = guard_alloc(2 * sizeof(BrepVkcad3dZRoot), 8);
    ((BrepVkcad3dZRoot *)ga_zr2.ptr)[0] = (BrepVkcad3dZRoot){ -3, 0 };
    ((BrepVkcad3dZRoot *)ga_zr2.ptr)[1] = (BrepVkcad3dZRoot){  3, 0 };
    GuardAlloc ga_zst  = guard_alloc(9 * sizeof(BrepVkcad3dZStackIn), 8);
    BrepVkcad3dZStackIn *gp_zst = (BrepVkcad3dZStackIn *)ga_zst.ptr;
    for (int i = 0; i < 9; i++) {
        if (i == 4) { gp_zst[i].roots = (const BrepVkcad3dZRoot *)ga_zr4.ptr; gp_zst[i].n_roots = 4; }
        else if (i == 2 || i == 6) {
            gp_zst[i].roots = (const BrepVkcad3dZRoot *)ga_zr2.ptr; gp_zst[i].n_roots = 2;
        } else { gp_zst[i].roots = (const BrepVkcad3dZRoot *)ga_zr2.ptr; gp_zst[i].n_roots = 0; }
    }
    /* Total cells = 6*1 + 2*5 + 9 = 25 */
    GuardAlloc ga_c3   = guard_alloc(25 * sizeof(BrepAtotalCadCell3), 8);
    GuardAlloc ga_scr  = guard_alloc(1 * sizeof(i64), 8);
    GuardAlloc ga_ptt  = guard_alloc(sizeof(BrepVkcad3dRatPt3), 8);
    GuardAlloc ga_sgnt = guard_alloc(2 * sizeof(i64), 8);
    GuardAlloc ga_lctx = guard_alloc(sizeof(BrepVkcad3dLiftCtx), 8);
    BrepVkcad3dLiftCtx *gp_lctx = (BrepVkcad3dLiftCtx *)ga_lctx.ptr;
    memset(gp_lctx, 0, sizeof(*gp_lctx));
    gp_lctx->solid_a = (const BrepVkabSolidDesc *)ga_sola.ptr;
    gp_lctx->solid_b = (const BrepVkabSolidDesc *)ga_solb.ptr;
    gp_lctx->base = (BrepAtotalBaseCell2D *)ga_base.ptr;
    gp_lctx->samples = (const BrepVkcad3dBaseSample2D *)ga_samp.ptr;
    gp_lctx->n_base = 9;
    gp_lctx->z_stacks = gp_zst;
    gp_lctx->cells3 = (BrepAtotalCadCell3 *)ga_c3.ptr;
    gp_lctx->cells_cap = 25;
    gp_lctx->csg_scratch = (i64 *)ga_scr.ptr;
    gp_lctx->scratch_cap = 1;
    gp_lctx->pt_tmp = (BrepVkcad3dRatPt3 *)ga_ptt.ptr;
    gp_lctx->sgn_tmp = (i64 *)ga_sgnt.ptr;
    u64 cur_c = 0;
    bool lift_ok = true;
    for (u64 b = 0; b < 9; b++) {
        u64 rc_l = leanqbe_brep_vkcad3d_lift_one_stack(gp_lctx, b, cur_c);
        if (rc_l != BREP_VKCAD3D_OK) { lift_ok = false; break; }
        cur_c += gp_lctx->last_stack_len;
    }
    check(lift_ok && cur_c == 25ULL,
          "Guard-page lift_one_stack exact 25 cells for Sphere(5)/Sphere(3), zero OOB");

    /* Verify lift_one_stack returns ERR_CERT_FAIL (6) when midpoint hits surface (sa == 0) */
    BrepVkcad3dZRoot bad_zr[2] = { { -5, 0 }, { -1, 0 } }; /* mid z = -3 on Sphere(3) at (0,0)! */
    gp_zst[4].roots = bad_zr; gp_zst[4].n_roots = 2;
    u64 rc_lbad = leanqbe_brep_vkcad3d_lift_one_stack(gp_lctx, 4, 0);
    check(rc_lbad == BREP_VKCAD3D_ERR_CERT_FAIL,
          "lift_one_stack returns ERR_CERT_FAIL (6) when interior midpoint hits surface (sa/sb==0)");
    gp_zst[4].roots = (const BrepVkcad3dZRoot *)ga_zr4.ptr; gp_zst[4].n_roots = 4;
    /* Re-lift clean state for stages 5 & 6 */
    cur_c = 0;
    for (u64 b = 0; b < 9; b++) {
        (void)leanqbe_brep_vkcad3d_lift_one_stack(gp_lctx, b, cur_c);
        cur_c += gp_lctx->last_stack_len;
    }

    /* 5. build_adjs_and_sheets on right-aligned buffers (exact 8 sheets, 16 adjs) */
    GuardAlloc ga_adj  = guard_alloc(16 * sizeof(BrepAtotalCadAdj), 8);
    GuardAlloc ga_sh   = guard_alloc(8 * sizeof(BrepAtotalSheet), 8);
    GuardAlloc ga_aso  = guard_alloc(sizeof(BrepVkcad3dAdjSheetOut), 8);
    BrepVkcad3dAdjSheetOut *gp_aso = (BrepVkcad3dAdjSheetOut *)ga_aso.ptr;
    memset(gp_aso, 0, sizeof(*gp_aso));
    gp_aso->adjs = (BrepAtotalCadAdj *)ga_adj.ptr; gp_aso->adjs_cap = 16;
    gp_aso->sheets = (BrepAtotalSheet *)ga_sh.ptr; gp_aso->sheets_cap = 8;
    u64 rc_as = leanqbe_brep_vkcad3d_build_adjs_and_sheets(
        (const BrepAtotalBaseCell2D *)ga_base.ptr, 9,
        (const BrepAtotalCadCell3 *)ga_c3.ptr, 25, gp_aso);
    check(rc_as == BREP_VKCAD3D_OK && gp_aso->n_adjs == 16ULL && gp_aso->n_sheets == 8ULL,
          "Guard-page build_adjs_and_sheets exact 16 adjs & 8 sheets, zero OOB");

    /* 6. regularize_and_extract on right-aligned buffers (DIFF: all 8 sheets survive!) */
    GuardAlloc ga_rin  = guard_alloc(sizeof(BrepVkcad3dRegIn), 8);
    GuardAlloc ga_rout = guard_alloc(sizeof(BrepVkcad3dRegOut), 8);
    GuardAlloc ga_bf   = guard_alloc(8 * sizeof(BrepAtotalBndFace), 8);
    BrepVkcad3dRegIn *gp_rin = (BrepVkcad3dRegIn *)ga_rin.ptr;
    BrepVkcad3dRegOut *gp_rout = (BrepVkcad3dRegOut *)ga_rout.ptr;
    memset(gp_rin, 0, sizeof(*gp_rin)); memset(gp_rout, 0, sizeof(*gp_rout));
    gp_rin->adjs = (const BrepAtotalCadAdj *)ga_adj.ptr; gp_rin->n_adjs = 16;
    gp_rin->sheets = (const BrepAtotalSheet *)ga_sh.ptr; gp_rin->n_sheets = 8;
    gp_rin->op = BREP_VKAB_OP_DIFF;
    gp_rout->bnd_faces = (BrepAtotalBndFace *)ga_bf.ptr; gp_rout->bnd_cap = 8;
    u64 rc_reg = leanqbe_brep_vkcad3d_regularize_and_extract(
        (const BrepAtotalBaseCell2D *)ga_base.ptr, 9,
        (BrepAtotalCadCell3 *)ga_c3.ptr, 25, gp_rin, gp_rout);
    check(rc_reg == BREP_VKCAD3D_OK && gp_rout->n_bnd == 8ULL,
          "Guard-page regularize_and_extract exact 8 DIFF boundary faces, zero OOB");

    /* 7. build_and_regularize top-level end-to-end guard-page probe */
    GuardAlloc ga_tw0  = guard_alloc(1 * sizeof(BrepAtotalPinchTwin), 8);
    GuardAlloc ga_pctx = guard_alloc(sizeof(BrepVkcad3dPipelineCtx), 8);
    gp_rout->twins = (BrepAtotalPinchTwin *)ga_tw0.ptr; gp_rout->twins_cap = 1;
    BrepVkcad3dPipelineCtx *gp_pctx = (BrepVkcad3dPipelineCtx *)ga_pctx.ptr;
    memset(gp_pctx, 0, sizeof(*gp_pctx));
    gp_pctx->fibers = (const BrepVkcad3dFiber2DIn *)ga_fib.ptr; gp_pctx->n_fibers = 1;
    gp_pctx->lift_ctx = gp_lctx; gp_pctx->as_out = gp_aso;
    gp_pctx->reg_in = gp_rin; gp_pctx->reg_out = gp_rout;
    gp_pctx->samples_buf = (BrepVkcad3dBaseSample2D *)ga_samp.ptr; gp_pctx->base_cap = 9;
    gp_pctx->op = BREP_VKAB_OP_DIFF; gp_pctx->flags = BREP_VKCAD3D_CTX_ACTIVE;
    u64 rc_bar = leanqbe_brep_vkcad3d_build_and_regularize(gp_pctx);
    check(rc_bar == BREP_VKCAD3D_OK && gp_pctx->n_base_out == 9ULL &&
          gp_pctx->n_cells_out == 25ULL && gp_rout->n_bnd == 8ULL,
          "Guard-page build_and_regularize exact Sphere(5) DIFF Sphere(3), zero OOB");
    guard_free(ga_pctx); guard_free(ga_tw0); guard_free(ga_bf);
    guard_free(ga_rout); guard_free(ga_rin); guard_free(ga_aso);
    guard_free(ga_sh); guard_free(ga_adj); guard_free(ga_lctx);
    guard_free(ga_sgnt); guard_free(ga_ptt); guard_free(ga_scr);
    guard_free(ga_c3); guard_free(ga_zst); guard_free(ga_zr2);
    guard_free(ga_zr4); guard_free(ga_nb); guard_free(ga_samp);
    guard_free(ga_base); guard_free(ga_fib); guard_free(ga_yv);
    guard_free(ga_ndb); guard_free(ga_nda); guard_free(ga_sfb);
    guard_free(ga_sfa); guard_free(ga_solb); guard_free(ga_sola);

    /* 8. Guard-page probe on verify_pinch_and_stars (4-sheet pinch + d=3 vertex star) */
    GuardAlloc ga_vc3 = guard_alloc(4 * sizeof(BrepAtotalCadCell3), 8);
    GuardAlloc ga_vsh = guard_alloc(2 * sizeof(BrepAtotalSheet), 8);
    GuardAlloc ga_vbr = guard_alloc(1 * sizeof(BrepAtotalBranch), 8);
    GuardAlloc ga_vsc = guard_alloc(4 * sizeof(BrepAtotalJetSector), 8);
    GuardAlloc ga_vvt = guard_alloc(1 * sizeof(BrepAtotalVertStar), 8);
    GuardAlloc ga_vin = guard_alloc(4 * sizeof(BrepAtotalVertIncid), 8);
    GuardAlloc ga_vri = guard_alloc(sizeof(BrepVkcad3dRegIn), 8);
    GuardAlloc ga_vro = guard_alloc(sizeof(BrepVkcad3dRegOut), 8);
    GuardAlloc ga_vtw = guard_alloc(4 * sizeof(BrepAtotalPinchTwin), 8);
    memset(ga_vc3.ptr, 0, 4 * sizeof(BrepAtotalCadCell3));
    memset(ga_vsh.ptr, 0, 2 * sizeof(BrepAtotalSheet));
    memset(ga_vbr.ptr, 0, 1 * sizeof(BrepAtotalBranch));
    memset(ga_vsc.ptr, 0, 4 * sizeof(BrepAtotalJetSector));
    memset(ga_vvt.ptr, 0, 1 * sizeof(BrepAtotalVertStar));
    memset(ga_vin.ptr, 0, 4 * sizeof(BrepAtotalVertIncid));
    memset(ga_vri.ptr, 0, sizeof(BrepVkcad3dRegIn));
    memset(ga_vro.ptr, 0, sizeof(BrepVkcad3dRegOut));
    BrepAtotalCadCell3 *vc3 = (BrepAtotalCadCell3 *)ga_vc3.ptr;
    for (u32 i = 0; i < 4; i++) {
        vc3[i].cell_id = i; vc3[i].keep_3d = (i % 2u == 0u) ? 1u : 0u;
        vc3[i].flags = BREP_ATOTAL_FLAG_ACTIVE;
    }
    BrepAtotalSheet *vsh = (BrepAtotalSheet *)ga_vsh.ptr;
    vsh[0] = (BrepAtotalSheet){ 0, 0, 0, 0, 1, 1, 1u, 0 };
    vsh[1] = (BrepAtotalSheet){ 1, 2, 0, 2, 3, 2, 1u, 0 };
    BrepAtotalBranch *vbr = (BrepAtotalBranch *)ga_vbr.ptr;
    vbr[0].branch_id = 0; vbr[0].sector_first = 0; vbr[0].sector_deg = 4;
    vbr[0].v0 = 0; vbr[0].v1 = 0; vbr[0].flags = 1u;
    BrepAtotalJetSector *vsc = (BrepAtotalJetSector *)ga_vsc.ptr;
    const i64 vtx[4] = { 1, 0, -1, 0 };
    const i64 vty[4] = { 0, 1, 0, -1 };
    for (u32 k = 0; k < 4; k++) {
        vsc[k].tx = vtx[k]; vsc[k].ty = vty[k]; vsc[k].jet_ord = 1;
        vsc[k].cell_below = k; vsc[k].cell_above = (k + 1u) % 4u;
        vsc[k].face_id = 100u + k; vsc[k].branch_id = 0;
    }
    BrepAtotalVertStar *vvt = (BrepAtotalVertStar *)ga_vvt.ptr;
    vvt[0].vert_id = 0; vvt[0].surf_valence = 3; vvt[0].inc_first = 0;
    vvt[0].inc_count = 4; vvt[0].vert_kind = 1; vvt[0].flags = BREP_ATOTAL_FLAG_ACTIVE;
    BrepAtotalVertIncid *vin = (BrepAtotalVertIncid *)ga_vin.ptr;
    vin[0].vert_id = 0; vin[0].branch_id = 0; vin[0].sheet_id = 0;
    vin[0].dir_in = 0; vin[0].pair_idx = 1; vin[0].flags = 1u;
    vin[1].vert_id = 0; vin[1].branch_id = 0; vin[1].sheet_id = 0;
    vin[1].dir_in = 1; vin[1].pair_idx = 0; vin[1].flags = 1u;
    vin[2].vert_id = 0; vin[2].branch_id = 0; vin[2].sheet_id = 1;
    vin[2].dir_in = 0; vin[2].pair_idx = 3; vin[2].flags = 1u;
    vin[3].vert_id = 0; vin[3].branch_id = 0; vin[3].sheet_id = 1;
    vin[3].dir_in = 1; vin[3].pair_idx = 2; vin[3].flags = 1u;
    BrepVkcad3dRegIn *vri = (BrepVkcad3dRegIn *)ga_vri.ptr;
    vri->sheets = vsh; vri->n_sheets = 2; vri->branches = vbr; vri->n_branches = 1;
    vri->sectors = vsc; vri->n_sectors = 4; vri->verts = vvt; vri->n_verts = 1;
    vri->incids = vin; vri->n_incids = 4;
    BrepVkcad3dRegOut *vro = (BrepVkcad3dRegOut *)ga_vro.ptr;
    vro->twins = (BrepAtotalPinchTwin *)ga_vtw.ptr; vro->twins_cap = 4;
    u64 rc_vps = leanqbe_brep_vkcad3d_verify_pinch_and_stars(vc3, 4, vri, vro);
    check(rc_vps == BREP_VKCAD3D_OK && vro->n_twins == 4ULL,
          "Guard-page verify_pinch_and_stars exact 4 twins + d=3 star, zero OOB");
    guard_free(ga_vtw); guard_free(ga_vro); guard_free(ga_vri); guard_free(ga_vin);
    guard_free(ga_vvt); guard_free(ga_vsc); guard_free(ga_vbr); guard_free(ga_vsh);
    guard_free(ga_vc3);

    /* 9. Guard-page probe on promote_poly_to_pbt (all 19 input/output structs right-aligned!) */
    GuardAlloc ga_pv   = guard_alloc(3 * sizeof(BrepVkcad3dPolyVert), 8);
    GuardAlloc ga_ps   = guard_alloc(1 * sizeof(BrepVkcad3dPolySurf), 8);
    GuardAlloc ga_pf   = guard_alloc(1 * sizeof(BrepVkcad3dPolyFace), 8);
    GuardAlloc ga_plp  = guard_alloc(1 * sizeof(BrepVkcad3dPolyLoop), 8);
    GuardAlloc ga_phe  = guard_alloc(3 * sizeof(BrepVkcad3dPolyHe), 8);
    GuardAlloc ga_phdr = guard_alloc(sizeof(BrepVkcad3dPolyHdr), 8);
    GuardAlloc ga_pbf  = guard_alloc(sizeof(BrepVkcad3dPolyBufs), 8);
    GuardAlloc ga_bsp  = guard_alloc(3 * sizeof(BrepVkcad3dBspNode), 8);
    GuardAlloc ga_pin  = guard_alloc(sizeof(BrepVkcad3dPromoteIn), 8);
    GuardAlloc ga_lim  = guard_alloc(32 * sizeof(u64), 8);
    GuardAlloc ga_tnm  = guard_alloc(sizeof(BrepVkcad3dPbtNum), 8);
    GuardAlloc ga_ar   = guard_alloc(sizeof(BrepVkcad3dPbtArena), 8);
    GuardAlloc ga_ppv  = guard_alloc(3 * sizeof(BrepVkcad3dPbtHomPt), 8);
    GuardAlloc ga_pev  = guard_alloc(4 * sizeof(BrepVkcad3dPbtNum), 8);
    GuardAlloc ga_ppt  = guard_alloc(sizeof(BrepVkcad3dPbtPoly), 8);
    GuardAlloc ga_pbc  = guard_alloc(sizeof(BrepVkcad3dPbtCtx), 8);
    GuardAlloc ga_ppl  = guard_alloc(2 * sizeof(BrepVkcad3dPbtPlane), 8);
    GuardAlloc ga_ppn  = guard_alloc(3 * sizeof(BrepVkcad3dPbtBspNode), 8);
    GuardAlloc ga_ppp  = guard_alloc(1 * sizeof(BrepVkcad3dPbtPoly), 8);
    GuardAlloc ga_pout = guard_alloc(sizeof(BrepVkcad3dPromoteOut), 8);
    ((BrepVkcad3dPolyVert *)ga_pv.ptr)[0] = (BrepVkcad3dPolyVert){ 0, 0, 0, 1 };
    ((BrepVkcad3dPolyVert *)ga_pv.ptr)[1] = (BrepVkcad3dPolyVert){ 10, 0, 0, 1 };
    ((BrepVkcad3dPolyVert *)ga_pv.ptr)[2] = (BrepVkcad3dPolyVert){ 0, 10, 0, 1 };
    ((BrepVkcad3dPolySurf *)ga_ps.ptr)[0] = (BrepVkcad3dPolySurf){ 0, 0, 0, 1, 0, -1, 0, 0 };
    ((BrepVkcad3dPolyFace *)ga_pf.ptr)[0] = (BrepVkcad3dPolyFace){ 0, 0, 1, 0 };
    ((BrepVkcad3dPolyLoop *)ga_plp.ptr)[0] = (BrepVkcad3dPolyLoop){ 0, 0, 3, 0 };
    ((BrepVkcad3dPolyHe *)ga_phe.ptr)[0] = (BrepVkcad3dPolyHe){ 0, 1, 0, 1, 2, 0 };
    ((BrepVkcad3dPolyHe *)ga_phe.ptr)[1] = (BrepVkcad3dPolyHe){ 1, 2, 0, 2, 0, 0 };
    ((BrepVkcad3dPolyHe *)ga_phe.ptr)[2] = (BrepVkcad3dPolyHe){ 2, 0, 0, 0, 1, 0 };
    *(BrepVkcad3dPolyHdr *)ga_phdr.ptr = (BrepVkcad3dPolyHdr){ 3, 1, 1, 1, 3, 1, 1, 0 };
    *(BrepVkcad3dPolyBufs *)ga_pbf.ptr = (BrepVkcad3dPolyBufs){
        (const BrepVkcad3dPolyVert *)ga_pv.ptr, 3, (const BrepVkcad3dPolySurf *)ga_ps.ptr, 1,
        (const BrepVkcad3dPolyFace *)ga_pf.ptr, 1, (const BrepVkcad3dPolyLoop *)ga_plp.ptr, 1,
        (const BrepVkcad3dPolyHe *)ga_phe.ptr, 3
    };
    ((BrepVkcad3dBspNode *)ga_bsp.ptr)[0] = (BrepVkcad3dBspNode){ 1, 0, 0, -5, 0, 0, 1, 2 };
    ((BrepVkcad3dBspNode *)ga_bsp.ptr)[1] = (BrepVkcad3dBspNode){ 0, 0, 0, 0, 1, 1, 0, 0 };
    ((BrepVkcad3dBspNode *)ga_bsp.ptr)[2] = (BrepVkcad3dBspNode){ 0, 0, 0, 0, 1, 0, 0, 0 };
    *(BrepVkcad3dPromoteIn *)ga_pin.ptr = (BrepVkcad3dPromoteIn){
        (const BrepVkcad3dPolyHdr *)ga_phdr.ptr, (const BrepVkcad3dPolyBufs *)ga_pbf.ptr,
        (const BrepVkcad3dBspNode *)ga_bsp.ptr, 3, 1, 0
    };
    *(BrepVkcad3dPbtArena *)ga_ar.ptr = (BrepVkcad3dPbtArena){
        (u64 *)ga_lim.ptr, 0, 32, (BrepVkcad3dPbtNum *)ga_tnm.ptr
    };
    *(BrepVkcad3dPbtCtx *)ga_pbc.ptr = (BrepVkcad3dPbtCtx){
        (BrepVkcad3dPbtArena *)ga_ar.ptr, (BrepVkcad3dPbtHomPt *)ga_ppv.ptr, 0, 3,
        (BrepVkcad3dPbtNum *)ga_pev.ptr, 4, (BrepVkcad3dPbtPoly *)ga_ppt.ptr, 0
    };
    *(BrepVkcad3dPromoteOut *)ga_pout.ptr = (BrepVkcad3dPromoteOut){
        (BrepVkcad3dPbtCtx *)ga_pbc.ptr, (BrepVkcad3dPbtPlane *)ga_ppl.ptr, 2, 0,
        (BrepVkcad3dPbtBspNode *)ga_ppn.ptr, 3, (BrepVkcad3dPbtPoly *)ga_ppp.ptr, 1, 0, 0
    };
    u64 rc_pr = leanqbe_brep_vkcad3d_promote_poly_to_pbt(
        (const BrepVkcad3dPromoteIn *)ga_pin.ptr, (BrepVkcad3dPromoteOut *)ga_pout.ptr);
    check(rc_pr == BREP_VKCAD3D_OK &&
          ((BrepVkcad3dPromoteOut *)ga_pout.ptr)->n_planes == 2ULL &&
          ((BrepVkcad3dPromoteOut *)ga_pout.ptr)->n_polys == 1ULL &&
          ((BrepVkcad3dPbtCtx *)ga_pbc.ptr)->v_len == 3ULL,
          "Guard-page promote_poly_to_pbt exact 2 planes/3 nodes/1 poly/3 hom-pts, zero OOB");
    guard_free(ga_pout); guard_free(ga_ppp); guard_free(ga_ppn); guard_free(ga_ppl);
    guard_free(ga_pbc); guard_free(ga_ppt); guard_free(ga_pev); guard_free(ga_ppv);
    guard_free(ga_ar); guard_free(ga_tnm); guard_free(ga_lim); guard_free(ga_pin);
    guard_free(ga_bsp); guard_free(ga_pbf); guard_free(ga_phdr); guard_free(ga_phe);
    guard_free(ga_plp); guard_free(ga_pf); guard_free(ga_ps); guard_free(ga_pv);

    /* NULL / malformed fail-closed checks across all pointer-taking symbols */
    check(leanqbe_brep_vkcad3d_check_surf(NULL) == BREP_VKCAD3D_ERR_DEGENERATE, "NULL check_surf -> 3");
    check(leanqbe_brep_vkcad3d_eval_surf_sign_q(NULL, 0, 0, 0, 1, 0) == BREP_VKCAD3D_EVAL_ERR,
          "NULL eval_surf_sign_q -> EVAL_ERR");
    check(leanqbe_brep_vkcad3d_classify_csg_q(NULL, NULL, NULL, 0, NULL) == 3, "NULL classify_csg_q -> 3");
    check(leanqbe_brep_vkcad3d_project_z_pair(NULL, NULL, NULL, 0, NULL) == 3, "NULL project_z_pair -> 3");
    check(leanqbe_brep_vkcad3d_collect_x_events(NULL, NULL, NULL, 0, NULL) == 3, "NULL collect_x_events -> 3");
    check(leanqbe_brep_vkcad3d_sort_dedup_events(NULL) == 3, "NULL sort_dedup_events -> 3");
    check(leanqbe_brep_vkcad3d_build_base_2d(NULL, 0, NULL, NULL, 0, NULL) == 3, "NULL build_base_2d -> 3");
    check(leanqbe_brep_vkcad3d_lift_one_stack(NULL, 0, 0) == 3, "NULL lift_one_stack -> 3");
    check(leanqbe_brep_vkcad3d_build_adjs_and_sheets(NULL, 0, NULL, 0, NULL) == 6,
          "NULL build_adjs_and_sheets -> 6");
    check(leanqbe_brep_vkcad3d_regularize_and_extract(NULL, 0, NULL, 0, NULL, NULL) == 6,
          "NULL regularize_and_extract -> 6");
    check(leanqbe_brep_vkcad3d_verify_pinch_and_stars(NULL, 0, NULL, NULL) == 6,
          "NULL verify_pinch_and_stars -> 6");
    check(leanqbe_brep_vkcad3d_build_and_regularize(NULL) == 3, "NULL build_and_regularize -> 3");
    check(leanqbe_brep_vkcad3d_check_convex_containment(NULL, NULL, 0) == 3,
          "NULL check_convex_containment -> 3");
    check(leanqbe_brep_vkcad3d_promote_poly_to_pbt(NULL, NULL) == 3, "NULL promote_poly_to_pbt -> 3");
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(NULL, 0, NULL, 0, 0) == 6,
          "NULL check_2d_loop_simple -> 6");
}

int main(void) {
    printf("=== Wave G4 NativeBRepVKernelCad3D Live Silicon E2E Suite ===\n");
    test_bench1_core_and_csg();
    test_bench2_to_5_cad_booleans();
    test_bench6_pinch_and_stars();
    test_bench7_convex_containment();
    test_bench8_promote_poly_to_pbt();
    test_bench9_2d_loop_simple();
    test_bench10_guard_pages_and_fail_closed();
    printf("=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#endif
