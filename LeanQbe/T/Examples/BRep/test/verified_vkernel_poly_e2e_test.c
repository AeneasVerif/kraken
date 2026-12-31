/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V1a Zero-Unverified-C11 End-to-End Live Silicon + FreeCAD 1.1.3 Test Suite
 * (`verified_vkernel_poly_e2e_test.c`):
 *
 * Linked EXCLUSIVELY against verified SysV x86-64 machine-code object files:
 *   - verified_brep_profile_prod_x64.o
 *   - verified_brep_xform_prod_x64.o
 *   - verified_brep_minkowski_prod_x64.o
 *   - verified_brep_bsp3d_x64.o
 *   - verified_brep_poly_bool_total_x64.o
 *   - verified_brep_vkernel_poly_x64.o
 *   - verified_brep_step_export_x64.o
 *   - verified_brep_step_verify_x64.o
 * ZERO `brep_exact_core.c`, ZERO unverified producer `.inc`, ZERO OCCT linked!
 */
#define BREP_LINK_VERIFIED_X64_PROFILE_PROD     1
#define BREP_LINK_VERIFIED_X64_XFORM_PROD       1
#define BREP_LINK_VERIFIED_X64_MINKP            1
#define BREP_LINK_VERIFIED_X64_BSP3D            1
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL  1
#define BREP_LINK_VERIFIED_X64_VKERNEL_POLY     1
#define BREP_LINK_VERIFIED_X64_STEP_V2          1

#include "brep_vkernel_poly_proto.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_checks = 0;
static int g_fails = 0;
static const char *g_step_dir = NULL;

typedef struct {
    char   name[64];
    char   path[512];
    double expected_volume;
    int    expected_solids;
    int    expected_shells;
} StepManifestCase;

static StepManifestCase g_manifest[32];
static int g_n_manifest = 0;

#define CHECK(cond) do { \
    g_checks++; \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, #cond); \
        g_fails++; \
    } \
} while (0)

/* ============================================================================
 * Arena & STEP v2 + StepVerify --strict Helper
 * ============================================================================ */

typedef struct {
    VkPolyVert verts[512];
    VkPolySurf surfs[512];
    VkPolyFace faces[512];
    VkPolyLoop loops[512];
    VkPolyHe   hes[2048];
    VkPolyShellHdr  hdr;
    VkPolyShellBufs bufs;
} VkShellArena;

static void shell_arena_init(VkShellArena *a) {
    memset(a, 0, sizeof(*a));
    a->bufs.verts = a->verts; a->bufs.verts_cap = 512ULL;
    a->bufs.surfs = a->surfs; a->bufs.surfs_cap = 512ULL;
    a->bufs.faces = a->faces; a->bufs.faces_cap = 512ULL;
    a->bufs.loops = a->loops; a->bufs.loops_cap = 512ULL;
    a->bufs.hes   = a->hes;   a->bufs.hes_cap   = 2048ULL;
}

typedef struct {
    uint64_t    face_pool[2048];
    uint64_t    stk_node[256];
    uint64_t    stk_start[256];
    uint64_t    stk_len[256];
    VkPolyPt2   ear_pts[512];
    VkPolyLoop2 ear_loops[64];
    uint64_t    ear_vids[512];
    uint64_t    ear_ring[1024];
    uint64_t    ear_ho[64];
    uint64_t    ear_hr[64];
    VkPolyTri2  ear_tris[1024];
    VkPolyEarOut ear_out;
    VkPolyBspWork work;
} VkBspArena;

static void bsp_arena_init(VkBspArena *b) {
    memset(b, 0, sizeof(*b));
    b->ear_out.ring = b->ear_ring; b->ear_out.ring_cap = 1024ULL;
    b->ear_out.hole_order = b->ear_ho; b->ear_out.hole_rm = b->ear_hr;
    b->ear_out.hole_cap = 64ULL;
    b->ear_out.tris = b->ear_tris; b->ear_out.tris_cap = 1024ULL;
    b->work.face_pool = b->face_pool; b->work.pool_cap = 2048ULL;
    b->work.stk_node = b->stk_node; b->work.stk_start = b->stk_start;
    b->work.stk_len = b->stk_len; b->work.stk_cap = 256ULL;
    b->work.ear_pts = b->ear_pts; b->work.ear_loops = b->ear_loops;
    b->work.ear_vids = b->ear_vids; b->work.ear_out = &b->ear_out;
    b->work.ear_pts_cap = 512ULL; b->work.ear_loops_cap = 64ULL;
}

static void export_and_verify_step(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                                   uint64_t step_flags, const char *name,
                                   double expected_vol, int exp_solids, int exp_shells) {
    static BrepStepVert s_verts[512];
    static BrepStepEdge s_edges[1024];
    static BrepStepHe   s_hes[2048];
    static BrepStepLoop s_loops[512];
    static BrepStepFace s_faces[512];
    static uint64_t     s_map[2048];
    static uint8_t      step_bytes[262144];
    static BrepStepVSlot v_slots[16384];

    VkPolyStepPackBufs sb;
    sb.verts = s_verts; sb.verts_cap = 512ULL;
    sb.edges = s_edges; sb.edges_cap = 1024ULL;
    sb.hes = s_hes; sb.hes_cap = 2048ULL;
    sb.loops = s_loops; sb.loops_cap = 512ULL;
    sb.faces = s_faces; sb.faces_cap = 512ULL;
    sb.he_edge_map = s_map; sb.he_edge_cap = 2048ULL;

    BrepStepDesc desc;
    memset(&desc, 0, sizeof(desc));
    CHECK(leanqbe_brep_vk_pack_step_export_v2(hdr, bufs, &sb, step_flags, &desc) == BREP_OK);
    CHECK(leanqbe_brep_step_validate_verts_edges(&desc) == BREP_OK);
    CHECK(leanqbe_brep_step_validate_topo(&desc) == BREP_OK);
    CHECK(leanqbe_brep_step_validate_loops(&desc) == BREP_OK);

    uint64_t out_len = 0ULL;
    CHECK(leanqbe_brep_step_export_canonical(&desc, step_bytes, sizeof(step_bytes), &out_len) ==
          BREP_OK);
    CHECK(out_len > 100ULL);

    memset(v_slots, 0, sizeof(v_slots));
    BrepStepVerifyDesc vd;
    vd.buf = step_bytes;
    vd.len = out_len;
    vd.slots = v_slots;
    vd.max_slots = 16384ULL;
    vd.flags = BREP_STEPV_FLAG_STRICT;
    vd.err_code = 999ULL;
    uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
    CHECK(vrc == BREP_OK && vd.err_code == 0ULL);

    if (g_step_dir && g_n_manifest < 32) {
        StepManifestCase *mc = &g_manifest[g_n_manifest++];
        snprintf(mc->name, sizeof(mc->name), "%s", name);
        snprintf(mc->path, sizeof(mc->path), "%s/%s.step", g_step_dir, name);
        mc->expected_volume = expected_vol;
        mc->expected_solids = exp_solids;
        mc->expected_shells = exp_shells;
        FILE *fp = fopen(mc->path, "wb");
        CHECK(fp != NULL);
        if (fp) {
            CHECK(fwrite(step_bytes, 1u, (size_t)out_len, fp) == (size_t)out_len);
            fclose(fp);
        }
    }
}

/* Helper: produce a planar extruded VkPolyShell via verified ProfileProd + VKernelPoly. */
static void make_extruded_shell(const BrepProfLoop *loops, uint64_t n_loops,
                                const BrepProfSeg *segs, uint64_t n_segs,
                                int64_t z0, int64_t z1, VkShellArena *out) {
    static BrepProfVert3 pv[512];
    static BrepProfSurf  ps[512];
    static BrepProfFace  pf[512];
    static BrepProfHe    ph[2048];
    BrepProfInput inp = { loops, n_loops, segs, n_segs };
    BrepProfExtrudeParams ext = { z0, z1, 100ULL, 101ULL };
    BrepProfOutBufs pb = { pv, 512ULL, ps, 512ULL, pf, 512ULL, ph, 2048ULL };
    BrepProfCounts pc;
    memset(&pc, 0, sizeof(pc));
    CHECK(leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc) == BREP_OK);
    CHECK(leanqbe_brep_prof_check_shell_watertight(ph, pc.n_hes, pc.n_verts, pc.n_faces) ==
          BREP_OK);
    shell_arena_init(out);
    CHECK(leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &out->bufs, &out->hdr) == BREP_OK);
    CHECK(leanqbe_brep_vk_check_shell_wf(&out->hdr, &out->bufs) == BREP_OK);
}

static void make_box_shell(int64_t x0, int64_t x1, int64_t y0, int64_t y1,
                           int64_t z0, int64_t z1, VkShellArena *out) {
    BrepProfSeg segs[4] = {
        { BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL },
        { BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL },
        { BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL },
        { BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL }
    };
    BrepProfLoop lp = { 0ULL, 4ULL, 0ULL, 1ULL };
    make_extruded_shell(&lp, 1ULL, segs, 4ULL, z0, z1, out);
}

/* ============================================================================
 * Suite 1: Multi-Loop Holed Prism (ProfileProd -> VKernelPoly -> Earclip -> STEP)
 * ============================================================================ */

static void test_suite1_holed_prism(void) {
    /* Outer CCW [0,10]x[0,10], inner CW hole [3,7]x[3,7], extruded z in [0,10]. */
    BrepProfSeg segs[8] = {
        { BREP_PPROD_SEG_LINE,  0,  0, 10,  0, 0, 0, 1ULL },
        { BREP_PPROD_SEG_LINE, 10,  0, 10, 10, 0, 0, 2ULL },
        { BREP_PPROD_SEG_LINE, 10, 10,  0, 10, 0, 0, 3ULL },
        { BREP_PPROD_SEG_LINE,  0, 10,  0,  0, 0, 0, 4ULL },
        /* CW hole [3,7]x[3,7]: (3,3)->(3,7)->(7,7)->(7,3) */
        { BREP_PPROD_SEG_LINE,  3,  3,  3,  7, 0, 0, 5ULL },
        { BREP_PPROD_SEG_LINE,  3,  7,  7,  7, 0, 0, 6ULL },
        { BREP_PPROD_SEG_LINE,  7,  7,  7,  3, 0, 0, 7ULL },
        { BREP_PPROD_SEG_LINE,  7,  3,  3,  3, 0, 0, 8ULL }
    };
    BrepProfLoop loops[2] = {
        { 0ULL, 4ULL, 0ULL, 10ULL },
        { 4ULL, 4ULL, 1ULL, 11ULL }
    };
    static VkShellArena sh;
    make_extruded_shell(loops, 2ULL, segs, 8ULL, 0LL, 10LL, &sh);
    CHECK(sh.hdr.n_verts == 16ULL);
    CHECK(sh.hdr.n_faces == 10ULL);
    CHECK(sh.hdr.n_loops == 12ULL);
    CHECK(sh.hdr.n_hes == 48ULL);

    /* Exact Green-Gauss 6*Vol = 6 * (1000 - 160) = 5040! */
    VkPolyI128 vol6;
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&sh.hdr, &sh.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && vol6.lo == 5040ULL);

    /* Exact Eberly hole-bridging & ear-clipping on the holed face: area = 100 - 16 = 84! */
    VkPolyPt2 pts2[8] = {
        {0, 0}, {10, 0}, {10, 10}, {0, 10},
        {3, 3}, {3, 7}, {7, 7}, {7, 3}
    };
    VkPolyLoop2 lps2[2] = { {0ULL, 4ULL}, {4ULL, 4ULL} };
    uint64_t ring[64], ho[8], hr[8];
    VkPolyTri2 tris[64];
    VkPolyEarOut eo = { ring, 64ULL, ho, hr, 8ULL, tris, 64ULL, 0ULL, 0LL, 0ULL };
    CHECK(leanqbe_brep_vk_bridge_and_earclip_face(pts2, 8ULL, lps2, 2ULL, &eo) == BREP_OK);
    CHECK(eo.n_tris == 8ULL);
    CHECK(eo.total_area2 == 168LL); /* 2 * (100 - 16) = 168 */
    for (uint64_t t = 0; t < eo.n_tris; t++) {
        int64_t a2 = leanqbe_brep_vk_orient2d(
            pts2[tris[t].i0].u, pts2[tris[t].i0].v,
            pts2[tris[t].i1].u, pts2[tris[t].i1].v,
            pts2[tris[t].i2].u, pts2[tris[t].i2].v);
        CHECK(a2 > 0LL);
    }

    /* Non-convex holed prism -> verified Bsp3D! */
    static VkBspArena ba;
    static BrepBsp3DNode bsp_nodes[128];
    bsp_arena_init(&ba);
    BrepBsp3DBuf bsp_buf = { bsp_nodes, 128ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_vk_shell_to_bsp(&sh.hdr, &sh.bufs, &ba.work, &bsp_buf) == BREP_OK);
    CHECK(leanqbe_brep_bsp3d_check_tree_wf(bsp_nodes, bsp_buf.count) == BREP_OK);
    CHECK(leanqbe_brep_vk_bsp_eval_inf(bsp_nodes, bsp_buf.count) == 0ULL);
    /* (1, 1, 5) IN wall, (5, 5, 5) OUT inside hole, (20, 5, 5) OUT exterior! */
    CHECK(leanqbe_brep_bsp3d_point_in_tree(bsp_nodes, bsp_buf.count, 1, 1, 5) == BREP_BSP3D_IN);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(bsp_nodes, bsp_buf.count, 5, 5, 5) == BREP_BSP3D_OUT);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(bsp_nodes, bsp_buf.count, 20, 5, 5) == BREP_BSP3D_OUT);

    /* Export AP214 Ed.3 & AP242 via verified STEP v2 + verify --strict! */
    export_and_verify_step(&sh.hdr, &sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_01_holed_prism_ap214", 840.0, 1, 1);
    export_and_verify_step(&sh.hdr, &sh.bufs, BREP_STEP_FLAG_AP242,
                           "v1a_01b_holed_prism_ap242", 840.0, 1, 1);
    printf("  [PASS] Suite 1: Multi-loop holed prism (area=84, vol=840, BSP+AP214+AP242)\n");
}

/* ============================================================================
 * Suite 2: Diagonal Mirror (det = -1) + 3-Copy Linear Array (XformProd)
 * ============================================================================ */

static void test_suite2_mirror_and_array(void) {
    static VkShellArena base, mir_sh, arr_sh;
    make_box_shell(0, 10, 0, 5, 0, 8, &base); /* vol = 400 */

    static BrepXformVert  xv_in[64], xv_out[256];
    static BrepXformPlane xp_in[64], xp_out[256];
    static BrepXformHe    xh_in[256], xh_out[1024];
    VkPolyXformPackBufs xpb = { xv_in, 64ULL, xp_in, 64ULL, xh_in, 256ULL };
    BrepXformShellIn xin;
    CHECK(leanqbe_brep_vk_to_xform_in(&base.hdr, &base.bufs, &xpb, &xin) == BREP_OK);

    /* Diagonal mirror across x - y = 0 (det = -1, s = 2 -> swaps x and y!). */
    BrepXformMat3 mat;
    int64_t det_s = 0;
    CHECK(leanqbe_brep_xform_make_mirror_plane(1LL, -1LL, 0LL, 0LL, &mat) == BREP_OK);
    CHECK(leanqbe_brep_xform_check_ortho_mat(&mat, &det_s) == BREP_OK && det_s == -1LL);

    BrepXformShellOut xout;
    memset(&xout, 0, sizeof(xout));
    xout.verts = xv_out; xout.cap_verts = 256ULL;
    xout.planes = xp_out; xout.cap_faces = 256ULL;
    xout.hes = xh_out; xout.cap_he = 1024ULL;
    CHECK(leanqbe_brep_xform_produce_shell(&xin, &mat, 0ULL, &xout) == BREP_OK);
    CHECK(xout.det_sign == -1LL);

    shell_arena_init(&mir_sh);
    CHECK(leanqbe_brep_vk_from_xform_out(&xout, &base.hdr, &base.bufs, &mir_sh.bufs,
                                         &mir_sh.hdr) == BREP_OK);
    /* Verify positive signed volume after det = -1 reversal (vol6 = 6 * 400 = 2400). */
    VkPolyI128 vol6;
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&mir_sh.hdr, &mir_sh.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && vol6.lo == 2400ULL);
    export_and_verify_step(&mir_sh.hdr, &mir_sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_02_diagonal_mirror", 400.0, 1, 1);

    /* Chain mirrored shell -> 3-copy linear array (dx = 12 -> 3 disjoint 5x10x8 boxes). */
    BrepXformShellIn xin2;
    CHECK(leanqbe_brep_vk_to_xform_in(&mir_sh.hdr, &mir_sh.bufs, &xpb, &xin2) == BREP_OK);
    memset(&xout, 0, sizeof(xout));
    xout.verts = xv_out; xout.cap_verts = 256ULL;
    xout.planes = xp_out; xout.cap_faces = 256ULL;
    xout.hes = xh_out; xout.cap_he = 1024ULL;
    CHECK(leanqbe_brep_xform_produce_linear_array(&xin2, 12LL, 0LL, 0LL, 3ULL, &xout) == BREP_OK);

    shell_arena_init(&arr_sh);
    CHECK(leanqbe_brep_vk_from_xform_out(&xout, &mir_sh.hdr, &mir_sh.bufs, &arr_sh.bufs,
                                         &arr_sh.hdr) == BREP_OK);
    CHECK(arr_sh.hdr.n_shells == 3ULL && arr_sh.hdr.flags == 1ULL);
    export_and_verify_step(&arr_sh.hdr, &arr_sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_02b_mirror_linear_array3", 1200.0, 3, 3);
    printf("  [PASS] Suite 2: Diagonal det=-1 mirror + 3-copy linear array (vol=400, 1200)\n");
}

/* ============================================================================
 * Suite 3: Minkowski 4-Edge Chamfer, L_inf Erosion, & 4-Way Pyramid Apex
 * ============================================================================ */

static void test_suite3_minkowski_materialize(void) {
    /* Base cube [0,20]^3 (6 outward planes). */
    BrepMinkPlane cube[6] = {
        { -1,  0,  0,   0 },
        {  1,  0,  0, -20 },
        {  0, -1,  0,   0 },
        {  0,  1,  0, -20 },
        {  0,  0, -1,   0 },
        {  0,  0,  1, -20 }
    };

    /* 3a. 4 top-edge chamfers via verified MinkowskiProd (setback = 3). */
    BrepMinkPlane ch[4];
    CHECK(leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[0], 1, 1, 3, &ch[0]) == BREP_OK);
    CHECK(leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[1], 1, 1, 3, &ch[1]) == BREP_OK);
    CHECK(leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[2], 1, 1, 3, &ch[2]) == BREP_OK);
    CHECK(leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[3], 1, 1, 3, &ch[3]) == BREP_OK);

    BrepBsp3DNode ch_nodes[32];
    BrepBsp3DBuf ch_bsp = { ch_nodes, 32ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_minkp_produce_chamfer_bsp(cube, 6ULL, ch, 4ULL, &ch_bsp) == BREP_OK);
    CHECK(ch_bsp.count == 12ULL);

    BrepMinkPlane all_ch[10];
    for (int i = 0; i < 10; i++) {
        all_ch[i] = (BrepMinkPlane){ ch_nodes[i].a, ch_nodes[i].b, ch_nodes[i].c, ch_nodes[i].d };
    }
    static uint64_t fv[256], aux[256];
    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = fv; mw.face_verts_cap = 256ULL;
    mw.aux_buf = aux; mw.aux_cap = 256ULL;

    static VkShellArena ch_sh;
    shell_arena_init(&ch_sh);
    CHECK(leanqbe_brep_vk_materialize_hspaces(all_ch, 10ULL, &mw, &ch_sh.bufs, &ch_sh.hdr) ==
          BREP_OK);
    CHECK(ch_sh.hdr.n_verts == 12ULL);
    CHECK(ch_sh.hdr.n_faces == 10ULL);
    CHECK(ch_sh.hdr.n_hes == 40ULL); /* V=12, E=20, F=10 -> V-E+F = 2! */
    VkPolyI128 vol6;
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&ch_sh.hdr, &ch_sh.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && vol6.lo == 6ULL * 7676ULL);
    export_and_verify_step(&ch_sh.hdr, &ch_sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_03a_mink_chamfer4", 7676.0, 1, 1);

    /* 3b. L_inf erosion of [0,20]^3 by radius = 2 -> [2,18]^3 (vol = 4096). */
    BrepBsp3DNode er_nodes[16];
    BrepBsp3DBuf er_bsp = { er_nodes, 16ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_minkp_produce_erode_bsp(cube, 6ULL, 2LL, BREP_MINKP_METRIC_LINF, 0ULL,
                                               &er_bsp) == BREP_OK);
    BrepMinkPlane er_pl[6];
    for (int i = 0; i < 6; i++) {
        er_pl[i] = (BrepMinkPlane){ er_nodes[i].a, er_nodes[i].b, er_nodes[i].c, er_nodes[i].d };
    }
    static VkShellArena er_sh;
    shell_arena_init(&er_sh);
    CHECK(leanqbe_brep_vk_materialize_hspaces(er_pl, 6ULL, &mw, &er_sh.bufs, &er_sh.hdr) ==
          BREP_OK);
    CHECK(er_sh.hdr.n_verts == 8ULL && er_sh.hdr.n_faces == 6ULL && er_sh.hdr.n_hes == 24ULL);
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&er_sh.hdr, &er_sh.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && vol6.lo == 6ULL * 4096ULL);
    export_and_verify_step(&er_sh.hdr, &er_sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_03b_mink_erode_linf", 4096.0, 1, 1);

    /* 3c. 4-way square pyramid apex: 4 sloped planes meet at (0,0,10), base [-10,10]^2, vol=4000/3. */
    BrepMinkPlane pyr[5] = {
        {  0,  0, -1,   0 },
        {  1,  0,  1, -10 },
        { -1,  0,  1, -10 },
        {  0,  1,  1, -10 },
        {  0, -1,  1, -10 }
    };
    static VkShellArena pyr_sh;
    shell_arena_init(&pyr_sh);
    CHECK(leanqbe_brep_vk_materialize_hspaces(pyr, 5ULL, &mw, &pyr_sh.bufs, &pyr_sh.hdr) ==
          BREP_OK);
    CHECK(pyr_sh.hdr.n_verts == 5ULL); /* 4 base corners + 1 deduplicated 4-plane apex! */
    CHECK(pyr_sh.hdr.n_faces == 5ULL);
    CHECK(pyr_sh.hdr.n_hes == 16ULL);  /* V=5, E=8, F=5 -> V-E+F = 2! */
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&pyr_sh.hdr, &pyr_sh.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && vol6.lo == 8000ULL); /* 6 * (4000/3) = 8000 exact! */
    export_and_verify_step(&pyr_sh.hdr, &pyr_sh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_03c_pyramid_4way_apex", 4000.0 / 3.0, 1, 1);
    printf("  [PASS] Suite 3: Minkowski chamfer (7676), erode (4096), & 4-way pyramid (4000/3)\n");
}

/* ============================================================================
 * Suite 4: Total Polyhedral Boolean (ProfileProd -> shell_to_bsp -> PolyBoolTotal
 *          -> pbt_polys_to_shell -> StepExport v2 -> StepVerify --strict -> FreeCAD)
 * ============================================================================ */

static BrepPbtNum pbt_push_i64(BrepPbtArena *a, int64_t v) {
    BrepPbtNum r = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return r;
    uint64_t mag = (v < 0LL) ? (0ULL - (uint64_t)v) : (uint64_t)v;
    r.neg = (v < 0LL) ? 1ULL : 0ULL;
    r.off = a->len;
    a->limbs[a->len++] = mag & 0xFFFFFFFFULL;
    r.len = 1ULL;
    if ((mag >> 32) != 0ULL) {
        a->limbs[a->len++] = (mag >> 32) & 0xFFFFFFFFULL;
        r.len = 2ULL;
    }
    return r;
}

static void promote_shell_and_bsp_to_pbt(const VkShellArena *sh, const BrepBsp3DNode *bsp_nodes,
                                         uint64_t n_nodes, uint64_t solid_id,
                                         BrepPbtCtx *ctx, BrepPbtHomPlane *planes,
                                         uint64_t *n_planes_io, BrepPbtBspNode *pbt_nodes,
                                         BrepPbtPoly *pbt_polys, uint64_t *n_polys_out) {
    BrepPbtArena *ar = ctx->arena;
    uint64_t pl_base = *n_planes_io;
    /* Encode BSP internal planes + nodes directly from verified brep_vk_shell_to_bsp output! */
    for (uint64_t i = 0; i < n_nodes; i++) {
        if (bsp_nodes[i].is_leaf == 1ULL) {
            pbt_nodes[i] = (BrepPbtBspNode){ 1ULL, bsp_nodes[i].solid, 0ULL, 0ULL, 0ULL, 0, 0, 0 };
        } else {
            uint64_t pid = (*n_planes_io)++;
            planes[pid].a = pbt_push_i64(ar, bsp_nodes[i].a);
            planes[pid].b = pbt_push_i64(ar, bsp_nodes[i].b);
            planes[pid].c = pbt_push_i64(ar, bsp_nodes[i].c);
            planes[pid].d = pbt_push_i64(ar, bsp_nodes[i].d);
            pbt_nodes[i] = (BrepPbtBspNode){
                0ULL, 0ULL, pid, bsp_nodes[i].child_neg, bsp_nodes[i].child_pos, 0, 0, 0
            };
        }
    }
    /* Encode shell faces directly into BrepPbtPoly[] referencing matching planes. */
    uint64_t np = 0;
    for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
        const VkPolySurf *sf = &sh->surfs[sh->faces[f].surf_id];
        int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2, pd = sf->p3;
        if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; pd = -pd; }
        /* Match plane_id in BSP (or append new plane). */
        uint64_t pid = *n_planes_io;
        for (uint64_t i = 0; i < n_nodes; i++) {
            if (bsp_nodes[i].is_leaf == 0ULL &&
                bsp_nodes[i].a == pa && bsp_nodes[i].b == pb &&
                bsp_nodes[i].c == pc && bsp_nodes[i].d == pd) {
                pid = pbt_nodes[i].plane_id;
                break;
            }
        }
        if (pid == *n_planes_io) {
            planes[pid].a = pbt_push_i64(ar, pa);
            planes[pid].b = pbt_push_i64(ar, pb);
            planes[pid].c = pbt_push_i64(ar, pc);
            planes[pid].d = pbt_push_i64(ar, pd);
            (*n_planes_io)++;
        }
        (void)pl_base;
        const VkPolyLoop *lp = &sh->loops[sh->faces[f].first_loop];
        uint64_t vs = ctx->v_len;
        uint64_t cur = lp->first_he;
        for (uint64_t k = 0; k < lp->n_hes; k++) {
            const VkPolyVert *v = &sh->verts[sh->hes[cur].v0];
            ctx->verts[ctx->v_len].x = pbt_push_i64(ar, v->x);
            ctx->verts[ctx->v_len].y = pbt_push_i64(ar, v->y);
            ctx->verts[ctx->v_len].z = pbt_push_i64(ar, v->z);
            ctx->verts[ctx->v_len].w = pbt_push_i64(ar, v->w);
            ctx->v_len++;
            cur = sh->hes[cur].next;
        }
        pbt_polys[np++] = (BrepPbtPoly){ pid, vs, lp->n_hes, solid_id, f, 0ULL, 0ULL, 0ULL };
    }
    *n_polys_out = np;
}

static void run_verified_bool_case(const VkShellArena *shA, const VkShellArena *shB,
                                   uint64_t op, const char *name, double expected_vol,
                                   int expect_empty) {
    static VkBspArena ba;
    static BrepBsp3DNode nodesA[64], nodesB[64];
    bsp_arena_init(&ba);
    BrepBsp3DBuf bufA = { nodesA, 64ULL, 0ULL, 0ULL };
    BrepBsp3DBuf bufB = { nodesB, 64ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_vk_shell_to_bsp(&shA->hdr, &shA->bufs, &ba.work, &bufA) == BREP_OK);
    CHECK(leanqbe_brep_vk_shell_to_bsp(&shB->hdr, &shB->bufs, &ba.work, &bufB) == BREP_OK);

    static uint64_t limbs[131072];
    static BrepPbtHomPt verts[2048];
    static BrepPbtNum eval_buf[128];
    static BrepPbtPoly poly_tmp[3];
    static BrepPbtWorkItem work[256];
    static BrepPbtPoly out_polys[256];
    static BrepPbtHomPlane all_planes[64];
    static BrepPbtBspNode pbtA[64], pbtB[64];
    static BrepPbtPoly facesA[32], facesB[32];
    BrepPbtNum tmp[8];

    BrepPbtArena arena = { limbs, 0ULL, 131072ULL, tmp };
    BrepPbtCtx ctx = { &arena, verts, 0ULL, 2048ULL, eval_buf, 128ULL, poly_tmp, 0ULL };
    uint64_t n_planes = 0ULL, nfA = 0ULL, nfB = 0ULL;
    promote_shell_and_bsp_to_pbt(shA, nodesA, bufA.count, 0ULL, &ctx, all_planes, &n_planes,
                                 pbtA, facesA, &nfA);
    promote_shell_and_bsp_to_pbt(shB, nodesB, bufB.count, 1ULL, &ctx, all_planes, &n_planes,
                                 pbtB, facesB, &nfB);
    CHECK(leanqbe_brep_pbt_check_bsp_wf(pbtA, bufA.count, all_planes, n_planes) == BREP_OK);
    CHECK(leanqbe_brep_pbt_check_bsp_wf(pbtB, bufB.count, all_planes, n_planes) == BREP_OK);

    BrepPbtBspView viewA = { pbtA, bufA.count, all_planes, n_planes, work, 256ULL };
    BrepPbtBspView viewB = { pbtB, bufB.count, all_planes, n_planes, work, 256ULL };
    BrepPbtPolyBuf out_buf = { out_polys, 256ULL, 0ULL, 0ULL };
    for (uint64_t f = 0; f < nfA; f++) {
        CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewB, &facesA[f], op, &out_buf) ==
              BREP_OK);
    }
    for (uint64_t f = 0; f < nfB; f++) {
        CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewA, &facesB[f], op, &out_buf) ==
              BREP_OK);
    }

    static uint64_t fv[256], aux[256];
    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = fv; mw.face_verts_cap = 256ULL;
    mw.aux_buf = aux; mw.aux_cap = 256ULL;

    VkPolyPbtIn pin = {
        arena.limbs, arena.len, ctx.verts, ctx.v_len, all_planes, n_planes,
        out_buf.polys, out_buf.count
    };
    static VkShellArena res;
    shell_arena_init(&res);
    uint64_t rc = leanqbe_brep_vk_pbt_polys_to_shell(&pin, &mw, &res.bufs, &res.hdr);
    if (expect_empty) {
        CHECK(out_buf.count == 0ULL);
        CHECK(rc == BREP_ERR_DEGENERATE);
        return;
    }
    CHECK(rc == BREP_OK);
    VkPolyI128 vol6;
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&res.hdr, &res.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi == 0LL && (double)vol6.lo == 6.0 * expected_vol);
    export_and_verify_step(&res.hdr, &res.bufs, BREP_STEP_FLAG_AP214, name, expected_vol, 1, 1);
}

static void test_suite4_poly_booleans_and_nonconvex_bsp(void) {
    static VkShellArena boxA, boxB;
    make_box_shell(0, 10, 0, 10, 0, 10, &boxA);
    make_box_shell(5, 15, 5, 15, 0, 10, &boxB);

    run_verified_bool_case(&boxA, &boxB, BREP_BSP3D_OP_UNION, "v1a_04a_bool_union", 1750.0, 0);
    run_verified_bool_case(&boxA, &boxB, BREP_BSP3D_OP_INTER, "v1a_04b_bool_inter",  250.0, 0);
    run_verified_bool_case(&boxA, &boxB, BREP_BSP3D_OP_DIFF,  "v1a_04c_bool_diff",   750.0, 0);
    run_verified_bool_case(&boxA, &boxA, BREP_BSP3D_OP_DIFF,  "v1a_04d_bool_empty",    0.0, 1);

    /* 4f. Wave R1: 4-sheet edge-touching cube union (OCCT bopfuse_simple/A4)!
     * [0,10]^3 U [10,20]x[10,20]x[0,10]: 4 half-edges share (10,10,0)->(10,10,10). */
    {
        static VkShellArena boxA4a, boxA4b;
        make_box_shell(0, 10, 0, 10, 0, 10, &boxA4a);
        make_box_shell(10, 20, 10, 20, 0, 10, &boxA4b);
        static VkBspArena ba4;
        static BrepBsp3DNode nA[64], nB[64];
        bsp_arena_init(&ba4);
        BrepBsp3DBuf bA = { nA, 64ULL, 0ULL, 0ULL };
        BrepBsp3DBuf bB = { nB, 64ULL, 0ULL, 0ULL };
        CHECK(leanqbe_brep_vk_shell_to_bsp(&boxA4a.hdr, &boxA4a.bufs, &ba4.work, &bA) == BREP_OK);
        CHECK(leanqbe_brep_vk_shell_to_bsp(&boxA4b.hdr, &boxA4b.bufs, &ba4.work, &bB) == BREP_OK);
        static uint64_t limbs4[131072];
        static BrepPbtHomPt verts4[2048];
        static BrepPbtNum ev4[128];
        static BrepPbtPoly ptmp4[3], outp4[256], fA4[32], fB4[32];
        static BrepPbtWorkItem wk4[256];
        static BrepPbtHomPlane pls4[64];
        static BrepPbtBspNode pA4[64], pB4[64];
        BrepPbtNum ntmp4[8];
        BrepPbtArena ar4 = { limbs4, 0ULL, 131072ULL, ntmp4 };
        BrepPbtCtx ctx4 = { &ar4, verts4, 0ULL, 2048ULL, ev4, 128ULL, ptmp4, 0ULL };
        uint64_t npl4 = 0ULL, nfA4 = 0ULL, nfB4 = 0ULL;
        promote_shell_and_bsp_to_pbt(&boxA4a, nA, bA.count, 0ULL, &ctx4, pls4, &npl4, pA4, fA4, &nfA4);
        promote_shell_and_bsp_to_pbt(&boxA4b, nB, bB.count, 1ULL, &ctx4, pls4, &npl4, pB4, fB4, &nfB4);
        BrepPbtBspView vA4 = { pA4, bA.count, pls4, npl4, wk4, 256ULL };
        BrepPbtBspView vB4 = { pB4, bB.count, pls4, npl4, wk4, 256ULL };
        BrepPbtPolyBuf ob4 = { outp4, 256ULL, 0ULL, 0ULL };
        for (uint64_t f = 0; f < nfA4; f++) {
            CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx4, &vB4, &fA4[f],
                  BREP_BSP3D_OP_UNION, &ob4) == BREP_OK);
        }
        for (uint64_t f = 0; f < nfB4; f++) {
            CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx4, &vA4, &fB4[f],
                  BREP_BSP3D_OP_UNION, &ob4) == BREP_OK);
        }
        static uint64_t fv4[256], aux4[256];
        VkPolyMatWork mw4;
        memset(&mw4, 0, sizeof(mw4));
        mw4.face_verts = fv4; mw4.face_verts_cap = 256ULL;
        mw4.aux_buf = aux4; mw4.aux_cap = 256ULL;
        VkPolyPbtIn pin4 = {
            ar4.limbs, ar4.len, ctx4.verts, ctx4.v_len, pls4, npl4, ob4.polys, ob4.count
        };
        static VkShellArena res4;
        shell_arena_init(&res4);
        CHECK(leanqbe_brep_vk_pbt_polys_to_shell(&pin4, &mw4, &res4.bufs, &res4.hdr) == BREP_OK);
        CHECK(leanqbe_brep_vk_check_shell_wf(&res4.hdr, &res4.bufs) == BREP_OK);
        VkPolyI128 vol6_4;
        CHECK(leanqbe_brep_vk_shell_signed_vol6(&res4.hdr, &res4.bufs, &vol6_4) == BREP_OK);
        CHECK(vol6_4.hi == 0LL && vol6_4.lo == 12000ULL); /* 6 * (1000 + 1000) */
        /* Verify 2 watertight manifold cellular shells via PolyBoolTotal! */
        static BrepPbtCellHe ches4[256];
        for (uint64_t h = 0; h < res4.hdr.n_hes; h++) {
            ches4[h] = (BrepPbtCellHe){
                res4.loops[res4.hes[h].loop_id].face_id,
                res4.hes[h].v0, res4.hes[h].v1, res4.hes[h].twin,
                res4.hes[h].next, res4.hes[h].prev, 0ULL, 0ULL
            };
        }
        uint64_t fsh4[64], q4[64], nsh4 = 0ULL;
        CHECK(leanqbe_brep_pbt_extract_cellular_shells(
            ches4, res4.hdr.n_hes, res4.hdr.n_faces, fsh4, q4, &nsh4) == BREP_OK);
        CHECK(nsh4 == 2ULL);
    }

    /* 4g. Wave R1: 3-limb & 4-limb (65..128-bit) VkPbtNum homogeneous vertex & plane GCD!
     * Scale every vertex (x,y,z,w) and plane (a,b,c,d) of [0,10]^3 by a 4-limb 110-bit factor
     * S = (0x35ULL << 96) + (0x12345678ULL << 64) + (0x9ABCDEF0ULL << 32) + 0x13579BDFULL. */
    {
        static uint64_t limbs128[4096];
        uint64_t llen128 = 0ULL;
        /* Helper lambda-style macro: push signed val * (lo + hi*2^64) into limbs128 (up to 4 limbs) */
        const __uint128_t S_vert =
            (((__uint128_t)0x00000035ULL) << 96) | (((__uint128_t)0x12345678ULL) << 64) |
            (((__uint128_t)0x9ABCDEF0ULL) << 32) | ((__uint128_t)0x13579BDFULL);
        const __uint128_t S_plane =
            (((__uint128_t)0x00000007ULL) << 64) | (((__uint128_t)0xCAFEBABEULL) << 32) | 3ULL;
        static BrepPbtHomPt v128[24];
        static BrepPbtHomPlane pl128[6];
        static BrepPbtPoly poly128[6];
        static VkShellArena bx;
        make_box_shell(0, 10, 0, 10, 0, 10, &bx);
        uint64_t nv128 = 0ULL;
        for (uint64_t f = 0; f < 6ULL; f++) {
            const VkPolySurf *sf = &bx.surfs[bx.faces[f].surf_id];
            int64_t pc[4] = { sf->p0, sf->p1, sf->p2, sf->p3 };
            BrepPbtNum *pout[4] = { &pl128[f].a, &pl128[f].b, &pl128[f].c, &pl128[f].d };
            for (int c = 0; c < 4; c++) {
                uint64_t neg = (pc[c] < 0LL) ? 1ULL : 0ULL;
                __uint128_t mag = (__uint128_t)(neg ? -pc[c] : pc[c]) * S_plane;
                uint64_t off = llen128;
                uint64_t n = 0ULL;
                while (mag != 0) {
                    limbs128[llen128++] = (uint64_t)(mag & 0xFFFFFFFFULL);
                    mag >>= 32;
                    n++;
                }
                *pout[c] = (BrepPbtNum){ off, n, (n == 0ULL) ? 0ULL : neg, 0ULL };
            }
            const VkPolyLoop *lp = &bx.loops[bx.faces[f].first_loop];
            uint64_t vs = nv128;
            uint64_t cur = lp->first_he;
            for (uint64_t k = 0; k < lp->n_hes; k++) {
                const VkPolyVert *vv = &bx.verts[bx.hes[cur].v0];
                int64_t vc[4] = { vv->x, vv->y, vv->z, vv->w };
                BrepPbtNum *vout[4] = {
                    &v128[nv128].x, &v128[nv128].y, &v128[nv128].z, &v128[nv128].w
                };
                for (int c = 0; c < 4; c++) {
                    uint64_t neg = (vc[c] < 0LL) ? 1ULL : 0ULL;
                    __uint128_t mag = (__uint128_t)(neg ? -vc[c] : vc[c]) * S_vert;
                    uint64_t off = llen128;
                    uint64_t n = 0ULL;
                    while (mag != 0) {
                        limbs128[llen128++] = (uint64_t)(mag & 0xFFFFFFFFULL);
                        mag >>= 32;
                        n++;
                    }
                    *vout[c] = (BrepPbtNum){ off, n, (n == 0ULL) ? 0ULL : neg, 0ULL };
                }
                nv128++;
                cur = bx.hes[cur].next;
            }
            poly128[f] = (BrepPbtPoly){ f, vs, lp->n_hes, 0ULL, f, 0ULL, 0ULL, 0ULL };
        }
        /* Confirm we genuinely produced 4-limb vertices and 3-limb planes! */
        CHECK(v128[0].w.len == 4ULL);
        CHECK(pl128[0].a.len == 3ULL || pl128[0].b.len == 3ULL || pl128[0].c.len == 3ULL);
        static uint64_t fv128[256], aux128[256];
        VkPolyMatWork mw128;
        memset(&mw128, 0, sizeof(mw128));
        mw128.face_verts = fv128; mw128.face_verts_cap = 256ULL;
        mw128.aux_buf = aux128; mw128.aux_cap = 256ULL;
        VkPolyPbtIn pin128 = { limbs128, llen128, v128, nv128, pl128, 6ULL, poly128, 6ULL };
        static VkShellArena res128;
        shell_arena_init(&res128);
        CHECK(leanqbe_brep_vk_pbt_polys_to_shell(&pin128, &mw128, &res128.bufs, &res128.hdr) ==
              BREP_OK);
        CHECK(leanqbe_brep_vk_check_shell_wf(&res128.hdr, &res128.bufs) == BREP_OK);
        VkPolyI128 vol6_128;
        CHECK(leanqbe_brep_vk_shell_signed_vol6(&res128.hdr, &res128.bufs, &vol6_128) == BREP_OK);
        CHECK(vol6_128.hi == 0LL && vol6_128.lo == 6000ULL);
        /* Fail-closed check: 5-limb number MUST return BREP_ERR_CERT_FAIL (6)! */
        v128[0].w.len = 5ULL;
        CHECK(leanqbe_brep_vk_pbt_polys_to_shell(&pin128, &mw128, &res128.bufs, &res128.hdr) ==
              BREP_ERR_CERT_FAIL);
    }

    /* Non-convex L-shape extruded directly via ProfileProd -> shell_to_bsp! */
    BrepProfSeg lsegs[6] = {
        { BREP_PPROD_SEG_LINE,  0,  0, 10,  0, 0, 0, 1ULL },
        { BREP_PPROD_SEG_LINE, 10,  0, 10,  5, 0, 0, 2ULL },
        { BREP_PPROD_SEG_LINE, 10,  5,  5,  5, 0, 0, 3ULL },
        { BREP_PPROD_SEG_LINE,  5,  5,  5, 10, 0, 0, 4ULL },
        { BREP_PPROD_SEG_LINE,  5, 10,  0, 10, 0, 0, 5ULL },
        { BREP_PPROD_SEG_LINE,  0, 10,  0,  0, 0, 0, 6ULL }
    };
    BrepProfLoop llp = { 0ULL, 6ULL, 0ULL, 1ULL };
    static VkShellArena lsh;
    make_extruded_shell(&llp, 1ULL, lsegs, 6ULL, 0LL, 10LL, &lsh);
    static VkBspArena ba;
    static BrepBsp3DNode lnodes[128];
    bsp_arena_init(&ba);
    BrepBsp3DBuf lbsp = { lnodes, 128ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_vk_shell_to_bsp(&lsh.hdr, &lsh.bufs, &ba.work, &lbsp) == BREP_OK);
    CHECK(leanqbe_brep_bsp3d_check_tree_wf(lnodes, lbsp.count) == BREP_OK);
    CHECK(leanqbe_brep_vk_bsp_eval_inf(lnodes, lbsp.count) == 0ULL);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(lnodes, lbsp.count, 2, 2, 5) == BREP_BSP3D_IN);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(lnodes, lbsp.count, 8, 2, 5) == BREP_BSP3D_IN);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(lnodes, lbsp.count, 2, 8, 5) == BREP_BSP3D_IN);
    CHECK(leanqbe_brep_bsp3d_point_in_tree(lnodes, lbsp.count, 8, 8, 5) == BREP_BSP3D_OUT);
    export_and_verify_step(&lsh.hdr, &lsh.bufs, BREP_STEP_FLAG_AP214,
                           "v1a_04e_nonconvex_lshape", 750.0, 1, 1);
    printf("  [PASS] Suite 4: PolyBoolTotal (UNION/INTER/DIFF/A\\A=empty) + non-convex L-shape BSP\n");
}

/* ============================================================================
 * Suite 5: Adversarial Fail-Closed & Edge-Case Suite
 * ============================================================================ */

static void test_suite5_adversarial(void) {
    /* 5a. Inverted shell (vol < 0) rejected by shell_to_bsp! */
    static VkShellArena inv;
    make_box_shell(0, 10, 0, 10, 0, 10, &inv);
    /* Reverse every half-edge loop (swap v0<->v1, next<->prev) -> negative signed volume! */
    for (uint64_t h = 0; h < inv.hdr.n_hes; h++) {
        uint64_t t = inv.hes[h].v0; inv.hes[h].v0 = inv.hes[h].v1; inv.hes[h].v1 = t;
        uint64_t tn = inv.hes[h].next; inv.hes[h].next = inv.hes[h].prev; inv.hes[h].prev = tn;
    }
    CHECK(leanqbe_brep_vk_check_shell_wf(&inv.hdr, &inv.bufs) == BREP_OK);
    VkPolyI128 vol6;
    CHECK(leanqbe_brep_vk_shell_signed_vol6(&inv.hdr, &inv.bufs, &vol6) == BREP_OK);
    CHECK(vol6.hi < 0LL); /* -6000 < 0! */
    static VkBspArena ba;
    static BrepBsp3DNode bsp_nodes[64];
    bsp_arena_init(&ba);
    BrepBsp3DBuf bsp_buf = { bsp_nodes, 64ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_vk_shell_to_bsp(&inv.hdr, &inv.bufs, &ba.work, &bsp_buf) ==
          BREP_ERR_DEGENERATE);

    /* 5b. Collapsed empty half-space set rejected by materialize_hspaces! */
    BrepMinkPlane empty_hs[6] = {
        { -1, 0, 0,  10 }, /* x >= 10 */
        {  1, 0, 0,   0 }, /* x <= 0  (contradicts x >= 10!) */
        {  0,-1, 0,   0 },
        {  0, 1, 0, -10 },
        {  0, 0,-1,   0 },
        {  0, 0, 1, -10 }
    };
    static uint64_t fv[64], aux[64];
    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = fv; mw.face_verts_cap = 64ULL;
    mw.aux_buf = aux; mw.aux_cap = 64ULL;
    static VkShellArena dum;
    shell_arena_init(&dum);
    CHECK(leanqbe_brep_vk_materialize_hspaces(empty_hs, 6ULL, &mw, &dum.bufs, &dum.hdr) ==
          BREP_ERR_DEGENERATE);
    /* Too few / too many half-spaces rejected fail-closed */
    CHECK(leanqbe_brep_vk_materialize_hspaces(empty_hs, 3ULL, &mw, &dum.bufs, &dum.hdr) ==
          BREP_ERR_CERT_FAIL);
    CHECK(leanqbe_brep_vk_materialize_hspaces(empty_hs, 65ULL, &mw, &dum.bufs, &dum.hdr) ==
          BREP_ERR_CERT_FAIL);

    /* 5c. Unsorted 2-hole plate (left hole BEFORE right hole!) cleanly bridged & ear-clipped! */
    VkPolyPt2 pts2h[12] = {
        {0, 0}, {10, 0}, {10, 10}, {0, 10}, /* outer: area 100 */
        {1, 2}, {1, 8}, {4, 8}, {4, 2},     /* LEFT hole first (u_max=4): area -18 */
        {6, 2}, {6, 8}, {9, 8}, {9, 2}      /* RIGHT hole second (u_max=9): area -18 */
    };
    VkPolyLoop2 lps2h[3] = { {0ULL, 4ULL}, {4ULL, 4ULL}, {8ULL, 4ULL} };
    uint64_t ring[64], ho[8], hr[8];
    VkPolyTri2 tris[64];
    VkPolyEarOut eo = { ring, 64ULL, ho, hr, 8ULL, tris, 64ULL, 0ULL, 0LL, 0ULL };
    CHECK(leanqbe_brep_vk_bridge_and_earclip_face(pts2h, 12ULL, lps2h, 3ULL, &eo) == BREP_OK);
    CHECK(eo.n_tris == 14ULL); /* 12 + 2*2 - 2 = 14 */
    CHECK(eo.total_area2 == 128LL); /* 2 * (100 - 18 - 18) = 128 */
    for (uint64_t t = 0; t < eo.n_tris; t++) {
        CHECK(leanqbe_brep_vk_orient2d(
            pts2h[tris[t].i0].u, pts2h[tris[t].i0].v,
            pts2h[tris[t].i1].u, pts2h[tris[t].i1].v,
            pts2h[tris[t].i2].u, pts2h[tris[t].i2].v) > 0LL);
    }

    /* 5d. INT64_MIN, +-(2^18+1), UINT64_MAX, cap-1, w<=0, broken twin ALL fail-closed! */
    static VkShellArena bad;
    make_box_shell(0, 10, 0, 10, 0, 10, &bad);

    /* Broken twin involution */
    uint64_t saved_tw = bad.hes[0].twin;
    bad.hes[0].twin = 0ULL; /* self-twin */
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.hes[0].twin = bad.hdr.n_hes; /* OOB twin */
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.hes[0].twin = saved_tw;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_OK);

    /* INT64_MIN / w = 0 / w = -1 / scale_den = 0 / UINT64_MAX */
    bad.verts[0].x = INT64_MIN;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.verts[0].x = 0LL;
    bad.verts[0].w = 0LL;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.verts[0].w = -1LL;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.verts[0].w = 1LL;
    bad.hdr.scale_den = 0LL;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.hdr.scale_den = 1LL;
    bad.hdr.n_verts = UINT64_MAX;
    CHECK(leanqbe_brep_vk_check_shell_wf(&bad.hdr, &bad.bufs) == BREP_ERR_CERT_FAIL);
    bad.hdr.n_verts = 8ULL;

    /* Out-of-bounds +-(2^18+1) in earclip & shell_to_bsp */
    VkPolyPt2 bad_pts[3] = { {0, 0}, {(int64_t)VKPOLY_COORD_BOUND + 1LL, 0}, {0, 10} };
    VkPolyLoop2 bad_lp = { 0ULL, 3ULL };
    CHECK(leanqbe_brep_vk_bridge_and_earclip_face(bad_pts, 3ULL, &bad_lp, 1ULL, &eo) ==
          BREP_ERR_CERT_FAIL);
    VkPolyPt2 bad_pts_neg[3] = { {0, 0}, {-(int64_t)VKPOLY_COORD_BOUND - 1LL, 0}, {0, 10} };
    CHECK(leanqbe_brep_vk_bridge_and_earclip_face(bad_pts_neg, 3ULL, &bad_lp, 1ULL, &eo) ==
          BREP_ERR_CERT_FAIL);

    /* cap - 1 capacity failure on earclip & step pack */
    VkPolyEarOut eo_small = eo;
    eo_small.tris_cap = 13ULL; /* needs 14 */
    CHECK(leanqbe_brep_vk_bridge_and_earclip_face(pts2h, 12ULL, lps2h, 3ULL, &eo_small) ==
          BREP_ERR_CAPACITY);

    VkPolyStepPackBufs sb_small;
    memset(&sb_small, 0, sizeof(sb_small));
    sb_small.verts_cap = bad.hdr.n_verts - 1ULL;
    BrepStepDesc d_dum;
    CHECK(leanqbe_brep_vk_pack_step_export_v2(&bad.hdr, &bad.bufs, &sb_small, 0ULL, &d_dum) ==
          BREP_ERR_CAPACITY);

    /* 5e. R2 [P1-1] regression: 2-disjoint-4-cycle loop (loop 0 has n_hes=8, first_he=0,
     * two disjoint cycles 0->1->2->3->0 and 4->5->6->7->4 both tagged loop_id=0, while ALL
     * other closed 2-manifold & sum invariants hold) MUST fail-closed (BREP_ERR_CERT_FAIL=6)
     * in BOTH leanqbe_brep_vk_check_shell_wf AND leanqbe_brep_vk_pack_step_export_v2! */
    {
        static VkShellArena bA, bB, cyc2;
        make_box_shell(0, 10, 0, 10, 0, 10, &bA);
        make_box_shell(20, 30, 0, 10, 0, 10, &bB);
        shell_arena_init(&cyc2);
        /* Build half-edge index maps:
         *  bA hes 0..3 -> 0..3,  bA hes 4..23 -> 8..27
         *  bB hes 0..3 -> 4..7,  bB hes 4..23 -> 28..47 */
        uint64_t mapA[24], mapB[24];
        for (uint64_t h = 0; h < 24ULL; h++) {
            mapA[h] = (h < 4ULL) ? h : (h + 4ULL);
            mapB[h] = (h < 4ULL) ? (h + 4ULL) : (h + 24ULL);
        }
        for (uint64_t v = 0; v < 8ULL; v++) {
            cyc2.verts[v] = bA.verts[v];
            cyc2.verts[8ULL + v] = bB.verts[v];
        }
        for (uint64_t s = 0; s < 6ULL; s++) {
            cyc2.surfs[s] = bA.surfs[s];
            cyc2.surfs[6ULL + s] = bB.surfs[s];
        }
        /* Face 0 owns loop 0 (8 hes = two disjoint 4-cycles); faces 1..5 from bA, 6..10 from bB */
        cyc2.faces[0] = bA.faces[0];
        cyc2.faces[0].first_loop = 0ULL;
        cyc2.faces[0].n_loops = 1ULL;
        for (uint64_t f = 1ULL; f < 6ULL; f++) {
            cyc2.faces[f] = bA.faces[f];
            cyc2.faces[f].first_loop = f;
            cyc2.faces[f].n_loops = 1ULL;
        }
        for (uint64_t f = 1ULL; f < 6ULL; f++) {
            cyc2.faces[5ULL + f] = bB.faces[f];
            cyc2.faces[5ULL + f].surf_id = 6ULL + bB.faces[f].surf_id;
            cyc2.faces[5ULL + f].first_loop = 5ULL + f;
            cyc2.faces[5ULL + f].n_loops = 1ULL;
        }
        /* Loop 0: first_he=0, n_hes=8 (cycles 0->1->2->3->0 & 4->5->6->7->4) */
        cyc2.loops[0].face_id = 0ULL;
        cyc2.loops[0].first_he = 0ULL;
        cyc2.loops[0].n_hes = 8ULL;
        cyc2.loops[0].is_hole = 0ULL;
        for (uint64_t l = 1ULL; l < 6ULL; l++) {
            cyc2.loops[l].face_id = l;
            cyc2.loops[l].first_he = mapA[bA.loops[l].first_he];
            cyc2.loops[l].n_hes = 4ULL;
            cyc2.loops[l].is_hole = 0ULL;
        }
        for (uint64_t l = 1ULL; l < 6ULL; l++) {
            cyc2.loops[5ULL + l].face_id = 5ULL + l;
            cyc2.loops[5ULL + l].first_he = mapB[bB.loops[l].first_he];
            cyc2.loops[5ULL + l].n_hes = 4ULL;
            cyc2.loops[5ULL + l].is_hole = 0ULL;
        }
        for (uint64_t h = 0; h < 24ULL; h++) {
            uint64_t dst = mapA[h];
            cyc2.hes[dst].v0 = bA.hes[h].v0;
            cyc2.hes[dst].v1 = bA.hes[h].v1;
            cyc2.hes[dst].twin = mapA[bA.hes[h].twin];
            cyc2.hes[dst].next = mapA[bA.hes[h].next];
            cyc2.hes[dst].prev = mapA[bA.hes[h].prev];
            cyc2.hes[dst].loop_id = bA.hes[h].loop_id;
        }
        for (uint64_t h = 0; h < 24ULL; h++) {
            uint64_t dst = mapB[h];
            cyc2.hes[dst].v0 = 8ULL + bB.hes[h].v0;
            cyc2.hes[dst].v1 = 8ULL + bB.hes[h].v1;
            cyc2.hes[dst].twin = mapB[bB.hes[h].twin];
            cyc2.hes[dst].next = mapB[bB.hes[h].next];
            cyc2.hes[dst].prev = mapB[bB.hes[h].prev];
            cyc2.hes[dst].loop_id = (bB.hes[h].loop_id == 0ULL) ? 0ULL : (5ULL + bB.hes[h].loop_id);
        }
        cyc2.hdr.n_verts = 16ULL;
        cyc2.hdr.n_surfs = 12ULL;
        cyc2.hdr.n_faces = 11ULL;
        cyc2.hdr.n_loops = 11ULL;
        cyc2.hdr.n_hes = 48ULL;
        cyc2.hdr.scale_den = 1LL;
        cyc2.hdr.n_shells = 1ULL;
        cyc2.hdr.flags = 0ULL;

        /* Verify our test fixture genuinely has two disjoint 4-cycles in loop 0 */
        CHECK(cyc2.loops[0].first_he == 0ULL && cyc2.loops[0].n_hes == 8ULL);
        CHECK(cyc2.hes[0].loop_id == 0ULL && cyc2.hes[4].loop_id == 0ULL);
        uint64_t c4 = cyc2.hes[cyc2.hes[cyc2.hes[cyc2.hes[0].next].next].next].next;
        CHECK(c4 == 0ULL);

        CHECK(leanqbe_brep_vk_check_shell_wf(&cyc2.hdr, &cyc2.bufs) == BREP_ERR_CERT_FAIL);

        static BrepStepVert sv[64];
        static BrepStepEdge se[64];
        static BrepStepHe   sh_arr[128];
        static BrepStepLoop sl[64];
        static BrepStepFace sf[64];
        static uint64_t     sm[128];
        VkPolyStepPackBufs sb_ok = {
            sv, 64ULL, se, 64ULL, sh_arr, 128ULL, sl, 64ULL, sf, 64ULL, sm, 128ULL
        };
        BrepStepDesc d_cyc2;
        memset(&d_cyc2, 0, sizeof(d_cyc2));
        CHECK(leanqbe_brep_vk_pack_step_export_v2(&cyc2.hdr, &cyc2.bufs, &sb_ok, 0ULL, &d_cyc2) ==
              BREP_ERR_CERT_FAIL);
    }

    /* Pure-GPR 128-bit Hacker's Delight arithmetic exactness edge cases */
    CHECK(leanqbe_brep_vk_mul128_hi(-1LL, 1LL) == -1LL);
    CHECK(leanqbe_brep_vk_mul128_hi(-1LL, -1LL) == 0LL);
    CHECK(leanqbe_brep_vk_mul128_hi(INT64_MIN, 1LL) == -1LL);
    CHECK(leanqbe_brep_vk_mul128_hi(1LL << 40, -(1LL << 40)) == -(1LL << 16));
    CHECK(leanqbe_brep_vk_mul_u64_i64_hi(UINT64_MAX, -1LL) == -1LL);
    CHECK(leanqbe_brep_vk_gcd_u64(48ULL, 18ULL) == 6ULL);

    printf("  [PASS] Suite 5: Adversarial fail-closed (inverted vol, empty hs, 2-hole, bounds)\n");
}

static void write_manifest(void) {
    if (!g_step_dir || g_n_manifest == 0) return;
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mpath, "w");
    CHECK(fp != NULL);
    if (!fp) return;
    fprintf(fp, "{\n  \"cases\": [\n");
    for (int i = 0; i < g_n_manifest; i++) {
        const StepManifestCase *mc = &g_manifest[i];
        fprintf(fp, "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.9f, "
                "\"rel_tol\": 1e-4, \"expected_solids\": %d, \"expected_shells\": %d}%s\n",
                mc->name, mc->path, mc->expected_volume, mc->expected_solids, mc->expected_shells,
                (i + 1 < g_n_manifest) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        }
    }
    printf("=== Stage V1a Zero-Unverified-C11 NativeBRepVKernelPoly E2E Silicon Suite ===\n");
    test_suite1_holed_prism();
    test_suite2_mirror_and_array();
    test_suite3_minkowski_materialize();
    test_suite4_poly_booleans_and_nonconvex_bsp();
    test_suite5_adversarial();
    write_manifest();
    printf("=== VKernelPoly E2E: %d checks, %d failures ===\n", g_checks, g_fails);
    return (g_fails == 0) ? 0 : 1;
}
