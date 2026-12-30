/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V5a live-silicon x86-64 E2E test suite for `NativeBRepVKernelHlr`.
 *
 * Links EXCLUSIVELY against `verified_brep_vkernel_hlr_x64.o` (ZERO `brep_hlr.c`,
 * ZERO `brep_exact_core.c`, ZERO OCCT, ZERO floats).
 *
 * Build modes:
 *   1. Strong-link live x86-64 silicon:
 *        cc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR \
 *           -I runtime test/verified_vkernel_hlr_e2e_test.c verified_brep_vkernel_hlr_x64.o
 *   2. Weak-link unlinked graceful-fallback check:
 *        cc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
 *           -DBREP_EXPECT_WEAK_UNLINKED -I runtime test/verified_vkernel_hlr_e2e_test.c
 *   3. ASan + UBSan + LSan live silicon:
 *        cc -std=c11 -O1 -g -fsanitize=address,undefined,leak -Wall -Wextra -Werror \
 *           -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR -I runtime \
 *           test/verified_vkernel_hlr_e2e_test.c verified_brep_vkernel_hlr_x64.o
 */
#include "brep_vkernel_hlr_proto.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_checks = 0;
static int g_failures = 0;

#define CHECK(cond, msg)                                                                  \
    do {                                                                                  \
        g_checks++;                                                                       \
        if (!(cond)) {                                                                    \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));             \
            g_failures++;                                                                 \
        }                                                                                 \
    } while (0)

#if defined(BREP_EXPECT_WEAK_UNLINKED)

int main(void) {
    CHECK(leanqbe_brep_vkhlr_cmp_mul_u64 == NULL, "weak cmp_mul_u64 must be NULL");
    CHECK(leanqbe_brep_vkhlr_sign_lin2 == NULL, "weak sign_lin2 must be NULL");
    CHECK(leanqbe_brep_vkhlr_check_camera == NULL, "weak check_camera must be NULL");
    CHECK(leanqbe_brep_vkhlr_classify_face == NULL, "weak classify_face must be NULL");
    CHECK(leanqbe_brep_vkhlr_project_pt == NULL, "weak project_pt must be NULL");
    CHECK(leanqbe_brep_vkhlr_project_edge_seg == NULL, "weak project_edge_seg must be NULL");
    CHECK(leanqbe_brep_vkhlr_project_front_tris == NULL, "weak project_front_tris must be NULL");
    CHECK(leanqbe_brep_vkhlr_emit_poly_silh_edges == NULL, "weak emit_poly_silh_edges must be NULL");
    CHECK(leanqbe_brep_vkhlr_emit_cyl_silh == NULL, "weak emit_cyl_silh must be NULL");
    CHECK(leanqbe_brep_vkhlr_emit_sphere_silh == NULL, "weak emit_sphere_silh must be NULL");
    CHECK(leanqbe_brep_vkhlr_emit_cone_silh == NULL, "weak emit_cone_silh must be NULL");
    CHECK(leanqbe_brep_vkhlr_seg_cross_param == NULL, "weak seg_cross_param must be NULL");
    CHECK(leanqbe_brep_vkhlr_sort_splits == NULL, "weak sort_splits must be NULL");
    CHECK(leanqbe_brep_vkhlr_split_edge_by_occluders == NULL,
          "weak split_edge_by_occluders must be NULL");
    CHECK(leanqbe_brep_vkhlr_ray_hits_tri_front == NULL, "weak ray_hits_tri_front must be NULL");
    CHECK(leanqbe_brep_vkhlr_classify_segment_vis == NULL,
          "weak classify_segment_vis must be NULL");
    CHECK(leanqbe_brep_vkhlr_run_hlr == NULL, "weak run_hlr must be NULL");
    if (g_failures == 0) {
        printf("PASS: verified_vkernel_hlr weak-link unlinked check (17/17 NULL)\n");
    }
    return g_failures == 0 ? 0 : 1;
}

#else /* Strong-link live x86-64 silicon suite */

static BrepVkHlrCamera make_cam(
    int64_t ox, int64_t oy, int64_t oz,
    int64_t ux, int64_t uy, int64_t uz,
    int64_t vx, int64_t vy, int64_t vz,
    int64_t dx, int64_t dy, int64_t dz,
    int64_t s) {
    BrepVkHlrCamera c;
    memset(&c, 0, sizeof(c));
    c.ox = ox; c.oy = oy; c.oz = oz;
    c.ux = ux; c.uy = uy; c.uz = uz;
    c.vx = vx; c.vy = vy; c.vz = vz;
    c.dx = dx; c.dy = dy; c.dz = dz;
    c.s  = s;
    return c;
}

static BrepVkHlrTri3 make_tri(
    int64_t x0, int64_t y0, int64_t z0,
    int64_t x1, int64_t y1, int64_t z1,
    int64_t x2, int64_t y2, int64_t z2,
    uint64_t face_id) {
    BrepVkHlrTri3 t;
    memset(&t, 0, sizeof(t));
    t.x0 = x0; t.y0 = y0; t.z0 = z0;
    t.x1 = x1; t.y1 = y1; t.z1 = z1;
    t.x2 = x2; t.y2 = y2; t.z2 = z2;
    t.face_id = face_id;
    return t;
}

static BrepVkHlrPolyEdge make_edge(
    int64_t x0, int64_t y0, int64_t z0,
    int64_t x1, int64_t y1, int64_t z1,
    int64_t nlx, int64_t nly, int64_t nlz,
    int64_t nrx, int64_t nry, int64_t nrz) {
    BrepVkHlrPolyEdge e;
    memset(&e, 0, sizeof(e));
    e.x0 = x0; e.y0 = y0; e.z0 = z0;
    e.x1 = x1; e.y1 = y1; e.z1 = z1;
    e.nlx = nlx; e.nly = nly; e.nlz = nlz;
    e.nrx = nrx; e.nry = nry; e.nrz = nrz;
    return e;
}

/* Build cube [x0,x1] x [y0,y1] x [z0,z1] (12 outward CCW tris + 12 sharp + 6 coplanar edges).
 * Face IDs: base+0 (-X), base+1 (+X), base+2 (-Y), base+3 (+Y), base+4 (-Z), base+5 (+Z). */
static void build_box(
    int64_t x0, int64_t y0, int64_t z0,
    int64_t x1, int64_t y1, int64_t z1,
    uint64_t fid_base,
    BrepVkHlrTri3 *tris, size_t *nt,
    BrepVkHlrPolyEdge *edges, size_t *ne, int include_diags) {
    /* 12 outward CCW triangles (right-hand rule matches outward normal) */
    /* -X (n = (-1,0,0)) */
    tris[(*nt)++] = make_tri(x0, y0, z0, x0, y0, z1, x0, y1, z1, fid_base + 0);
    tris[(*nt)++] = make_tri(x0, y0, z0, x0, y1, z1, x0, y1, z0, fid_base + 0);
    /* +X (n = (1,0,0)) */
    tris[(*nt)++] = make_tri(x1, y0, z0, x1, y1, z0, x1, y1, z1, fid_base + 1);
    tris[(*nt)++] = make_tri(x1, y0, z0, x1, y1, z1, x1, y0, z1, fid_base + 1);
    /* -Y (n = (0,-1,0)) */
    tris[(*nt)++] = make_tri(x0, y0, z0, x1, y0, z0, x1, y0, z1, fid_base + 2);
    tris[(*nt)++] = make_tri(x0, y0, z0, x1, y0, z1, x0, y0, z1, fid_base + 2);
    /* +Y (n = (0,1,0)) */
    tris[(*nt)++] = make_tri(x0, y1, z0, x0, y1, z1, x1, y1, z1, fid_base + 3);
    tris[(*nt)++] = make_tri(x0, y1, z0, x1, y1, z1, x1, y1, z0, fid_base + 3);
    /* -Z (n = (0,0,-1)) */
    tris[(*nt)++] = make_tri(x0, y0, z0, x0, y1, z0, x1, y1, z0, fid_base + 4);
    tris[(*nt)++] = make_tri(x0, y0, z0, x1, y1, z0, x1, y0, z0, fid_base + 4);
    /* +Z (n = (0,0,1)) */
    tris[(*nt)++] = make_tri(x0, y0, z1, x1, y0, z1, x1, y1, z1, fid_base + 5);
    tris[(*nt)++] = make_tri(x0, y0, z1, x1, y1, z1, x0, y1, z1, fid_base + 5);

    /* 12 sharp edges */
    /* 4 along X */
    edges[(*ne)++] = make_edge(x0, y0, z0, x1, y0, z0,  0, -1,  0,  0,  0, -1);
    edges[(*ne)++] = make_edge(x0, y1, z0, x1, y1, z0,  0,  1,  0,  0,  0, -1);
    edges[(*ne)++] = make_edge(x0, y0, z1, x1, y0, z1,  0, -1,  0,  0,  0,  1);
    edges[(*ne)++] = make_edge(x0, y1, z1, x1, y1, z1,  0,  1,  0,  0,  0,  1);
    /* 4 along Y */
    edges[(*ne)++] = make_edge(x0, y0, z0, x0, y1, z0, -1,  0,  0,  0,  0, -1);
    edges[(*ne)++] = make_edge(x1, y0, z0, x1, y1, z0,  1,  0,  0,  0,  0, -1);
    edges[(*ne)++] = make_edge(x0, y0, z1, x0, y1, z1, -1,  0,  0,  0,  0,  1);
    edges[(*ne)++] = make_edge(x1, y0, z1, x1, y1, z1,  1,  0,  0,  0,  0,  1);
    /* 4 along Z */
    edges[(*ne)++] = make_edge(x0, y0, z0, x0, y0, z1, -1,  0,  0,  0, -1,  0);
    edges[(*ne)++] = make_edge(x1, y0, z0, x1, y0, z1,  1,  0,  0,  0, -1,  0);
    edges[(*ne)++] = make_edge(x0, y1, z0, x0, y1, z1, -1,  0,  0,  0,  1,  0);
    edges[(*ne)++] = make_edge(x1, y1, z0, x1, y1, z1,  1,  0,  0,  0,  1,  0);

    if (include_diags) {
        /* 6 coplanar face diagonals (must NEVER be emitted even when include_creases = 1!) */
        edges[(*ne)++] = make_edge(x0, y0, z0, x0, y1, z1, -1,  0,  0, -1,  0,  0);
        edges[(*ne)++] = make_edge(x1, y0, z0, x1, y1, z1,  1,  0,  0,  1,  0,  0);
        edges[(*ne)++] = make_edge(x0, y0, z0, x1, y0, z1,  0, -1,  0,  0, -1,  0);
        edges[(*ne)++] = make_edge(x0, y1, z0, x1, y1, z1,  0,  1,  0,  0,  1,  0);
        edges[(*ne)++] = make_edge(x0, y0, z0, x1, y1, z0,  0,  0, -1,  0,  0, -1);
        edges[(*ne)++] = make_edge(x0, y0, z1, x1, y1, z1,  0,  0,  1,  0,  0,  1);
    }
}

static void test_128bit_primitives(void) {
    /* Full 64-bit unsigned products overflowing u64 by ~2^64 */
    uint64_t big = (1ULL << 63) + 5ULL;
    CHECK(leanqbe_brep_vkhlr_cmp_mul_u64(big, big, big, big) == 0ULL, "cmp_mul eq big");
    /* (B+5)*(B+7) = B^2 + 12B + 35 > B^2 + 12B + 27 = (B+3)*(B+9) */
    CHECK(leanqbe_brep_vkhlr_cmp_mul_u64((1ULL << 63) + 3ULL, (1ULL << 63) + 9ULL,
                                         (1ULL << 63) + 5ULL, (1ULL << 63) + 7ULL) == 1ULL,
          "cmp_mul lt 128-bit");
    CHECK(leanqbe_brep_vkhlr_cmp_mul_u64((1ULL << 63) + 5ULL, (1ULL << 63) + 7ULL,
                                         (1ULL << 63) + 3ULL, (1ULL << 63) + 9ULL) == 2ULL,
          "cmp_mul gt 128-bit");
    CHECK(leanqbe_brep_vkhlr_cmp_mul_u64(0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL,
                                         0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFEULL) == 2ULL,
          "cmp_mul UINT64_MAX");

    /* Exact linear combination sign: a*x + b*y */
    uint64_t a = (1ULL << 61) + 1ULL;
    uint64_t b = (1ULL << 61) + 2ULL;
    CHECK(leanqbe_brep_vkhlr_sign_lin2(a, (int64_t)b, b, -(int64_t)a) == 1ULL,
          "sign_lin2 exact cancellation");
    CHECK(leanqbe_brep_vkhlr_sign_lin2(a, (int64_t)(b + 1ULL), b, -(int64_t)a) == 2ULL,
          "sign_lin2 strict pos");
    CHECK(leanqbe_brep_vkhlr_sign_lin2(a, (int64_t)b, b, -(int64_t)(a + 1ULL)) == 0ULL,
          "sign_lin2 strict neg");
    CHECK(leanqbe_brep_vkhlr_sign_lin2(0ULL, -100LL, 0ULL, 100LL) == 1ULL,
          "sign_lin2 zero coeffs");
}

static void test_camera_and_projection(void) {
    BrepVkHlrCamera c_id = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);
    BrepVkHlrCamera c_s3 = make_cam(0, 0, 0, -2, 1, 2,  1,-2, 2,  2, 2, 1,  3);
    BrepVkHlrCamera c_s7 = make_cam(10, -20, 30,  6,-3,-2,  2, 6,-3,  3, 2, 6,  7);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_id) == BREP_VKHLR_OK, "cam s=1 valid");
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_s3) == BREP_VKHLR_OK, "cam s=3 valid");
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_s7) == BREP_VKHLR_OK, "cam s=7 valid");

    /* Left-handed det = -s^3 must fail closed */
    BrepVkHlrCamera c_lh = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, -1,  1);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_lh) == BREP_VKHLR_ERR_CERT_FAIL, "left-handed fails");

    /* Non-orthogonal must fail closed */
    BrepVkHlrCamera c_no = make_cam(0, 0, 0,  1, 0, 0,  1, 1, 0,  0, 0, 1,  1);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_no) == BREP_VKHLR_ERR_CERT_FAIL, "non-ortho fails");

    /* s = 0 and s > 2^18 must fail closed */
    BrepVkHlrCamera c_s0 = make_cam(0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_s0) == BREP_VKHLR_ERR_CERT_FAIL, "s=0 fails");
    BrepVkHlrCamera c_ov = make_cam(262145, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_ov) == BREP_VKHLR_ERR_CERT_FAIL, "ox overflow fails");

    /* Face orientation classification */
    CHECK(leanqbe_brep_vkhlr_classify_face(&c_s7, 1, 0, 0) == BREP_VKHLR_FACE_FRONT, "+X front");
    CHECK(leanqbe_brep_vkhlr_classify_face(&c_s7, -1, 0, 0) == BREP_VKHLR_FACE_BACK, "-X back");
    CHECK(leanqbe_brep_vkhlr_classify_face(&c_s7, -2, 3, 0) == BREP_VKHLR_FACE_GRAZING,
          "grazing normal");
    CHECK(leanqbe_brep_vkhlr_classify_face(&c_s7, 0, 0, 0) == BREP_VKHLR_ERR_CERT_FAIL,
          "zero normal fails");

    /* Point & edge projection */
    BrepVkHlrPt3 pt = { 11, -18, 33, 0 }; /* rel = (1, 2, 3) */
    BrepVkHlrProjPt out;
    CHECK(leanqbe_brep_vkhlr_project_pt(&c_s7, &pt, &out) == BREP_VKHLR_OK, "project_pt ok");
    CHECK(out.u == 6 * 1 - 3 * 2 - 2 * 3, "project_pt u exact");
    CHECK(out.v == 2 * 1 + 6 * 2 - 3 * 3, "project_pt v exact");
    CHECK(out.depth == 3 * 1 + 2 * 2 + 6 * 3, "project_pt depth exact");
    CHECK(out.s == 7, "project_pt s exact");

    BrepVkHlrPt3 p0 = { 0, 0, 0, 0 }, p1 = { 10, 0, 0, 0 };
    BrepVkHlrProjEdge pe;
    CHECK(leanqbe_brep_vkhlr_project_edge_seg(&c_id, &p0, &p1, BREP_VKHLR_EDGE_SILH, &pe)
          == BREP_VKHLR_OK, "project_edge_seg ok");
    CHECK(pe.u0 == 0 && pe.u1 == 10 && pe.edge_kind == BREP_VKHLR_EDGE_SILH,
          "project_edge_seg fields");

    /* Direct unit checks for project_front_tris, emit_poly_silh_edges, seg_cross_param,
     * and classify_segment_vis so all 17/17 exported symbols have direct C11 call coverage. */
    BrepVkHlrTri3 dt[2] = {
        make_tri(0, 0, 10,  100, 0, 10,  0, 100, 10,  55ULL), /* front (+Z) */
        make_tri(0, 0, 10,  0, 100, 10,  100, 0, 10,  56ULL)  /* back (-Z) */
    };
    BrepVkHlrProjTri dpt[4];
    uint64_t n_front = 0;
    CHECK(leanqbe_brep_vkhlr_project_front_tris(&c_id, dt, 2, dpt, 4, &n_front) == BREP_VKHLR_OK,
          "direct project_front_tris ok");
    CHECK(n_front == 1ULL && dpt[0].face_id == 55ULL && dpt[0].area2 == 10000,
          "direct project_front_tris keeps front tri only");

    BrepVkHlrPolyEdge de[2] = {
        make_edge(0, 0, 0,  100, 0, 0,  0, 0, 1,  0, 0, -1), /* silh */
        make_edge(0, 0, 0,  100, 0, 0,  0, 0, 1,  0, 0,  1)  /* coplanar diag (skipped) */
    };
    BrepVkHlrProjEdge dpe[4];
    BrepVkHlrEdgeBuf deb = { dpe, 4, 0, 0 };
    CHECK(leanqbe_brep_vkhlr_emit_poly_silh_edges(&c_id, de, 2, 1ULL, &deb) == BREP_VKHLR_OK,
          "direct emit_poly_silh_edges ok");
    CHECK(deb.count == 1ULL && dpe[0].edge_kind == BREP_VKHLR_EDGE_SILH,
          "direct emit_poly_silh_edges emits silh and skips coplanar");

    BrepVkHlrProjEdge sc_edge = { 0, 50, 0,  100, 50, 0,  BREP_VKHLR_EDGE_SILH, 1 };
    BrepVkHlrSplitParam sp_out = { 0, 0 };
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&sc_edge, 50, 0, 50, 100, &sp_out) == 1ULL,
          "direct seg_cross_param exact crossing ok");
    CHECK(sp_out.q > 0ULL && 2ULL * sp_out.p == sp_out.q,
          "direct seg_cross_param exact t = 1/2");

    BrepVkHlrSplitParam sp0 = { 0, 1 }, sp1 = { 1, 1 };
    BrepVkHlrProjEdge e_back = { 10, 10, 0,  30, 10, 0,  BREP_VKHLR_EDGE_SILH, 1 };
    uint64_t occ_id = 0;
    CHECK(leanqbe_brep_vkhlr_classify_segment_vis(&e_back, &sp0, &sp1, dpt, 1, &occ_id)
          == BREP_VKHLR_VIS_HIDDEN, "direct classify_segment_vis hidden behind front tri");
    CHECK(occ_id == 55ULL, "direct classify_segment_vis returns occluder face 55");
    BrepVkHlrProjEdge e_front = { 10, 10, 20,  30, 10, 20,  BREP_VKHLR_EDGE_SILH, 1 };
    CHECK(leanqbe_brep_vkhlr_classify_segment_vis(&e_front, &sp0, &sp1, dpt, 1, &occ_id)
          == BREP_VKHLR_VIS_VISIBLE, "direct classify_segment_vis visible in front of tri");
    CHECK(occ_id == BREP_VKHLR_NO_OCCLUDER, "direct classify_segment_vis sets NO_OCCLUDER");
}

static void test_isometric_cube(void) {
    BrepVkHlrTri3 tris[16];
    BrepVkHlrPolyEdge edges[24];
    size_t nt = 0, ne = 0;
    build_box(0, 0, 0, 100, 100, 100, 1ULL, tris, &nt, edges, &ne, 1);
    CHECK(nt == 12 && ne == 18, "cube has 12 tris and 18 edges incl 6 coplanar diags");

    /* Generic asymmetric Pythagorean isometric camera s=7: d=(3,2,6), zero accidental overlaps */
    BrepVkHlrCamera c_s7 = make_cam(0, 0, 0,  6,-3,-2,  2, 6,-3,  3, 2, 6,  7);

    BrepVkHlrProjTri proj_tris[32];
    BrepVkHlrProjEdge proj_edges[32];
    BrepVkHlrSplitParam splits[128];
    BrepVkHlrOutSeg out_segs[128];

    BrepVkHlrWorkspace ws;
    memset(&ws, 0, sizeof(ws));
    ws.proj_tris = proj_tris;
    ws.cap_tris = 32;
    ws.edge_buf.edges = proj_edges;
    ws.edge_buf.cap = 32;
    ws.splits = splits;
    ws.cap_splits = 128;

    BrepVkHlrOutBuf ob;
    memset(&ob, 0, sizeof(ob));
    ob.segs = out_segs;
    ob.cap_segs = 128;

    /* Mode 1: include_creases=1, include_hidden=1 -> exact 9 visible + 3 hidden edges */
    BrepVkHlrSceneIn sc;
    memset(&sc, 0, sizeof(sc));
    sc.tris = tris; sc.n_tris = nt;
    sc.edges = edges; sc.n_edges = ne;
    sc.include_creases = 1ULL;
    sc.include_hidden = 1ULL;

    uint64_t rc = leanqbe_brep_vkhlr_run_hlr(&c_s7, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "isometric cube s=7 run_hlr ok");
    /* Verify exact per-edge partition: 9 visible edges (unsplit) + 3 back crease edges
     * (100% hidden behind front faces {2,4,6}, split cleanly wherever they cross front-face
     * triangulation diagonals). */
    CHECK(ws.n_front_tris == 6ULL, "cube has 6 front-facing tris (3 front faces)");
    CHECK(ws.edge_buf.count == 12ULL, "cube emits 12 sharp edges, 0 coplanar diags");
    CHECK(ob.n_visible == 9ULL, "cube s=7 has exactly 9 visible segments (9 visible edges)");
    CHECK(ob.n_segs >= 12ULL, "cube s=7 emits >= 12 classified segments");

    uint64_t edge_seen[12] = {0}, edge_vis[12] = {0}, edge_hid[12] = {0}, edge_kind[12] = {0};
    uint64_t edge_p[12] = {0}, edge_q[12] = {0};
    for (uint64_t i = 0; i < ob.n_segs; i++) {
        const BrepVkHlrOutSeg *s = &out_segs[i];
        CHECK(s->src_edge_id < 12ULL, "src_edge_id in range 0..11");
        uint64_t e = s->src_edge_id;
        CHECK(s->q0 > 0ULL && s->q1 > 0ULL && s->p0 <= s->q0 && s->p1 <= s->q1,
              "rational parameter bounds valid");
        CHECK((__uint128_t)s->p0 * s->q1 < (__uint128_t)s->p1 * s->q0,
              "strictly increasing sub-segment parameter interval");
        if (!edge_seen[e]) {
            CHECK(s->p0 == 0ULL, "first sub-segment of edge starts at t=0");
            edge_seen[e] = 1ULL;
            edge_kind[e] = s->edge_kind;
        } else {
            CHECK((__uint128_t)edge_p[e] * s->q0 == (__uint128_t)s->p0 * edge_q[e],
                  "contiguous rational partition of source edge");
            CHECK(s->edge_kind == edge_kind[e], "consistent edge_kind across splits");
        }
        edge_p[e] = s->p1;
        edge_q[e] = s->q1;
        if (s->vis_flag == BREP_VKHLR_VIS_HIDDEN) {
            edge_hid[e]++;
            /* Front faces of cube are +X (2), +Y (4), +Z (6) */
            CHECK(s->occluder_id == 2ULL || s->occluder_id == 4ULL || s->occluder_id == 6ULL,
                  "hidden cube sub-segment has concrete front-face occluder witness");
        } else {
            CHECK(s->vis_flag == BREP_VKHLR_VIS_VISIBLE, "vis_flag binary");
            CHECK(s->occluder_id == BREP_VKHLR_NO_OCCLUDER, "visible edge has NO_OCCLUDER");
            CHECK(s->p0 == 0ULL && s->p1 == s->q1, "visible cube edge unsplit [0, 1]");
            edge_vis[e]++;
        }
    }
    uint64_t n_vis_edges = 0, n_hid_edges = 0, n_silh = 0, n_cf = 0, n_cb = 0;
    for (uint64_t e = 0; e < 12ULL; e++) {
        CHECK(edge_seen[e] == 1ULL && edge_p[e] == edge_q[e],
              "source edge covered completely to t=1");
        if (edge_kind[e] == BREP_VKHLR_EDGE_SILH) n_silh++;
        else if (edge_kind[e] == BREP_VKHLR_EDGE_CREASE_F) n_cf++;
        else if (edge_kind[e] == BREP_VKHLR_EDGE_CREASE_B) n_cb++;
        if (edge_vis[e] > 0ULL && edge_hid[e] == 0ULL) n_vis_edges++;
        else if (edge_hid[e] > 0ULL && edge_vis[e] == 0ULL) n_hid_edges++;
    }
    CHECK(n_vis_edges == 9ULL && n_hid_edges == 3ULL,
          "cube s=7 has exact 9 visible + 3 completely hidden edges");
    CHECK(n_silh == 6ULL && n_cf == 3ULL && n_cb == 3ULL,
          "cube s=7: 6 silhouette + 3 front crease + 3 back crease");

    /* Mode 2: silhouette-only (include_creases=0, include_hidden=0) -> 6 outer contour edges */
    sc.include_creases = 0ULL;
    sc.include_hidden = 0ULL;
    rc = leanqbe_brep_vkhlr_run_hlr(&c_s7, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "cube silh-only run_hlr ok");
    CHECK(ob.n_segs == 6ULL && ob.n_visible == 6ULL, "cube silh-only emits 6 visible contour edges");

    /* Mode 3: s=3 isometric camera d=(2,2,1) */
    BrepVkHlrCamera c_s3 = make_cam(0, 0, 0, -2, 1, 2,  1,-2, 2,  2, 2, 1,  3);
    sc.include_creases = 1ULL;
    sc.include_hidden = 1ULL;
    rc = leanqbe_brep_vkhlr_run_hlr(&c_s3, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "cube s=3 run_hlr ok");
    uint64_t s3_hid_edges = 0;
    uint64_t s3_edge_hid[12] = {0};
    for (uint64_t i = 0; i < ob.n_segs; i++) {
        if (out_segs[i].vis_flag == BREP_VKHLR_VIS_HIDDEN && out_segs[i].src_edge_id < 12ULL) {
            s3_edge_hid[out_segs[i].src_edge_id] = 1ULL;
        }
    }
    for (uint64_t e = 0; e < 12ULL; e++) s3_hid_edges += s3_edge_hid[e];
    CHECK(ob.n_visible == 9ULL && s3_hid_edges == 3ULL,
          "cube s=3 has exact 9 visible + 3 hidden source edges");

    /* P1-1 regression: +Z axis-aligned orthographic cube with all 6 coplanar face diagonals
     * (4 grazing side-face diagonals have sl == 0 && sr == 0). Must emit 0 coplanar diagonals! */
    BrepVkHlrCamera c_z = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);
    BrepVkHlrEdgeBuf eb_z = { proj_edges, 32, 0, 0 };
    CHECK(leanqbe_brep_vkhlr_emit_poly_silh_edges(&c_z, edges, ne, 0ULL, &eb_z) == BREP_VKHLR_OK,
          "+Z ortho cube silh-only ok");
    CHECK(eb_z.count == 12ULL, "+Z ortho cube emits 12 true edges and 0 coplanar diagonals (mode=0)");
    for (uint64_t i = 0; i < eb_z.count; i++) {
        CHECK(proj_edges[i].src_edge_id < 12ULL, "+Z ortho emitted edge is non-diagonal (mode=0)");
    }
    eb_z.count = 0;
    CHECK(leanqbe_brep_vkhlr_emit_poly_silh_edges(&c_z, edges, ne, 1ULL, &eb_z) == BREP_VKHLR_OK,
          "+Z ortho cube +creases ok");
    CHECK(eb_z.count == 12ULL, "+Z ortho cube emits 12 true edges and 0 coplanar diagonals (mode=1)");
    for (uint64_t i = 0; i < eb_z.count; i++) {
        CHECK(proj_edges[i].src_edge_id < 12ULL, "+Z ortho emitted edge is non-diagonal (mode=1)");
    }
    /* Full run_hlr on +Z ortho cube with diagonals: 0 diagonals emitted in output stream */
    sc.include_creases = 1ULL;
    sc.include_hidden = 1ULL;
    rc = leanqbe_brep_vkhlr_run_hlr(&c_z, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "+Z ortho cube run_hlr ok");
    CHECK(ws.edge_buf.count == 12ULL, "+Z ortho run_hlr skips all 6 coplanar diagonals");
    for (uint64_t i = 0; i < ob.n_segs; i++) {
        CHECK(out_segs[i].src_edge_id < 12ULL, "+Z ortho output segment is non-diagonal");
    }
}

static void test_stacked_boxes_exact_half_split(void) {
    /* Axis-aligned orthographic camera looking from +Z toward -Z */
    BrepVkHlrCamera cam = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);

    /* Front occluder plate at z = 10 covering x in [50, 150], y in [-20, 20], face_id = 77 */
    BrepVkHlrTri3 tris[4];
    tris[0] = make_tri(50, -20, 10,  150, -20, 10,  150, 20, 10,  77ULL);
    tris[1] = make_tri(50, -20, 10,  150,  20, 10,   50, 20, 10,  77ULL);

    /* Two back edges at z = 0:
     *   Edge 0: (0, 0, 0) -> (100, 0, 0)  => exact split at t = 1/2 ([0, 1/2] vis, [1/2, 1] hid)
     *   Edge 1: (0, 5, 0) -> (200, 5, 0)  => exact splits at t = 1/4 (x=50), t = 9/16 (diag
     *           (50,-20)->(150,20) at x=112.5), and t = 3/4 (x=150): vis, hid, hid, vis */
    BrepVkHlrPolyEdge edges[2];
    edges[0] = make_edge(0, 0, 0,  100, 0, 0,  0, 0, 1,  0, 0, -1);
    edges[1] = make_edge(0, 5, 0,  200, 5, 0,  0, 0, 1,  0, 0, -1);

    BrepVkHlrProjTri proj_tris[16];
    BrepVkHlrProjEdge proj_edges[16];
    BrepVkHlrSplitParam splits[64];
    BrepVkHlrOutSeg out_segs[64];

    BrepVkHlrWorkspace ws;
    memset(&ws, 0, sizeof(ws));
    ws.proj_tris = proj_tris; ws.cap_tris = 16;
    ws.edge_buf.edges = proj_edges; ws.edge_buf.cap = 16;
    ws.splits = splits; ws.cap_splits = 64;

    BrepVkHlrOutBuf ob;
    memset(&ob, 0, sizeof(ob));
    ob.segs = out_segs; ob.cap_segs = 64;

    BrepVkHlrSceneIn sc;
    memset(&sc, 0, sizeof(sc));
    sc.tris = tris; sc.n_tris = 2;
    sc.edges = edges; sc.n_edges = 2;
    sc.include_creases = 1ULL;
    sc.include_hidden = 1ULL;

    uint64_t rc = leanqbe_brep_vkhlr_run_hlr(&cam, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "stacked boxes run_hlr ok");
    CHECK(ob.n_segs == 6ULL && ob.n_visible == 3ULL,
          "edge 0 (2 segs: vis+hid) + edge 1 (4 segs: vis+hid+hid+vis) = 6 segs, 3 vis");

    /* Verify exact t = 1/2 split on edge 0 */
    CHECK(out_segs[0].src_edge_id == 0ULL && out_segs[0].vis_flag == BREP_VKHLR_VIS_VISIBLE,
          "edge 0 first half visible");
    CHECK(out_segs[0].p0 == 0ULL && 2ULL * out_segs[0].p1 == out_segs[0].q1,
          "edge 0 first half is exact [0, 1/2]");
    CHECK(out_segs[1].src_edge_id == 0ULL && out_segs[1].vis_flag == BREP_VKHLR_VIS_HIDDEN,
          "edge 0 second half hidden");
    CHECK(2ULL * out_segs[1].p0 == out_segs[1].q0 && out_segs[1].p1 == out_segs[1].q1,
          "edge 0 second half is exact [1/2, 1]");
    CHECK(out_segs[1].occluder_id == 77ULL, "edge 0 second half occluded by face 77");

    /* Verify exact t = 1/4, 9/16, 3/4 splits on edge 1 */
    CHECK(out_segs[2].src_edge_id == 1ULL && out_segs[2].vis_flag == BREP_VKHLR_VIS_VISIBLE
          && out_segs[2].p0 == 0ULL && 4ULL * out_segs[2].p1 == out_segs[2].q1,
          "edge 1 [0, 1/4] visible");
    CHECK(out_segs[3].src_edge_id == 1ULL && out_segs[3].vis_flag == BREP_VKHLR_VIS_HIDDEN
          && 4ULL * out_segs[3].p0 == out_segs[3].q0
          && 16ULL * out_segs[3].p1 == 9ULL * out_segs[3].q1
          && out_segs[3].occluder_id == 77ULL,
          "edge 1 [1/4, 9/16] hidden by face 77");
    CHECK(out_segs[4].src_edge_id == 1ULL && out_segs[4].vis_flag == BREP_VKHLR_VIS_HIDDEN
          && 16ULL * out_segs[4].p0 == 9ULL * out_segs[4].q0
          && 4ULL * out_segs[4].p1 == 3ULL * out_segs[4].q1
          && out_segs[4].occluder_id == 77ULL,
          "edge 1 [9/16, 3/4] hidden by face 77");
    CHECK(out_segs[5].src_edge_id == 1ULL && out_segs[5].vis_flag == BREP_VKHLR_VIS_VISIBLE
          && 4ULL * out_segs[5].p0 == 3ULL * out_segs[5].q0
          && out_segs[5].p1 == out_segs[5].q1,
          "edge 1 [3/4, 1] visible");
}

static void test_cube_fully_occluded_by_plate(void) {
    BrepVkHlrCamera cam = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);
    BrepVkHlrTri3 tris[16];
    BrepVkHlrPolyEdge edges[24];
    size_t nt = 0, ne = 0;

    /* Giant front plate at z = 200 covering [-500, 500]^2 with face_id = 42 */
    tris[nt++] = make_tri(-500, -500, 200,  500, -500, 200,  500,  500, 200,  42ULL);
    tris[nt++] = make_tri(-500, -500, 200,  500,  500, 200, -500,  500, 200,  42ULL);
    /* Back cube [0, 100]^3 (edges only + its own faces) */
    build_box(0, 0, 0, 100, 100, 100, 1ULL, tris, &nt, edges, &ne, 0);

    BrepVkHlrProjTri proj_tris[32];
    BrepVkHlrProjEdge proj_edges[32];
    BrepVkHlrSplitParam splits[128];
    BrepVkHlrOutSeg out_segs[128];

    BrepVkHlrWorkspace ws;
    memset(&ws, 0, sizeof(ws));
    ws.proj_tris = proj_tris; ws.cap_tris = 32;
    ws.edge_buf.edges = proj_edges; ws.edge_buf.cap = 32;
    ws.splits = splits; ws.cap_splits = 128;

    BrepVkHlrOutBuf ob;
    memset(&ob, 0, sizeof(ob));
    ob.segs = out_segs; ob.cap_segs = 128;

    BrepVkHlrSceneIn sc;
    memset(&sc, 0, sizeof(sc));
    sc.tris = tris; sc.n_tris = nt;
    sc.edges = edges; sc.n_edges = ne;
    sc.include_creases = 1ULL;
    sc.include_hidden = 1ULL;

    uint64_t rc = leanqbe_brep_vkhlr_run_hlr(&cam, &sc, &ws, &ob);
    CHECK(rc == BREP_VKHLR_OK, "occluded cube run_hlr ok");
    CHECK(ob.n_visible == 0ULL && ob.n_segs >= 12ULL,
          "100% of cube edges hidden behind giant plate");
    for (uint64_t i = 0; i < ob.n_segs; i++) {
        CHECK(out_segs[i].vis_flag == BREP_VKHLR_VIS_HIDDEN, "every segment hidden");
        CHECK(out_segs[i].occluder_id == 42ULL, "every segment occluded by plate face 42");
    }
}

static void test_quadric_silhouettes(void) {
    BrepVkHlrCamera c_s3 = make_cam(0, 0, 0, -2, 1, 2,  1,-2, 2,  2, 2, 1,  3);
    BrepVkHlrCamera c_s7 = make_cam(0, 0, 0,  6,-3,-2,  2, 6,-3,  3, 2, 6,  7);

    /* 1. Cylinder side view: axis (0,0,1), view d=(2,2,1) -> t = a x d = (-2, 2, 0) */
    BrepVkHlrCylIn cyl = { 10, 20, 30,  0, 0, 1,  50, 0 };
    BrepVkHlrCylSilhOut cyl_out;
    CHECK(leanqbe_brep_vkhlr_emit_cyl_silh(&c_s3, &cyl, &cyl_out) == BREP_VKHLR_OK,
          "cyl side view ok");
    CHECK(cyl_out.has_silh == 1ULL, "cyl side view has silhouette");
    CHECK(cyl_out.tx == -2 && cyl_out.ty == 2 && cyl_out.tz == 0, "cyl tangent t = a x d");
    CHECK(cyl_out.tx * c_s3.dx + cyl_out.ty * c_s3.dy + cyl_out.tz * c_s3.dz == 0,
          "cyl grazing t.d == 0");
    CHECK(cyl_out.tx * cyl.ax + cyl_out.ty * cyl.ay + cyl_out.tz * cyl.az == 0,
          "cyl orthogonal t.a == 0");

    /* Cylinder end-on view: axis parallel to view_d -> has_silh = 0 */
    BrepVkHlrCylIn cyl_end = { 0, 0, 0,  2, 2, 1,  50, 0 };
    CHECK(leanqbe_brep_vkhlr_emit_cyl_silh(&c_s3, &cyl_end, &cyl_out) == BREP_VKHLR_OK,
          "cyl end-on ok");
    CHECK(cyl_out.has_silh == 0ULL && cyl_out.tx == 0 && cyl_out.ty == 0 && cyl_out.tz == 0,
          "cyl end-on has_silh == 0");

    /* 2. Sphere silhouette circle */
    BrepVkHlrSphereIn sph = { 10, 20, 30,  50 };
    BrepVkHlrSphereSilhOut sph_out;
    CHECK(leanqbe_brep_vkhlr_emit_sphere_silh(&c_s7, &sph, &sph_out) == BREP_VKHLR_OK,
          "sphere silh ok");
    CHECK(sph_out.r_scaled == 350 && sph_out.radius == 50 && sph_out.cam_s == 7,
          "sphere scaled radius = s * R");
    CHECK(sph_out.cu == 6 * 10 - 3 * 20 - 2 * 30, "sphere projected cu");

    /* 3. Cone silhouette discriminant: r=3, h=4, axis=(0,0,1) */
    BrepVkHlrConeIn cone = { 0, 0, 0,  0, 0, 1,  3, 4 };
    BrepVkHlrConeSilhOut cone_out;
    /* Side view d=(1,0,0), s=1 -> n_gen = 2 */
    BrepVkHlrCamera c_side = make_cam(0, 0, 0,  0, 1, 0,  0, 0, 1,  1, 0, 0,  1);
    CHECK(leanqbe_brep_vkhlr_emit_cone_silh(&c_side, &cone, &cone_out) == BREP_VKHLR_OK,
          "cone side ok");
    CHECK(cone_out.n_gen == 2ULL && cone_out.da == 0 && cone_out.cross_norm_sq == 1ULL,
          "cone side n_gen == 2");
    /* Exact grazing view d=(3,0,4), s=5: u=(0,5,0), v=(-4,0,3), d=(3,0,4) (det = +125) */
    BrepVkHlrCamera c_grz = make_cam(0, 0, 0,  0, 5, 0,  -4, 0, 3,  3, 0, 4,  5);
    CHECK(leanqbe_brep_vkhlr_check_camera(&c_grz) == BREP_VKHLR_OK, "cone grazing cam valid");
    CHECK(leanqbe_brep_vkhlr_emit_cone_silh(&c_grz, &cone, &cone_out) == BREP_VKHLR_OK,
          "cone grazing ok");
    CHECK(cone_out.n_gen == 1ULL && cone_out.da == 4 && cone_out.cross_norm_sq == 9ULL,
          "cone exact grazing n_gen == 1");
    /* Steep end-on view d=(0,0,1), s=1 -> n_gen = 0 */
    BrepVkHlrCamera c_top = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);
    CHECK(leanqbe_brep_vkhlr_emit_cone_silh(&c_top, &cone, &cone_out) == BREP_VKHLR_OK,
          "cone top ok");
    CHECK(cone_out.n_gen == 0ULL, "cone steep end-on n_gen == 0");
}

static void test_adversarial_fail_closed(void) {
    BrepVkHlrCamera cam = make_cam(0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1);

    /* Overflow coordinates */
    BrepVkHlrPt3 pt_ov = { 262145, 0, 0, 0 };
    BrepVkHlrProjPt pout;
    CHECK(leanqbe_brep_vkhlr_project_pt(&cam, &pt_ov, &pout) == BREP_VKHLR_ERR_CERT_FAIL,
          "project_pt overflow fails closed");

    /* P1-2 regression: seg_cross_param direct 2^40 overflow fails closed with ERR_CERT_FAIL (6) */
    const int64_t big40 = (int64_t)(1ULL << 40);
    BrepVkHlrProjEdge ov_edge = { big40, 0, 0,  100, 0, 0,  BREP_VKHLR_EDGE_SILH, 0 };
    BrepVkHlrProjEdge ok_edge = { 0, 50, 0,  100, 50, 0,  BREP_VKHLR_EDGE_SILH, 0 };
    BrepVkHlrSplitParam sp_ov = { 123ULL, 456ULL };
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&ov_edge, 50, 0, 50, 100, &sp_ov)
          == BREP_VKHLR_ERR_CERT_FAIL, "seg_cross_param edge u0=2^40 fails closed (6)");
    CHECK(sp_ov.p == 123ULL && sp_ov.q == 456ULL, "seg_cross_param error leaves out_param intact");
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&ok_edge, big40, 0, 50, 100, &sp_ov)
          == BREP_VKHLR_ERR_CERT_FAIL, "seg_cross_param cu0=2^40 fails closed (6)");
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&ok_edge, 50, -big40, 50, 100, &sp_ov)
          == BREP_VKHLR_ERR_CERT_FAIL, "seg_cross_param cv0=-2^40 fails closed (6)");
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&ok_edge, 50, 0, big40, 100, &sp_ov)
          == BREP_VKHLR_ERR_CERT_FAIL, "seg_cross_param cu1=2^40 fails closed (6)");
    CHECK(leanqbe_brep_vkhlr_seg_cross_param(&ok_edge, 50, 0, 50, -big40, &sp_ov)
          == BREP_VKHLR_ERR_CERT_FAIL, "seg_cross_param cv1=-2^40 fails closed (6)");
    CHECK(sp_ov.p == 123ULL && sp_ov.q == 456ULL, "seg_cross_param all 6s preserve out_param");

    /* Sort splits: q == 0 and p > q fail closed */
    BrepVkHlrSplitParam bad_spl[2] = { { 0, 1 }, { 2, 1 } };
    uint64_t n_spl = 2;
    CHECK(leanqbe_brep_vkhlr_sort_splits(bad_spl, &n_spl) == BREP_VKHLR_ERR_CERT_FAIL,
          "sort_splits p > q fails closed");
    bad_spl[1].p = 0; bad_spl[1].q = 0;
    CHECK(leanqbe_brep_vkhlr_sort_splits(bad_spl, &n_spl) == BREP_VKHLR_ERR_CERT_FAIL,
          "sort_splits q == 0 fails closed");

    /* Valid dedup sort check */
    BrepVkHlrSplitParam dup_spl[5] = { { 1, 1 }, { 2, 4 }, { 0, 1 }, { 1, 2 }, { 0, 3 } };
    n_spl = 5;
    CHECK(leanqbe_brep_vkhlr_sort_splits(dup_spl, &n_spl) == BREP_VKHLR_OK, "sort_splits ok");
    CHECK(n_spl == 3ULL && dup_spl[0].p == 0ULL
          && 2ULL * dup_spl[1].p == dup_spl[1].q
          && dup_spl[2].p == dup_spl[2].q,
          "sort_splits dedups 0/1, 0/3, 1/2, 2/4, 1/1 -> 3 strict monotone splits");

    /* Ray-triangle fail-closed on inverted / tampered area2 / bad denominator */
    BrepVkHlrProjEdge edge = { 0, 0, 0,  100, 0, 0,  1, 0 };
    BrepVkHlrProjTri bad_tri = { 0, 0, 10,  100, 0, 10,  0, 100, 10,  9999,  1, 0 };
    CHECK(leanqbe_brep_vkhlr_ray_hits_tri_front(&edge, 1, 2, &bad_tri)
          == BREP_VKHLR_ERR_CERT_FAIL, "tampered area2 fails closed");
    bad_tri.area2 = 10000;
    CHECK(leanqbe_brep_vkhlr_ray_hits_tri_front(&edge, 1, 0, &bad_tri)
          == BREP_VKHLR_ERR_CERT_FAIL, "q_den == 0 fails closed");
    CHECK(leanqbe_brep_vkhlr_ray_hits_tri_front(&edge, 3, 2, &bad_tri)
          == BREP_VKHLR_ERR_CERT_FAIL, "p_num > q_den fails closed");

    /* Capacity exhaustion tests -> BREP_VKHLR_ERR_CAPACITY (5) */
    BrepVkHlrSplitParam tiny_spl[2];
    uint64_t n_out = 0;
    CHECK(leanqbe_brep_vkhlr_split_edge_by_occluders(&edge, &bad_tri, 1, tiny_spl, 1, &n_out)
          == BREP_VKHLR_ERR_CAPACITY, "cap_splits < 2 returns CAPACITY");

    BrepVkHlrTri3 tris[16];
    BrepVkHlrPolyEdge edges[24];
    size_t nt = 0, ne = 0;
    build_box(0, 0, 0, 100, 100, 100, 1ULL, tris, &nt, edges, &ne, 0);
    BrepVkHlrCamera c_s7 = make_cam(0, 0, 0,  6,-3,-2,  2, 6,-3,  3, 2, 6,  7);

    BrepVkHlrProjTri proj_tris[16];
    BrepVkHlrProjEdge proj_edges[16];
    BrepVkHlrSplitParam splits[64];
    BrepVkHlrOutSeg out_segs[16];
    BrepVkHlrWorkspace ws;
    memset(&ws, 0, sizeof(ws));
    ws.proj_tris = proj_tris; ws.cap_tris = 2; /* too small for 6 front tris! */
    ws.edge_buf.edges = proj_edges; ws.edge_buf.cap = 16;
    ws.splits = splits; ws.cap_splits = 64;
    BrepVkHlrOutBuf ob = { out_segs, 16, 0, 0 };
    BrepVkHlrSceneIn sc = { tris, nt, edges, ne, 1ULL, 1ULL, 0, 0 };
    CHECK(leanqbe_brep_vkhlr_run_hlr(&c_s7, &sc, &ws, &ob) == BREP_VKHLR_ERR_CAPACITY,
          "small cap_tris returns CAPACITY");
    ws.cap_tris = 16; ws.edge_buf.cap = 4; /* too small for 12 cube edges! */
    CHECK(leanqbe_brep_vkhlr_run_hlr(&c_s7, &sc, &ws, &ob) == BREP_VKHLR_ERR_CAPACITY,
          "small cap_edges returns CAPACITY");
    ws.edge_buf.cap = 16; ob.cap_segs = 5; /* too small for 12 output segs! */
    CHECK(leanqbe_brep_vkhlr_run_hlr(&c_s7, &sc, &ws, &ob) == BREP_VKHLR_ERR_CAPACITY,
          "small cap_segs returns CAPACITY");
}

int main(void) {
    test_128bit_primitives();
    test_camera_and_projection();
    test_isometric_cube();
    test_stacked_boxes_exact_half_split();
    test_cube_fully_occluded_by_plate();
    test_quadric_silhouettes();
    test_adversarial_fail_closed();

    if (g_failures == 0) {
        printf("PASS: verified_vkernel_hlr_e2e_test (%d/%d checks, all 7 live-silicon suites green!)\n",
               g_checks, g_checks);
        return 0;
    }
    fprintf(stderr, "FAILED: %d check(s) failed\n", g_failures);
    return 1;
}

#endif
