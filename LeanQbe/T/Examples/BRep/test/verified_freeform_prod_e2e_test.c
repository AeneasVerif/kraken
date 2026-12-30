/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track D live-silicon x86-64 E2E test suite for `NativeBRepFreeformProd`
 * (verified pure-GPR Freeform NURBS Producer, 0 externs, 0 relocations, 0 floats).
 *
 * Build modes:
 *   1. Strong-link -O3:
 *        cc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_FREEFORM_PROD \
 *           -I runtime test/verified_freeform_prod_e2e_test.c verified_brep_freeform_prod_x64.o
 *   2. ASan + UBSan + LSan + guard pages:
 *        cc -std=c11 -O1 -g -fsanitize=address,undefined,leak -Wall -Wextra -Werror \
 *           -DBREP_LINK_VERIFIED_X64_FREEFORM_PROD -I runtime \
 *           test/verified_freeform_prod_e2e_test.c verified_brep_freeform_prod_x64.o
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_freeform_prod_proto.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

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

typedef struct {
    void  *base;
    size_t total_len;
    void  *ptr;
} GuardBuf;

/* Allocates [PROT_NONE guard][RW pages with payload flush against trailing guard][PROT_NONE]. */
static GuardBuf guard_alloc_right(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096U;
    size_t data_pages = (nbytes + page - 1U) / page;
    if (data_pages == 0U) data_pages = 1U;
    size_t total = (data_pages + 2U) * page;
    void *mem = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        fprintf(stderr, "mmap failed\n");
        exit(2);
    }
    if (mprotect(mem, page, PROT_NONE) != 0 ||
        mprotect((char *)mem + (data_pages + 1U) * page, page, PROT_NONE) != 0) {
        fprintf(stderr, "mprotect failed\n");
        exit(2);
    }
    size_t align_bytes = (nbytes + 7U) & ~(size_t)7U;
    char *end = (char *)mem + (data_pages + 1U) * page;
    GuardBuf g;
    g.base = mem;
    g.total_len = total;
    g.ptr = end - align_bytes;
    memset(g.ptr, 0, nbytes);
    return g;
}

static void guard_free(GuardBuf g) {
    if (g.base != NULL) munmap(g.base, g.total_len);
}

static int rat_pt3_eq(BrepFfpRatPt3 a, BrepFfpRatPt3 b) {
    return a.wx == b.wx && a.wy == b.wy && a.wz == b.wz && a.w == b.w;
}

static void verify_patch_eval_in_aabb(const BrepFfpPatch *p) {
    static const uint64_t grid_p[5] = {0, 1, 2, 3, 4};
    GuardBuf g_in = guard_alloc_right(sizeof(BrepFfpEvalIn));
    GuardBuf g_out = guard_alloc_right(sizeof(BrepFfpEvalOut));
    BrepFfpEvalIn *ein = (BrepFfpEvalIn *)g_in.ptr;
    BrepFfpEvalOut *eout = (BrepFfpEvalOut *)g_out.ptr;
    for (int iu = 0; iu < 5; iu++) {
        for (int iv = 0; iv < 5; iv++) {
            memset(ein, 0, sizeof(*ein));
            ein->pu = grid_p[iu];
            ein->qu = 4;
            ein->pv = grid_p[iv];
            ein->qv = 4;
            ein->check_aabb = 1;
            uint64_t rc = leanqbe_brep_ffp_eval_bezier_surf_box(p, ein, eout);
            CHECK(rc == BREP_FFP_OK, "eval_bezier_surf_box must succeed on produced patch");
            CHECK(eout->pt.w > 0, "evaluated homogeneous weight must be strictly positive");
            CHECK(eout->computed_aabb.scale_den == 1, "computed_aabb scale_den == 1");
            CHECK(eout->computed_aabb.xmin * eout->pt.w <= eout->pt.wx &&
                  eout->pt.wx <= eout->computed_aabb.xmax * eout->pt.w,
                  "evaluated X inside convex-hull AABB");
            CHECK(eout->computed_aabb.ymin * eout->pt.w <= eout->pt.wy &&
                  eout->pt.wy <= eout->computed_aabb.ymax * eout->pt.w,
                  "evaluated Y inside convex-hull AABB");
            CHECK(eout->computed_aabb.zmin * eout->pt.w <= eout->pt.wz &&
                  eout->pt.wz <= eout->computed_aabb.zmax * eout->pt.w,
                  "evaluated Z inside convex-hull AABB");
            if (iu == 0 && iv == 0) {
                BrepFfpRatPt3 c00 = p->ctrl[0];
                CHECK(eout->pt.wx * c00.w == c00.wx * eout->pt.w &&
                      eout->pt.wy * c00.w == c00.wy * eout->pt.w &&
                      eout->pt.wz * c00.w == c00.wz * eout->pt.w,
                      "corner (0,0) interpolation exact");
            }
            if (iu == 4 && iv == 4) {
                BrepFfpRatPt3 c11 = p->ctrl[p->deg_u * 4 + p->deg_v];
                CHECK(eout->pt.wx * c11.w == c11.wx * eout->pt.w &&
                      eout->pt.wy * c11.w == c11.wy * eout->pt.w &&
                      eout->pt.wz * c11.w == c11.wz * eout->pt.w,
                      "corner (1,1) interpolation exact");
            }
        }
    }
    guard_free(g_in);
    guard_free(g_out);
}

/* 1. Closed 2D cubic rational Bezier + line profile extrusion on rotated 3-4-5 workplane */
static void test_extrude_bezier2d(void) {
    GuardBuf g_wp = guard_alloc_right(sizeof(BrepFfpFrame));
    GuardBuf g_segs = guard_alloc_right(2 * sizeof(BrepFfpBezier2DSeg));
    GuardBuf g_in = guard_alloc_right(sizeof(BrepFfpExtrudeIn));
    GuardBuf g_patches = guard_alloc_right(2 * sizeof(BrepFfpPatch));
    GuardBuf g_buf = guard_alloc_right(sizeof(BrepFfpPatchBuf));

    BrepFfpFrame *wp = (BrepFfpFrame *)g_wp.ptr;
    wp->ox = 5; wp->oy = -3; wp->oz = 2;
    wp->ux = 3; wp->uy = 4;  wp->uz = 0;
    wp->vx = -4; wp->vy = 3; wp->vz = 0;
    wp->wx = 0; wp->wy = 0;  wp->wz = 5;
    wp->s  = 5; wp->curv_num = 0;

    /* Closed D-shape: seg 0 = cubic rational Bezier arc, seg 1 = closing straight line */
    BrepFfpBezier2DSeg *segs = (BrepFfpBezier2DSeg *)g_segs.ptr;
    segs[0].wu0 = 0;  segs[0].wv0 = 0;  segs[0].w0 = 1;
    segs[0].wu1 = 10; segs[0].wv1 = 0;  segs[0].w1 = 2;
    segs[0].wu2 = 10; segs[0].wv2 = 20; segs[0].w2 = 2;
    segs[0].wu3 = 0;  segs[0].wv3 = 10; segs[0].w3 = 1;
    segs[0].seg_kind = BREP_FFP_SEG_CUBIC;

    segs[1].wu0 = 0; segs[1].wv0 = 10; segs[1].w0 = 1;
    segs[1].wu1 = 0; segs[1].wv1 = 7;  segs[1].w1 = 1;
    segs[1].wu2 = 0; segs[1].wv2 = 3;  segs[1].w2 = 1;
    segs[1].wu3 = 0; segs[1].wv3 = 0;  segs[1].w3 = 1;
    segs[1].seg_kind = BREP_FFP_SEG_LINE;

    BrepFfpExtrudeIn *ein = (BrepFfpExtrudeIn *)g_in.ptr;
    ein->wp = wp; ein->segs = segs; ein->n_segs = 2; ein->height = 12;

    BrepFfpPatch *patches = (BrepFfpPatch *)g_patches.ptr;
    BrepFfpPatchBuf *pbuf = (BrepFfpPatchBuf *)g_buf.ptr;
    pbuf->patches = patches; pbuf->cap = 2; pbuf->count = 0;

    uint64_t rc = leanqbe_brep_ffp_extrude_bezier2d(ein, pbuf);
    CHECK(rc == BREP_FFP_OK, "extrude_bezier2d valid D-shape must succeed");
    CHECK(pbuf->count == 2, "extrude_bezier2d must emit 2 degree-(3,1) patches");
    for (uint64_t i = 0; i < 2; i++) {
        CHECK(patches[i].deg_u == 3 && patches[i].deg_v == 1, "extrude patch deg=(3,1)");
        CHECK(patches[i].n_knots_u == 8 && patches[i].n_knots_v == 4, "extrude knot counts");
        CHECK(patches[i].knots_u[0] == 0 && patches[i].knots_u[3] == 0 &&
              patches[i].knots_u[4] == 1 && patches[i].knots_u[7] == 1,
              "extrude clamped uniform U knots [0,0,0,0,1,1,1,1]");
        CHECK(patches[i].knots_v[0] == 0 && patches[i].knots_v[1] == 0 &&
              patches[i].knots_v[2] == 1 && patches[i].knots_v[3] == 1,
              "extrude clamped uniform V knots [0,0,1,1]");
        verify_patch_eval_in_aabb(&patches[i]);
    }
    /* Watertight closed-loop seam check: U=1 of patch i == U=0 of patch (i+1)%2 */
    for (int j = 0; j <= 1; j++) {
        CHECK(rat_pt3_eq(patches[0].ctrl[3 * 4 + j], patches[1].ctrl[0 * 4 + j]),
              "extrude watertight seam 0->1");
        CHECK(rat_pt3_eq(patches[1].ctrl[3 * 4 + j], patches[0].ctrl[0 * 4 + j]),
              "extrude watertight seam 1->0");
    }

    /* Negative: capacity overflow -> BREP_FFP_ERR_CAPACITY (5) */
    pbuf->cap = 1;
    CHECK(leanqbe_brep_ffp_extrude_bezier2d(ein, pbuf) == BREP_FFP_ERR_CAPACITY,
          "extrude capacity too small must return 5");
    pbuf->cap = 2;

    /* Negative: open loop mismatch -> BREP_FFP_ERR_CERT_FAIL (6) */
    segs[1].wv3 = 1;
    CHECK(leanqbe_brep_ffp_extrude_bezier2d(ein, pbuf) == BREP_FFP_ERR_CERT_FAIL,
          "extrude open loop must return 6");
    segs[1].wv3 = 0;

    /* Negative: zero extrusion height -> BREP_FFP_ERR_CERT_FAIL (6) */
    ein->height = 0;
    CHECK(leanqbe_brep_ffp_extrude_bezier2d(ein, pbuf) == BREP_FFP_ERR_CERT_FAIL,
          "extrude zero height must return 6");

    guard_free(g_wp);
    guard_free(g_segs);
    guard_free(g_in);
    guard_free(g_patches);
    guard_free(g_buf);
}

/* 2. Multi-station square-to-octagon smooth loft (mode=0 ruled AND mode=1 cubic C1) */
static void test_loft_ruled_and_cubic(void) {
    /* 4 stations x 4 loop points (deg_u = 1 => 4 segs/span, 3 spans => 12 patches) */
    const uint64_t m_st = 4;
    const uint64_t n_pts = 4;
    const uint64_t n_patches = (m_st - 1) * n_pts;
    GuardBuf g_st = guard_alloc_right(m_st * n_pts * sizeof(BrepFfpRatPt3));
    GuardBuf g_in = guard_alloc_right(sizeof(BrepFfpLoftIn));
    GuardBuf g_patches = guard_alloc_right(n_patches * sizeof(BrepFfpPatch));
    GuardBuf g_buf = guard_alloc_right(sizeof(BrepFfpPatchBuf));

    BrepFfpRatPt3 *st = (BrepFfpRatPt3 *)g_st.ptr;
    static const int64_t rad[4] = {20, 16, 12, 18};
    static const int64_t zs[4]  = {0,  15, 30, 45};
    static const int64_t dx[4]  = {1, 0, -1, 0};
    static const int64_t dy[4]  = {0, 1, 0, -1};
    for (uint64_t k = 0; k < m_st; k++) {
        for (uint64_t i = 0; i < n_pts; i++) {
            BrepFfpRatPt3 *q = &st[k * n_pts + i];
            q->wx = rad[k] * dx[i];
            q->wy = rad[k] * dy[i];
            q->wz = zs[k];
            q->w  = 1;
        }
    }

    BrepFfpLoftIn *lin = (BrepFfpLoftIn *)g_in.ptr;
    lin->stations = st; lin->n_stations = m_st; lin->n_pts = n_pts; lin->deg_u = 1;

    BrepFfpPatch *patches = (BrepFfpPatch *)g_patches.ptr;
    BrepFfpPatchBuf *pbuf = (BrepFfpPatchBuf *)g_buf.ptr;
    pbuf->patches = patches; pbuf->cap = n_patches;

    for (uint64_t mode = 0; mode <= 1; mode++) {
        lin->mode = mode;
        pbuf->count = 0;
        uint64_t rc = leanqbe_brep_ffp_loft_ruled_and_cubic(lin, pbuf);
        CHECK(rc == BREP_FFP_OK, "loft must succeed for ruled and cubic modes");
        CHECK(pbuf->count == n_patches, "loft must emit (m-1)*n_segs patches");
        uint64_t dv = (mode == BREP_FFP_MODE_CUBIC) ? 3 : 1;
        for (uint64_t p = 0; p < n_patches; p++) {
            CHECK(patches[p].deg_u == 1 && patches[p].deg_v == dv, "loft degrees exact");
            verify_patch_eval_in_aabb(&patches[p]);
        }
        /* Watertight U-seams around each ring & V-seams between adjacent spans */
        for (uint64_t k = 0; k < m_st - 1; k++) {
            for (uint64_t s = 0; s < n_pts; s++) {
                uint64_t s_nxt = (s + 1) % n_pts;
                const BrepFfpPatch *p1 = &patches[k * n_pts + s];
                const BrepFfpPatch *p2 = &patches[k * n_pts + s_nxt];
                for (uint64_t j = 0; j <= dv; j++) {
                    CHECK(rat_pt3_eq(p1->ctrl[1 * 4 + j], p2->ctrl[0 * 4 + j]),
                          "loft watertight U-seam");
                }
                if (k + 2 < m_st) {
                    const BrepFfpPatch *p_next = &patches[(k + 1) * n_pts + s];
                    for (uint64_t a = 0; a <= 1; a++) {
                        CHECK(rat_pt3_eq(p1->ctrl[a * 4 + dv], p_next->ctrl[a * 4 + 0]),
                              "loft watertight V-seam");
                        if (mode == BREP_FFP_MODE_CUBIC) {
                            /* C1 tangent continuity: P3 - P2 == Q1 - Q0 */
                            BrepFfpRatPt3 a3 = p1->ctrl[a * 4 + 3];
                            BrepFfpRatPt3 a2 = p1->ctrl[a * 4 + 2];
                            BrepFfpRatPt3 b0 = p_next->ctrl[a * 4 + 0];
                            BrepFfpRatPt3 b1 = p_next->ctrl[a * 4 + 1];
                            CHECK(a3.wx - a2.wx == b1.wx - b0.wx &&
                                  a3.wy - a2.wy == b1.wy - b0.wy &&
                                  a3.wz - a2.wz == b1.wz - b0.wz &&
                                  a3.w  - a2.w  == b1.w  - b0.w,
                                  "cubic loft C1 tangent continuity across V-seam");
                        }
                    }
                }
            }
        }
    }

    guard_free(g_st);
    guard_free(g_in);
    guard_free(g_patches);
    guard_free(g_buf);
}

/* 3. 90-degree swept pipe elbow with orthonormal Bishop frames + foldback rejection */
static void test_pipe_sweep_frames(void) {
    /* 3 orthonormal frames turning 90 deg in XZ plane using 3-4-5 Pythagorean rotation */
    const uint64_t n_fr = 3;
    const uint64_t n_pr = 4;
    const uint64_t n_patches = (n_fr - 1) * n_pr;
    GuardBuf g_fr = guard_alloc_right(n_fr * sizeof(BrepFfpFrame));
    GuardBuf g_pr = guard_alloc_right(n_pr * sizeof(BrepFfpRatPt2));
    GuardBuf g_in = guard_alloc_right(sizeof(BrepFfpPipeIn));
    GuardBuf g_patches = guard_alloc_right(n_patches * sizeof(BrepFfpPatch));
    GuardBuf g_buf = guard_alloc_right(sizeof(BrepFfpPatchBuf));

    BrepFfpFrame *fr = (BrepFfpFrame *)g_fr.ptr;
    /* Frame 0: at (0,0,0), N=(5,0,0), B=(0,5,0), T=(0,0,5), s=5, curv=1/50 */
    fr[0].ox = 0;  fr[0].oy = 0; fr[0].oz = 0;
    fr[0].ux = 5;  fr[0].uy = 0; fr[0].uz = 0;
    fr[0].vx = 0;  fr[0].vy = 5; fr[0].vz = 0;
    fr[0].wx = 0;  fr[0].wy = 0; fr[0].wz = 5;
    fr[0].s  = 5;  fr[0].curv_num = 1;

    /* Frame 1: rotated in XZ by (3,4,5), N=(3,0,-4), B=(0,5,0), T=(4,0,3), s=5, curv=1/50 */
    fr[1].ox = 10; fr[1].oy = 0; fr[1].oz = 30;
    fr[1].ux = 3;  fr[1].uy = 0; fr[1].uz = -4;
    fr[1].vx = 0;  fr[1].vy = 5; fr[1].vz = 0;
    fr[1].wx = 4;  fr[1].wy = 0; fr[1].wz = 3;
    fr[1].s  = 5;  fr[1].curv_num = 1;

    /* Frame 2: rotated 90 deg, N=(0,0,-5), B=(0,5,0), T=(5,0,0), s=5, curv=1/50 */
    fr[2].ox = 40; fr[2].oy = 0; fr[2].oz = 50;
    fr[2].ux = 0;  fr[2].uy = 0; fr[2].uz = -5;
    fr[2].vx = 0;  fr[2].vy = 5; fr[2].vz = 0;
    fr[2].wx = 5;  fr[2].wy = 0; fr[2].wz = 0;
    fr[2].s  = 5;  fr[2].curv_num = 1;

    /* Square cross-section radius = 10 (< 50 bend radius => clearance 10/50 < 1) */
    BrepFfpRatPt2 *pr = (BrepFfpRatPt2 *)g_pr.ptr;
    pr[0].wu = 10;  pr[0].wv = 0;   pr[0].w = 1;
    pr[1].wu = 0;   pr[1].wv = 10;  pr[1].w = 1;
    pr[2].wu = -10; pr[2].wv = 0;   pr[2].w = 1;
    pr[3].wu = 0;   pr[3].wv = -10; pr[3].w = 1;

    BrepFfpPipeIn *pin = (BrepFfpPipeIn *)g_in.ptr;
    pin->frames = fr; pin->n_frames = n_fr;
    pin->profile = pr; pin->n_prof_pts = n_pr;
    pin->deg_u = 1; pin->curv_den = 50; pin->mode = BREP_FFP_MODE_CUBIC;

    BrepFfpPatch *patches = (BrepFfpPatch *)g_patches.ptr;
    BrepFfpPatchBuf *pbuf = (BrepFfpPatchBuf *)g_buf.ptr;
    pbuf->patches = patches; pbuf->cap = n_patches; pbuf->count = 0;

    uint64_t rc = leanqbe_brep_ffp_pipe_sweep_frames(pin, pbuf);
    CHECK(rc == BREP_FFP_OK, "pipe_sweep_frames valid 90-deg elbow must succeed");
    CHECK(pbuf->count == n_patches, "pipe must emit 8 patches");
    for (uint64_t p = 0; p < n_patches; p++) {
        CHECK(patches[p].deg_u == 1 && patches[p].deg_v == 3, "pipe cubic patch deg=(1,3)");
        verify_patch_eval_in_aabb(&patches[p]);
    }
    /* Shared ring V-seam watertightness between span 0 and span 1 */
    for (uint64_t s = 0; s < n_pr; s++) {
        for (uint64_t a = 0; a <= 1; a++) {
            CHECK(rat_pt3_eq(patches[s].ctrl[a * 4 + 3], patches[n_pr + s].ctrl[a * 4 + 0]),
                  "pipe elbow watertight shared ring");
        }
    }

    /* Negative 1: tight bend causing self-intersecting foldback (r=10, curv=5/50=1/10 => r*k=1) */
    fr[1].curv_num = 5;
    CHECK(leanqbe_brep_ffp_pipe_sweep_frames(pin, pbuf) == BREP_FFP_ERR_FOLDBACK,
          "pipe foldback r*k == 1 must return BREP_FFP_ERR_FOLDBACK (7)");
    fr[1].curv_num = 1;

    /* Negative 2: non-orthonormal frame must return BREP_FFP_ERR_CERT_FAIL (6) */
    fr[1].ux = 4;
    CHECK(leanqbe_brep_ffp_pipe_sweep_frames(pin, pbuf) == BREP_FFP_ERR_CERT_FAIL,
          "pipe non-orthonormal frame must return 6");

    guard_free(g_fr);
    guard_free(g_pr);
    guard_free(g_in);
    guard_free(g_patches);
    guard_free(g_buf);
}

/* 4. Negative check on eval_bezier_surf_box corrupted AABB */
static void test_eval_corrupted_aabb(void) {
    GuardBuf g_p = guard_alloc_right(sizeof(BrepFfpPatch));
    GuardBuf g_in = guard_alloc_right(sizeof(BrepFfpEvalIn));
    GuardBuf g_out = guard_alloc_right(sizeof(BrepFfpEvalOut));
    BrepFfpPatch *p = (BrepFfpPatch *)g_p.ptr;
    p->deg_u = 1; p->deg_v = 1; p->n_knots_u = 4; p->n_knots_v = 4;
    p->aabb.xmin = 0; p->aabb.xmax = 5; /* too small for ctrl wx=10! */
    p->aabb.ymin = 0; p->aabb.ymax = 10;
    p->aabb.zmin = 0; p->aabb.zmax = 0;
    p->aabb.scale_den = 1;
    p->ctrl[0] = (BrepFfpRatPt3){0, 0, 0, 1};
    p->ctrl[1] = (BrepFfpRatPt3){0, 10, 0, 1};
    p->ctrl[4] = (BrepFfpRatPt3){10, 0, 0, 1};
    p->ctrl[5] = (BrepFfpRatPt3){10, 10, 0, 1};

    BrepFfpEvalIn *ein = (BrepFfpEvalIn *)g_in.ptr;
    ein->pu = 1; ein->qu = 2; ein->pv = 1; ein->qv = 2; ein->check_aabb = 1;
    BrepFfpEvalOut *eout = (BrepFfpEvalOut *)g_out.ptr;
    CHECK(leanqbe_brep_ffp_eval_bezier_surf_box(p, ein, eout) == BREP_FFP_ERR_CERT_FAIL,
          "corrupted AABB with check_aabb=1 must be rejected");
    ein->check_aabb = 0;
    CHECK(leanqbe_brep_ffp_eval_bezier_surf_box(p, ein, eout) == BREP_FFP_OK,
          "check_aabb=0 must succeed and compute exact tight AABB");
    CHECK(eout->computed_aabb.xmin == 0 && eout->computed_aabb.xmax == 10 &&
          eout->computed_aabb.ymin == 0 && eout->computed_aabb.ymax == 10,
          "computed tight AABB exact");
    guard_free(g_p);
    guard_free(g_in);
    guard_free(g_out);
}

int main(void) {
    test_extrude_bezier2d();
    test_loft_ruled_and_cubic();
    test_pipe_sweep_frames();
    test_eval_corrupted_aabb();
    if (g_failures == 0) {
        printf("PASS: verified_freeform_prod_e2e_test (%d checks, 0 failures)\n", g_checks);
        return 0;
    }
    fprintf(stderr, "FAIL: verified_freeform_prod_e2e_test (%d/%d failed)\n",
            g_failures, g_checks);
    return 1;
}
