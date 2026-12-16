/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-2 End-to-End Silicon, Adversarial Boundary, Live Runtime, &
 * AP214 STEP / FreeCAD Verification Suite for `NativeBRepProfileProd`
 * (14 exported pure-GPR x86-64 symbols / 21 verified fns).
 */
#include "brep_profiles.h"

#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;

#define CHECK(cond, msg)                                                           \
    do {                                                                           \
        if (!(cond)) {                                                             \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));      \
            exit(1);                                                               \
        }                                                                          \
        g_pass++;                                                                  \
    } while (0)

static BrepProfSeg mk_line(i64 x0, i64 y0, i64 x1, i64 y1, u64 eid) {
    BrepProfSeg s;
    memset(&s, 0, sizeof(s));
    s.kind = BREP_PPROD_SEG_LINE;
    s.x0 = x0; s.y0 = y0; s.x1 = x1; s.y1 = y1;
    s.entity_id = eid;
    return s;
}

static BrepProfSeg mk_arc(u64 kind, i64 x0, i64 y0, i64 x1, i64 y1, i64 cx, i64 cy, u64 eid) {
    BrepProfSeg s;
    memset(&s, 0, sizeof(s));
    s.kind = kind;
    s.x0 = x0; s.y0 = y0; s.x1 = x1; s.y1 = y1;
    s.cx = cx; s.cy = cy;
    s.entity_id = eid;
    return s;
}

static void test_validators_and_adversarial_boundaries(BrepCtx *ctx) {
    BrepProfSeg ok = mk_line(0, 0, 10, 0, 1);
    CHECK(leanqbe_brep_prof_check_seg_2d(&ok, 0ULL) == BREP_OK, "valid line extrude");
    CHECK(leanqbe_brep_prof_check_seg_2d(&ok, 1ULL) == BREP_OK, "valid line revolve");
    CHECK(leanqbe_brep_prof_check_seg_2d(&ok, 2ULL) == BREP_ERR_CERT_FAIL, "bad is_revolve");

    /* Exact boundary +/-2^18 accepted; +/-(2^18+1), INT64_MIN, INT64_MAX rejected */
    BrepProfSeg bnd_ok = mk_line(-262144LL, -262144LL, 262144LL, 262144LL, 1);
    CHECK(leanqbe_brep_prof_check_seg_2d(&bnd_ok, 0ULL) == BREP_OK, "exact +/-2^18 accepted");

    const i64 bad_vals[4] = { 262145LL, -262145LL, INT64_MIN, INT64_MAX };
    for (int i = 0; i < 4; i++) {
        BrepProfSeg s0 = mk_line(bad_vals[i], 0, 10, 0, 1);
        BrepProfSeg s1 = mk_line(0, bad_vals[i], 10, 0, 1);
        BrepProfSeg s2 = mk_line(0, 0, bad_vals[i], 0, 1);
        BrepProfSeg s3 = mk_line(0, 0, 10, bad_vals[i], 1);
        BrepProfSeg s4 = mk_arc(BREP_PPROD_SEG_ARC_CCW, 10, 0, 0, 10, bad_vals[i], 0, 1);
        BrepProfSeg s5 = mk_arc(BREP_PPROD_SEG_ARC_CCW, 10, 0, 0, 10, 0, bad_vals[i], 1);
        CHECK(leanqbe_brep_prof_check_seg_2d(&s0, 0ULL) == BREP_ERR_CERT_FAIL, "x0 oob/extremal");
        CHECK(leanqbe_brep_prof_check_seg_2d(&s1, 0ULL) == BREP_ERR_CERT_FAIL, "y0 oob/extremal");
        CHECK(leanqbe_brep_prof_check_seg_2d(&s2, 0ULL) == BREP_ERR_CERT_FAIL, "x1 oob/extremal");
        CHECK(leanqbe_brep_prof_check_seg_2d(&s3, 0ULL) == BREP_ERR_CERT_FAIL, "y1 oob/extremal");
        CHECK(leanqbe_brep_prof_check_seg_2d(&s4, 0ULL) == BREP_ERR_CERT_FAIL, "cx oob/extremal");
        CHECK(leanqbe_brep_prof_check_seg_2d(&s5, 0ULL) == BREP_ERR_CERT_FAIL, "cy oob/extremal");
    }

    BrepProfSeg deg = mk_line(5, 5, 5, 5, 1);
    CHECK(leanqbe_brep_prof_check_seg_2d(&deg, 0ULL) == BREP_ERR_CERT_FAIL, "zero-length seg");

    BrepProfSeg bad_arc = mk_arc(BREP_PPROD_SEG_ARC_CCW, 10, 0, 0, 11, 0, 0, 2);
    CHECK(leanqbe_brep_prof_check_seg_2d(&bad_arc, 0ULL) == BREP_ERR_CERT_FAIL, "unequal arc R");

    BrepProfSeg pole_arc = mk_arc(BREP_PPROD_SEG_ARC_CCW, 0, -10, 0, 10, 0, 0, 2);
    CHECK(leanqbe_brep_prof_check_seg_2d(&pole_arc, 1ULL) == BREP_ERR_CERT_FAIL,
          "revolve rejects 180-deg pole-to-pole arc");

    BrepProfSeg neg_r = mk_line(-1, 0, 5, 0, 1);
    CHECK(leanqbe_brep_prof_check_seg_2d(&neg_r, 1ULL) == BREP_ERR_CERT_FAIL, "r < 0 revolve");

    /* Reversed CW outer square rejected */
    BrepProfSeg cw[4] = {
        mk_line(0, 0, 0, 10, 1), mk_line(0, 10, 10, 10, 2),
        mk_line(10, 10, 10, 0, 3), mk_line(10, 0, 0, 0, 4)
    };
    BrepProfLoop lp = { 0ULL, 4ULL, 0ULL, 0ULL };
    BrepProfInput inp = { &lp, 1ULL, cw, 4ULL };
    CHECK(leanqbe_brep_prof_check_loop_2d(cw, 4ULL, &lp, 0ULL) == BREP_ERR_CERT_FAIL,
          "CW outer rejected");
    CHECK(leanqbe_brep_prof_check_profile_2d(&inp, 0ULL) == BREP_ERR_CERT_FAIL,
          "profile rejects CW outer");

    /* Adversarial 6*M wraparound & n_segs / n_loops overflow guards */
    BrepProfSeg sq[4] = {
        mk_line(0, 0, 10, 0, 1), mk_line(10, 0, 10, 10, 2),
        mk_line(10, 10, 0, 10, 3), mk_line(0, 10, 0, 0, 4)
    };
    BrepProfInput wrap_inp = { &lp, 1ULL, sq, 0x5555555555555555ULL };
    CHECK(leanqbe_brep_prof_check_profile_2d(&wrap_inp, 0ULL) == BREP_ERR_CERT_FAIL,
          "6*M wraparound n_segs=0x5555... rejected");
    BrepProfInput over_segs = { &lp, 1ULL, sq, BREP_PPROD_MAX_SEGS + 1ULL };
    CHECK(leanqbe_brep_prof_check_profile_2d(&over_segs, 0ULL) == BREP_ERR_CERT_FAIL,
          "n_segs > MAX_SEGS rejected");
    BrepProfInput zero_lps = { &lp, 0ULL, sq, 4ULL };
    CHECK(leanqbe_brep_prof_check_profile_2d(&zero_lps, 0ULL) == BREP_ERR_CERT_FAIL,
          "n_loops == 0 rejected");

    /* Extrude z0 >= z1 and extremal z bounds rejected */
    BrepProfInput valid_sq = { &lp, 1ULL, sq, 4ULL };
    BrepProfVert3 vs[8];
    BrepProfSurf  sf[6];
    BrepProfFace  fa[6];
    BrepProfHe    he[24];
    BrepProfOutBufs bufs = { vs, 8ULL, sf, 6ULL, fa, 6ULL, he, 24ULL };
    BrepProfCounts cnt;
    memset(&cnt, 0, sizeof(cnt));

    const i64 bad_z[5][2] = {
        { 5LL, 5LL }, { 6LL, 5LL }, { -262145LL, 5LL }, { 0LL, 262145LL }, { INT64_MIN, INT64_MAX }
    };
    for (int i = 0; i < 5; i++) {
        BrepProfExtrudeParams bad_ext = { bad_z[i][0], bad_z[i][1], 1ULL, 2ULL };
        CHECK(brep_profile_prod_extrude_x64(ctx, &valid_sq, &bad_ext, &bufs, &cnt)
              == BREP_ERR_CERT_FAIL, "invalid z0/z1 rejected");
    }

    /* P2-2 NULL inner pointer checks on live C11 wrappers */
    BrepProfExtrudeParams good_ext = { 0LL, 5LL, 1ULL, 2ULL };
    BrepProfRevolveParams good_rev = { 1ULL, 0ULL, 0LL, 1LL, 1ULL, 2ULL, 0ULL, 0ULL };
    BrepProfInput null_lps = { NULL, 1ULL, sq, 4ULL };
    BrepProfInput null_sgs = { &lp, 1ULL, NULL, 4ULL };
    CHECK(brep_profile_prod_extrude_x64(ctx, &null_lps, &good_ext, &bufs, &cnt)
          == BREP_ERR_CERT_FAIL, "extrude wrapper rejects NULL inp->loops");
    CHECK(brep_profile_prod_extrude_x64(ctx, &null_sgs, &good_ext, &bufs, &cnt)
          == BREP_ERR_CERT_FAIL, "extrude wrapper rejects NULL inp->segs");
    CHECK(brep_profile_prod_revolve_x64(ctx, &null_lps, &good_rev, &bufs, &cnt)
          == BREP_ERR_CERT_FAIL, "revolve wrapper rejects NULL inp->loops");
    CHECK(brep_profile_prod_revolve_x64(ctx, &null_sgs, &good_rev, &bufs, &cnt)
          == BREP_ERR_CERT_FAIL, "revolve wrapper rejects NULL inp->segs");
    for (int f = 0; f < 4; f++) {
        BrepProfOutBufs nb = bufs;
        if (f == 0) nb.verts = NULL;
        else if (f == 1) nb.surfs = NULL;
        else if (f == 2) nb.faces = NULL;
        else nb.hes = NULL;
        CHECK(brep_profile_prod_extrude_x64(ctx, &valid_sq, &good_ext, &nb, &cnt)
              == BREP_ERR_CERT_FAIL, "extrude wrapper rejects NULL buf ptr with cap > 0");
        CHECK(brep_profile_prod_revolve_x64(ctx, &valid_sq, &good_rev, &nb, &cnt)
              == BREP_ERR_CERT_FAIL, "revolve wrapper rejects NULL buf ptr with cap > 0");
    }

    /* Bad revolve parameter combinations rejected */
    const BrepProfRevolveParams bad_revs[6] = {
        { 2ULL, 0ULL, 0LL, 1LL, 0ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 4ULL, 0LL, 1LL, 0ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 1ULL, 0LL, 0LL, 0ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 1ULL, 0LL, 16385LL, 0ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 1ULL, 5LL, 5LL, 0ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 0ULL, 0LL, 1LL, 0ULL, 0ULL, 0ULL, 0ULL }
    };
    for (int i = 0; i < 6; i++) {
        CHECK(leanqbe_brep_prof_check_revolve_params(&bad_revs[i]) == BREP_ERR_CERT_FAIL,
              "invalid revolve params rejected");
    }
}

static void test_extrude_single_and_multiloop(BrepCtx *ctx) {
    /* 1. Single-loop 10x10x5 box + cap-1 across ALL 4 output buffers */
    BrepProfSeg sq[4] = {
        mk_line(0, 0, 10, 0, 101), mk_line(10, 0, 10, 10, 102),
        mk_line(10, 10, 0, 10, 103), mk_line(0, 10, 0, 0, 104)
    };
    BrepProfLoop lp0 = { 0ULL, 4ULL, 0ULL, 0ULL };
    BrepProfInput inp0 = { &lp0, 1ULL, sq, 4ULL };
    BrepProfExtrudeParams ext = { 0LL, 5LL, 900ULL, 901ULL };

    BrepProfVert3 vs[8];
    BrepProfSurf  sf[6];
    BrepProfFace  fa[6];
    BrepProfHe    he[24];
    BrepProfOutBufs bufs = { vs, 8ULL, sf, 6ULL, fa, 6ULL, he, 24ULL };
    BrepProfCounts cnt;
    memset(&cnt, 0, sizeof(cnt));

    for (int b = 0; b < 4; b++) {
        BrepProfOutBufs tiny = bufs;
        if (b == 0) tiny.verts_cap--;
        else if (b == 1) tiny.surfs_cap--;
        else if (b == 2) tiny.faces_cap--;
        else tiny.hes_cap--;
        CHECK(brep_profile_prod_extrude_x64(ctx, &inp0, &ext, &tiny, &cnt) == BREP_ERR_CAPACITY,
              "extrude fail-closed on cap-1 across all 4 buffers");
    }

    CHECK(brep_profile_prod_extrude_x64(ctx, &inp0, &ext, &bufs, &cnt) == BREP_OK,
          "extrude single square");
    CHECK(cnt.n_verts == 8ULL && cnt.n_surfs == 6ULL && cnt.n_faces == 6ULL &&
          cnt.n_hes == 24ULL && cnt.n_rings == 0ULL && cnt.euler == 2LL,
          "single square exact counts & Euler=2");
    CHECK(sf[0].kind == BREP_PPROD_SURF_PLANE && sf[0].p2 == -1LL && sf[0].tag1 == 900ULL,
          "bottom cap normal -Z");
    CHECK(sf[1].kind == BREP_PPROD_SURF_PLANE && sf[1].p2 == 1LL && sf[1].tag1 == 901ULL,
          "top cap normal +Z");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "single square watertight");

    /* Tamper test: corrupt one twin and verify fail-closed */
    u64 saved_twin = he[0].twin;
    he[0].twin = (saved_twin + 1ULL) % cnt.n_hes;
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_ERR_CERT_FAIL, "tampered twin rejected");
    he[0].twin = saved_twin;

    /* 2. Multi-loop genus-2 extrude (1 outer + 2 CW holes = 12 segs) */
    BrepProfSeg mseg[12] = {
        mk_line(0, 0, 100, 0, 1), mk_line(100, 0, 100, 100, 2),
        mk_line(100, 100, 0, 100, 3), mk_line(0, 100, 0, 0, 4),
        mk_line(10, 10, 10, 30, 5), mk_line(10, 30, 30, 30, 6),
        mk_line(30, 30, 30, 10, 7), mk_line(30, 10, 10, 10, 8),
        mk_line(60, 60, 60, 80, 9), mk_line(60, 80, 80, 80, 10),
        mk_line(80, 80, 80, 60, 11), mk_line(80, 60, 60, 60, 12)
    };
    BrepProfLoop mlps[3] = {
        { 0ULL, 4ULL, 0ULL, 0ULL },
        { 4ULL, 4ULL, 1ULL, 1ULL },
        { 8ULL, 4ULL, 1ULL, 2ULL }
    };
    BrepProfInput minp = { mlps, 3ULL, mseg, 12ULL };
    BrepProfVert3 mvs[24];
    BrepProfSurf  msf[14];
    BrepProfFace  mfa[14];
    BrepProfHe    mhe[72];
    BrepProfOutBufs mbufs = { mvs, 24ULL, msf, 14ULL, mfa, 14ULL, mhe, 72ULL };
    CHECK(brep_profile_prod_extrude_x64(ctx, &minp, &ext, &mbufs, &cnt) == BREP_OK,
          "genus-2 multi-loop extrude");
    CHECK(cnt.n_verts == 24ULL && cnt.n_surfs == 14ULL && cnt.n_faces == 14ULL &&
          cnt.n_hes == 72ULL && cnt.n_rings == 4ULL && cnt.euler == -2LL,
          "genus-2 Euler-Poincare V-E+F-R = 2-2g = -2");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, mhe, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "genus-2 multi-loop watertight");

    /* 3. Mixed line + convex CCW arc + concave CW arc extrude */
    BrepProfSeg aseg[4] = {
        mk_line(0, 0, 20, 0, 201),
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 20, 0, 20, 20, 20, 10, 202),
        mk_line(20, 20, 0, 20, 203),
        mk_arc(BREP_PPROD_SEG_ARC_CW, 0, 20, 0, 0, 0, 10, 204)
    };
    BrepProfLoop alp = { 0ULL, 4ULL, 0ULL, 0ULL };
    BrepProfInput ainp = { &alp, 1ULL, aseg, 4ULL };
    CHECK(brep_profile_prod_extrude_x64(ctx, &ainp, &ext, &bufs, &cnt) == BREP_OK,
          "mixed line+arc extrude");
    CHECK(sf[2].kind == BREP_PPROD_SURF_PLANE &&
          sf[3].kind == BREP_PPROD_SURF_CYLINDER && sf[3].orient == 1LL && sf[3].p3 == 100LL &&
          sf[4].kind == BREP_PPROD_SURF_PLANE &&
          sf[5].kind == BREP_PPROD_SURF_CYLINDER && sf[5].orient == -1LL && sf[5].p3 == 100LL,
          "exact PLANE + convex/concave CYLINDER surfaces with R^2=100");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "mixed line+arc extrude watertight");
}

static void test_revolve_360_and_partial(BrepCtx *ctx) {
    /* 1. 360-deg off-axis rectangular washer (torus topology, Euler=0) + cap-1 across 4 bufs */
    BrepProfSeg wash[4] = {
        mk_line(10, 0, 20, 0, 1), mk_line(20, 0, 20, 5, 2),
        mk_line(20, 5, 10, 5, 3), mk_line(10, 5, 10, 0, 4)
    };
    BrepProfLoop lp4 = { 0ULL, 4ULL, 0ULL, 0ULL };
    BrepProfInput inp_w = { &lp4, 1ULL, wash, 4ULL };
    BrepProfRevolveParams r360 = { 1ULL, 0ULL, 0LL, 1LL, 500ULL, 501ULL, 0ULL, 0ULL };
    CHECK(leanqbe_brep_prof_check_revolve_params(&r360) == BREP_OK, "valid full360 params");

    BrepProfCounts meas, cnt;
    memset(&meas, 0, sizeof(meas));
    CHECK(leanqbe_brep_prof_revolve_measure(&inp_w, &r360, &meas) == BREP_OK, "measure washer");
    CHECK(meas.n_verts == 16ULL && meas.n_surfs == 4ULL && meas.n_faces == 16ULL &&
          meas.n_hes == 64ULL && meas.euler == 0LL, "washer exact torus counts & Euler=0");

    BrepProfVert3 vs[128];
    BrepProfSurf  sf[32];
    BrepProfFace  fa[128];
    BrepProfHe    he[512];
    BrepProfOutBufs bufs = { vs, 128ULL, sf, 32ULL, fa, 128ULL, he, 512ULL };

    for (int b = 0; b < 4; b++) {
        BrepProfOutBufs tiny = { vs, meas.n_verts, sf, meas.n_surfs,
                                 fa, meas.n_faces, he, meas.n_hes };
        if (b == 0) tiny.verts_cap--;
        else if (b == 1) tiny.surfs_cap--;
        else if (b == 2) tiny.faces_cap--;
        else tiny.hes_cap--;
        CHECK(brep_profile_prod_revolve_x64(ctx, &inp_w, &r360, &tiny, &cnt) == BREP_ERR_CAPACITY,
              "revolve fail-closed on cap-1 across all 4 buffers");
    }

    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_w, &r360, &bufs, &cnt) == BREP_OK,
          "revolve 360 washer");
    CHECK(cnt.n_hes == meas.n_hes &&
          sf[0].kind == BREP_PPROD_SURF_PLANE &&
          sf[1].kind == BREP_PPROD_SURF_CYLINDER && sf[1].orient == 1LL &&
          sf[2].kind == BREP_PPROD_SURF_PLANE &&
          sf[3].kind == BREP_PPROD_SURF_CYLINDER && sf[3].orient == -1LL,
          "washer surfaces exact");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "360 washer watertight");

    /* 2. 360-deg & partial Cayley pole-collapsed cone */
    BrepProfSeg cone[3] = {
        mk_line(0, 0, 10, 0, 11),
        mk_line(10, 0, 0, 15, 12),
        mk_line(0, 15, 0, 0, 13)
    };
    BrepProfLoop lp3 = { 0ULL, 3ULL, 0ULL, 0ULL };
    BrepProfInput inp_c = { &lp3, 1ULL, cone, 3ULL };
    CHECK(leanqbe_brep_prof_revolve_measure(&inp_c, &r360, &meas) == BREP_OK, "measure cone");
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_c, &r360, &bufs, &cnt) == BREP_OK,
          "revolve 360 cone");
    CHECK(sf[0].kind == BREP_PPROD_SURF_PLANE && sf[1].kind == BREP_PPROD_SURF_CONE,
          "cone surfaces PLANE + CONE");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "360 pole-collapsed cone watertight");

    BrepProfRevolveParams rpart = { 0ULL, 1ULL, 1LL, 3LL, 600ULL, 601ULL, 0ULL, 0ULL };
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_c, &rpart, &bufs, &cnt) == BREP_OK,
          "revolve partial Cayley pole-cone");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "partial Cayley pole-cone watertight");

    /* 3. 360-deg sphere via 2 quarter-arcs + on-axis spine */
    BrepProfSeg sph[3] = {
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 0, -10, 10, 0, 0, 0, 21),
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 10, 0, 0, 10, 0, 0, 22),
        mk_line(0, 10, 0, -10, 23)
    };
    BrepProfInput inp_s = { &lp3, 1ULL, sph, 3ULL };
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_s, &r360, &bufs, &cnt) == BREP_OK,
          "revolve 360 sphere");
    CHECK(sf[0].kind == BREP_PPROD_SURF_SPHERE && sf[1].kind == BREP_PPROD_SURF_SPHERE,
          "sphere surfaces SPHERE");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "360 sphere watertight");

    /* 4. 360-deg ring torus + horn torus (pinch pole at r=0) */
    BrepProfSeg tor[2] = {
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 25, 0, 15, 0, 20, 0, 31),
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 15, 0, 25, 0, 20, 0, 32)
    };
    BrepProfLoop lp2 = { 0ULL, 2ULL, 0ULL, 0ULL };
    BrepProfInput inp_t = { &lp2, 1ULL, tor, 2ULL };
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_t, &r360, &bufs, &cnt) == BREP_OK,
          "revolve 360 torus");
    CHECK(sf[0].kind == BREP_PPROD_SURF_TORUS && sf[1].kind == BREP_PPROD_SURF_TORUS,
          "torus surfaces TORUS");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "360 torus watertight");

    BrepProfSeg horn[2] = {
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 20, 0, 0, 0, 10, 0, 33),
        mk_arc(BREP_PPROD_SEG_ARC_CCW, 0, 0, 20, 0, 10, 0, 34)
    };
    BrepProfInput inp_h = { &lp2, 1ULL, horn, 2ULL };
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_h, &r360, &bufs, &cnt) == BREP_OK,
          "revolve 360 horn torus");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "360 horn torus watertight");

    /* 5. Partial Cayley-angle revolve: washer + holed genus-1 tube */
    CHECK(leanqbe_brep_prof_check_revolve_params(&rpart) == BREP_OK, "valid Cayley partial params");
    BrepProfVert3 st_v;
    CHECK(leanqbe_brep_prof_revolve_station_xy(&rpart, 2ULL, 10LL, 7LL, &st_v) == BREP_OK,
          "Cayley station 2 eval");
    CHECK(st_v.x * st_v.x + st_v.y * st_v.y == 10LL * 10LL * st_v.w * st_v.w &&
          st_v.z == 7LL * st_v.w && st_v.w > 0LL,
          "Cayley station exact circle identity x^2+y^2 == (r*w)^2");

    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_w, &rpart, &bufs, &cnt) == BREP_OK,
          "revolve partial Cayley washer");
    CHECK(cnt.n_verts == 12ULL && cnt.n_surfs == 6ULL && cnt.n_faces == 10ULL &&
          cnt.n_hes == 40ULL && cnt.euler == 2LL,
          "partial Cayley washer exact counts & Euler=2");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "partial Cayley washer watertight");

    /* Partial holed genus-1 curved tube (outer CCW [10,30]x[0,20] + inner CW [15,25]x[5,15]) */
    BrepProfSeg tube[8] = {
        mk_line(10, 0, 30, 0, 41), mk_line(30, 0, 30, 20, 42),
        mk_line(30, 20, 10, 20, 43), mk_line(10, 20, 10, 0, 44),
        mk_line(15, 5, 15, 15, 45), mk_line(15, 15, 25, 15, 46),
        mk_line(25, 15, 25, 5, 47), mk_line(25, 5, 15, 5, 48)
    };
    BrepProfLoop tlps[2] = { { 0ULL, 4ULL, 0ULL, 0ULL }, { 4ULL, 4ULL, 1ULL, 1ULL } };
    BrepProfInput inp_tube = { tlps, 2ULL, tube, 8ULL };
    CHECK(brep_profile_prod_revolve_x64(ctx, &inp_tube, &rpart, &bufs, &cnt) == BREP_OK,
          "revolve partial holed genus-1 tube");
    CHECK(cnt.n_rings == 2ULL && cnt.euler == 0LL, "partial holed tube exact genus-1 Euler=0");
    CHECK(brep_profile_prod_check_watertight_x64(ctx, he, cnt.n_hes, cnt.n_verts, cnt.n_faces)
          == BREP_OK, "partial holed genus-1 tube watertight");
}

static void record_step_case(FILE *mf, int *mf_cnt, const char *step_dir,
                             const BrepShell *sh, const char *name,
                             const char *prod, double expected_vol) {
    if (!step_dir || !mf) return;
    char sp[512];
    snprintf(sp, sizeof(sp), "%s/%s.step", step_dir, name);
    CHECK(brep_export_step_ap214(sh, sp, prod) == BREP_OK, "AP214 STEP export");
    fprintf(mf,
            "%s  {\"name\":\"%s\",\"path\":\"%s\",\"expected_volume\":%.12f,"
            "\"rel_tol\":1e-6,\"expected_solids\":1,\"max_tol\":1e-7}\n",
            (*mf_cnt)++ ? ",\n" : "", name, sp, expected_vol);
}

static void test_live_runtime_extrude_and_revolve(const char *step_dir) {
    const double pi = 3.14159265358979323846;
    brep_profile_prod_reset_x64_stats();

    FILE *mf = NULL;
    int mf_cnt = 0;
    if (step_dir) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        mf = fopen(mpath, "w");
        CHECK(mf != NULL, "open manifest.json");
        fprintf(mf, "[\n");
    }

    BrepBigRat orig[3], u_vec[3], v_vec[3], norm[3], tbot[3], ttop[3];
    for (int i = 0; i < 3; i++) {
        br_init(&orig[i]); br_init(&u_vec[i]); br_init(&v_vec[i]);
        br_init(&norm[i]); br_init(&tbot[i]); br_init(&ttop[i]);
        br_set_i64(&orig[i], 0, 1); br_set_i64(&u_vec[i], i == 0 ? 1 : 0, 1);
        br_set_i64(&v_vec[i], i == 1 ? 1 : 0, 1); br_set_i64(&norm[i], i == 2 ? 1 : 0, 1);
        br_set_i64(&tbot[i], 0, 1); br_set_i64(&ttop[i], i == 2 ? 8 : 0, 1);
    }

    BrepShell sh;
    u64 rc;

    /* 1. Multi-loop stadium + circular hole extrude (height=8) */
    {
        BrepProfSeg2D st_segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&st_segs[i]);
        brep_prof_seg_set_line_i64(&st_segs[0], 0, 0, 20, 0, 1);
        brep_prof_seg_set_arc_i64(&st_segs[1], 20, 0, 20, 10, 20, 5, true, 2);
        brep_prof_seg_set_line_i64(&st_segs[2], 20, 10, 0, 10, 3);
        brep_prof_seg_set_arc_i64(&st_segs[3], 0, 10, 0, 0, 0, 5, true, 4);

        BrepProfLoop2D loops[2];
        brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
        loops[0].n_segs = 4u; loops[0].segs = st_segs;
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, true);
        br_set_i64(&loops[1].cu, 10, 1);
        br_set_i64(&loops[1].cv, 5, 1);
        br_set_i64(&loops[1].radius, 3, 1);
        loops[1].circle_face_entity = 5ULL;

        rc = brep_make_extrude_profile_rat(&sh, orig, u_vec, v_vec, norm, tbot, ttop,
                                           loops, 2u, 10ULL, 11ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime extrude stadium+hole");
        double exp_v = (200.0 + pi * 25.0 - pi * 9.0) * 8.0;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_v) < 1e-4, "stadium+hole exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_stadium_hole_extrude",
                         "P6_2_StadiumHoleExtrude", exp_v);
        brep_shell_free(&sh);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&st_segs[i]);
        brep_prof_loop_clear(&loops[0]); brep_prof_loop_clear(&loops[1]);
    }

    BrepRevolveAngle ang360, ang_cayley;
    brep_revolve_angle_init(&ang360);
    brep_revolve_angle_init(&ang_cayley);
    ang_cayley.kind = BREP_REVOLVE_CAYLEY_Q;
    ang_cayley.q_quads = 1u;
    br_set_i64(&ang_cayley.t_rem, 1, 3);
    const double phi = 0.5 * pi + 2.0 * atan(1.0 / 3.0);

    /* 2. 360-deg grooved pulley (concave CW semicircular toroidal groove R=3 at (14,5)) */
    {
        BrepProfSeg2D p_segs[6];
        for (int i = 0; i < 6; i++) brep_prof_seg_init(&p_segs[i]);
        brep_prof_seg_set_line_i64(&p_segs[0], 4, 0, 14, 0, 21);
        brep_prof_seg_set_line_i64(&p_segs[1], 14, 0, 14, 2, 22);
        brep_prof_seg_set_arc_i64(&p_segs[2], 14, 2, 14, 8, 14, 5, false, 23);
        brep_prof_seg_set_line_i64(&p_segs[3], 14, 8, 14, 10, 24);
        brep_prof_seg_set_line_i64(&p_segs[4], 14, 10, 4, 10, 25);
        brep_prof_seg_set_line_i64(&p_segs[5], 4, 10, 4, 0, 26);
        BrepProfLoop2D plp;
        brep_prof_loop_init(&plp, BREP_PROF_LOOP_SEGMENTS, false);
        plp.n_segs = 6u; plp.segs = p_segs;

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &plp, 1u, &ang360,
                                           30ULL, 31ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime 360 grooved pulley");
        double exp_v = 1836.0 * pi - 126.0 * pi * pi;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_v) < 1e-3, "grooved pulley exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_grooved_pulley_360",
                         "P6_2_GroovedPulley360", exp_v);
        brep_shell_free(&sh);
        for (int i = 0; i < 6; i++) brep_prof_seg_clear(&p_segs[i]);
        brep_prof_loop_clear(&plp);
    }

    /* 3 & 8. 360-deg washer + partial Cayley washer */
    {
        BrepProfSeg2D rsegs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&rsegs[i]);
        brep_prof_seg_set_line_i64(&rsegs[0], 10, 0, 20, 0, 31);
        brep_prof_seg_set_line_i64(&rsegs[1], 20, 0, 20, 5, 32);
        brep_prof_seg_set_line_i64(&rsegs[2], 20, 5, 10, 5, 33);
        brep_prof_seg_set_line_i64(&rsegs[3], 10, 5, 10, 0, 34);
        BrepProfLoop2D rlp;
        brep_prof_loop_init(&rlp, BREP_PROF_LOOP_SEGMENTS, false);
        rlp.n_segs = 4u; rlp.segs = rsegs;

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &rlp, 1u, &ang360,
                                           40ULL, 41ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime 360 washer");
        double exp_w = pi * (400.0 - 100.0) * 5.0;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_w) < 1e-3, "360 washer exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_washer_360",
                         "P6_2_Washer360", exp_w);
        brep_shell_free(&sh);

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &rlp, 1u, &ang_cayley,
                                           42ULL, 43ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime partial Cayley washer");
        double exp_p = 0.5 * phi * (400.0 - 100.0) * 5.0;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_p) < 1e-3, "partial washer exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_washer_partial_cayley",
                         "P6_2_WasherPartialCayley", exp_p);
        brep_shell_free(&sh);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&rsegs[i]);
        brep_prof_loop_clear(&rlp);
    }

    /* 4 & 5. 360-deg cone + partial Cayley cone */
    {
        BrepProfSeg2D csegs[3];
        for (int i = 0; i < 3; i++) brep_prof_seg_init(&csegs[i]);
        brep_prof_seg_set_line_i64(&csegs[0], 0, 0, 10, 0, 51);
        brep_prof_seg_set_line_i64(&csegs[1], 10, 0, 0, 15, 52);
        brep_prof_seg_set_line_i64(&csegs[2], 0, 15, 0, 0, 53);
        BrepProfLoop2D clp;
        brep_prof_loop_init(&clp, BREP_PROF_LOOP_SEGMENTS, false);
        clp.n_segs = 3u; clp.segs = csegs;

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &clp, 1u, &ang360,
                                           54ULL, 55ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime 360 cone");
        double exp_c = (500.0) * pi;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_c) < 1e-3, "360 cone exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_cone_360", "P6_2_Cone360", exp_c);
        brep_shell_free(&sh);

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &clp, 1u, &ang_cayley,
                                           56ULL, 57ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime partial Cayley cone");
        double exp_cp = 250.0 * phi;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_cp) < 1e-3, "partial cone exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_cone_partial_cayley",
                         "P6_2_ConePartialCayley", exp_cp);
        brep_shell_free(&sh);
        for (int i = 0; i < 3; i++) brep_prof_seg_clear(&csegs[i]);
        brep_prof_loop_clear(&clp);
    }

    /* 6. 360-deg sphere via 2 quarter-arcs + on-axis spine */
    {
        BrepProfSeg2D ssegs[3];
        for (int i = 0; i < 3; i++) brep_prof_seg_init(&ssegs[i]);
        brep_prof_seg_set_arc_i64(&ssegs[0], 0, -10, 10, 0, 0, 0, true, 61);
        brep_prof_seg_set_arc_i64(&ssegs[1], 10, 0, 0, 10, 0, 0, true, 62);
        brep_prof_seg_set_line_i64(&ssegs[2], 0, 10, 0, -10, 63);
        BrepProfLoop2D slp;
        brep_prof_loop_init(&slp, BREP_PROF_LOOP_SEGMENTS, false);
        slp.n_segs = 3u; slp.segs = ssegs;

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &slp, 1u, &ang360,
                                           64ULL, 65ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime 360 sphere");
        double exp_s = (4.0 / 3.0) * pi * 1000.0;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_s) < 1e-3, "360 sphere exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_sphere_360", "P6_2_Sphere360", exp_s);
        brep_shell_free(&sh);
        for (int i = 0; i < 3; i++) brep_prof_seg_clear(&ssegs[i]);
        brep_prof_loop_clear(&slp);
    }

    /* 7. 360-deg torus via BREP_PROF_LOOP_CIRCLE at (20, 0), R=5 */
    {
        BrepProfLoop2D tlp;
        brep_prof_loop_init(&tlp, BREP_PROF_LOOP_CIRCLE, false);
        br_set_i64(&tlp.cu, 20, 1);
        br_set_i64(&tlp.cv, 0, 1);
        br_set_i64(&tlp.radius, 5, 1);
        tlp.circle_face_entity = 71ULL;

        rc = brep_make_revolve_profile_rat(&sh, orig, u_vec, v_vec, norm, &tlp, 1u, &ang360,
                                           72ULL, 73ULL, 0u, 0u);
        CHECK(rc == BREP_OK, "live runtime 360 torus");
        double exp_t = 2.0 * pi * pi * 20.0 * 25.0;
        CHECK(fabs(brep_shell_exact_volume(&sh) - exp_t) < 1e-2, "360 torus exact volume");
        record_step_case(mf, &mf_cnt, step_dir, &sh, "p6_2_torus_360", "P6_2_Torus360", exp_t);
        brep_shell_free(&sh);
        brep_prof_loop_clear(&tlp);
    }

    if (mf) {
        fprintf(mf, "]\n");
        fclose(mf);
        CHECK(mf_cnt == 8, "exported all 8 AP214 STEP solids to manifest.json");
    }

    u64 ext_c = 0, rev_c = 0, wt_c = 0;
    brep_profile_prod_get_x64_stats(&ext_c, &rev_c, &wt_c);
    CHECK(ext_c == 1ULL && rev_c == 7ULL && wt_c == 8ULL,
          "live runtime invoked NativeBRepProfileProd x64 on all 8 solids");

    brep_revolve_angle_clear(&ang360);
    brep_revolve_angle_clear(&ang_cayley);
    for (int i = 0; i < 3; i++) {
        br_clear(&orig[i]); br_clear(&u_vec[i]); br_clear(&v_vec[i]);
        br_clear(&norm[i]); br_clear(&tbot[i]); br_clear(&ttop[i]);
    }
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) step_dir = argv[i + 1];
    }

    BrepCtx ctx;
    CHECK(brep_ctx_init(&ctx, 0ULL) == BREP_OK, "brep_ctx_init");

    test_validators_and_adversarial_boundaries(&ctx);
    test_extrude_single_and_multiloop(&ctx);
    test_revolve_360_and_partial(&ctx);
    CHECK(ctx.x64_stats.profile_prod_calls >= 24ULL,
          "BrepCtx tracked profile_prod_calls");

    test_live_runtime_extrude_and_revolve(step_dir);

    char sbuf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
    printf("PASS: verified_profile_prod_e2e_test (%d checks, stats: %s)\n", g_pass, sbuf);
    return 0;
}
