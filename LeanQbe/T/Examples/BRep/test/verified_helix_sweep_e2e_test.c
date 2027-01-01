/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon E2E & Guard-Page Verification Suite for `NativeBRepHelixSweep`
 * (5 exported pure-GPR dual-arch symbols, <= std3, 0 sorry, 0 externs, 0 floats,
 *  0 relocations):
 *   1. `brep_hxs_check_helix_params`: ISO M8 right-hand, rotated 3-4-5 left-hand,
 *      and fail-closed rejections (self-intersecting pitch zh >= P, radial
 *      collapse, reflected/non-ortho frames, out-of-range params, NULLs)
 *   2. `brep_hxs_gen_helix_quarter_arc`: 8-quarter (2-turn) exact rational cubic
 *      helical rail evaluated at 25 sample points/quarter (exact cylinder
 *      membership, strict axial monotonicity, C0 & C1 continuity, AABB enclosure)
 *   3. `brep_hxs_sweep_thread_patch`: 2-turn ISO M8 V-thread (RH & LH) + 2-turn
 *      circular coil spring (rational quadratic arc profile) with 25-point
 *      surface evaluation, strict turn-to-turn separation, C0 seams, & AABB
 *   4. `brep_hxs_twist_extrude_patch`: helical gear tooth flank twist extrusion
 *      (RH +1/4 & LH -1/3, rotated 3-4-5 frame, adjacent tooth-flank segments)
 *      verifying exact radial preservation, exact bottom/top caps, watertight
 *      adjacent-segment seams, & AABB
 *   5. `brep_hxs_eval_helix_aabb_and_seams`: 8-quarter multi-turn ISO M8 & coil
 *      spring assembly certifier + adversarial fail-closed tampering tests
 *   6. Live `mprotect(..., PROT_NONE)` Guard-Page OOB Probes on all 5 exports.
 */

#define _GNU_SOURCE
#include "brep_helix_sweep_proto.h"

#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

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

static BrepHxsFrame make_unit_frame(i64 ox, i64 oy, i64 oz) {
    BrepHxsFrame f;
    f.ox = ox; f.oy = oy; f.oz = oz;
    f.ux = 1;  f.uy = 0;  f.uz = 0;
    f.vx = 0;  f.vy = 1;  f.vz = 0;
    f.wx = 0;  f.wy = 0;  f.wz = 1;
    f.frame_scale = 1;
    return f;
}

static BrepHxsFrame make_rot345_frame(i64 ox, i64 oy, i64 oz) {
    BrepHxsFrame f;
    f.ox = ox;  f.oy = oy; f.oz = oz;
    f.ux = 3;   f.uy = 4;  f.uz = 0;
    f.vx = -4;  f.vy = 3;  f.vz = 0;
    f.wx = 0;   f.wy = 0;  f.wz = 5;
    f.frame_scale = 5;
    return f;
}

typedef struct {
    double x;
    double y;
    double z;
} Vec3d;

static Vec3d eval_cubic_rational(const BrepHxsCtrlPt pts[4], double t) {
    double u = 1.0 - t;
    double b[4] = {
        u * u * u,
        3.0 * u * u * t,
        3.0 * u * t * t,
        t * t * t
    };
    double wx = 0.0, wy = 0.0, wz = 0.0, w = 0.0;
    for (int i = 0; i < 4; i++) {
        wx += b[i] * (double)pts[i].wx;
        wy += b[i] * (double)pts[i].wy;
        wz += b[i] * (double)pts[i].wz;
        w  += b[i] * (double)pts[i].w;
    }
    Vec3d r = { wx / w, wy / w, wz / w };
    return r;
}

static Vec3d eval_cubic_deriv0(const BrepHxsCtrlPt pts[4]) {
    /* C'(0) = 3 * (w1/w0) * (P1 - P0) */
    double w0 = (double)pts[0].w;
    double w1 = (double)pts[1].w;
    double p0x = (double)pts[0].wx / w0, p0y = (double)pts[0].wy / w0, p0z = (double)pts[0].wz / w0;
    double p1x = (double)pts[1].wx / w1, p1y = (double)pts[1].wy / w1, p1z = (double)pts[1].wz / w1;
    double c = 3.0 * (w1 / w0);
    Vec3d d = { c * (p1x - p0x), c * (p1y - p0y), c * (p1z - p0z) };
    return d;
}

static Vec3d eval_cubic_deriv1(const BrepHxsCtrlPt pts[4]) {
    /* C'(1) = 3 * (w2/w3) * (P3 - P2) */
    double w2 = (double)pts[2].w;
    double w3 = (double)pts[3].w;
    double p2x = (double)pts[2].wx / w2, p2y = (double)pts[2].wy / w2, p2z = (double)pts[2].wz / w2;
    double p3x = (double)pts[3].wx / w3, p3y = (double)pts[3].wy / w3, p3z = (double)pts[3].wz / w3;
    double c = 3.0 * (w2 / w3);
    Vec3d d = { c * (p3x - p2x), c * (p3y - p2y), c * (p3z - p2z) };
    return d;
}

static Vec3d eval_thread_patch(const BrepHxsCtrlPt pts[12], double u, double v) {
    double uu = 1.0 - u, vv = 1.0 - v;
    double bu[4] = { uu * uu * uu, 3.0 * uu * uu * u, 3.0 * uu * u * u, u * u * u };
    double bv[3] = { vv * vv, 2.0 * vv * v, v * v };
    double wx = 0.0, wy = 0.0, wz = 0.0, w = 0.0;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 3; j++) {
            double c = bu[i] * bv[j];
            const BrepHxsCtrlPt *p = &pts[i * 3 + j];
            wx += c * (double)p->wx;
            wy += c * (double)p->wy;
            wz += c * (double)p->wz;
            w  += c * (double)p->w;
        }
    }
    Vec3d r = { wx / w, wy / w, wz / w };
    return r;
}

static Vec3d eval_twist_patch(const BrepHxsCtrlPt pts[6], double u, double v) {
    double uu = 1.0 - u;
    double bu[3] = { uu * uu, 2.0 * uu * u, u * u };
    double bv[2] = { 1.0 - v, v };
    double wx = 0.0, wy = 0.0, wz = 0.0, w = 0.0;
    for (int k = 0; k < 3; k++) {
        for (int j = 0; j < 2; j++) {
            double c = bu[k] * bv[j];
            const BrepHxsCtrlPt *p = &pts[k * 2 + j];
            wx += c * (double)p->wx;
            wy += c * (double)p->wy;
            wz += c * (double)p->wz;
            w  += c * (double)p->w;
        }
    }
    Vec3d r = { wx / w, wy / w, wz / w };
    return r;
}

static void frame_local_coords(const BrepHxsFrame *f, Vec3d p,
                               double *lu, double *lv, double *lw) {
    double dx = p.x - (double)f->ox;
    double dy = p.y - (double)f->oy;
    double dz = p.z - (double)f->oz;
    double s = (double)f->frame_scale;
    *lu = (dx * (double)f->ux + dy * (double)f->uy + dz * (double)f->uz) / s;
    *lv = (dx * (double)f->vx + dy * (double)f->vy + dz * (double)f->vz) / s;
    *lw = (dx * (double)f->wx + dy * (double)f->wy + dz * (double)f->wz) / s;
}

static bool point_in_box(Vec3d p, const BrepHxsBox3 *b) {
    double d = (double)b->scale_den;
    double eps = 1e-6;
    return p.x >= (double)b->xmin / d - eps && p.x <= (double)b->xmax / d + eps &&
           p.y >= (double)b->ymin / d - eps && p.y <= (double)b->ymax / d + eps &&
           p.z >= (double)b->zmin / d - eps && p.z <= (double)b->zmax / d + eps;
}

static double vec3_dist(Vec3d a, Vec3d b) {
    double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
    return sqrt(dx * dx + dy * dy + dz * dz);
}

static void eval_profile_rz(const BrepHxsProfile *prof, double v, double *r_out, double *z_out) {
    if (prof->profile_kind == BREP_HXS_PROF_LINEAR) {
        *r_out = (1.0 - v) * (double)prof->wr0 + v * (double)prof->wr2;
        *z_out = (1.0 - v) * (double)prof->wz0 + v * (double)prof->wz2;
    } else {
        double vv = 1.0 - v;
        double b0 = vv * vv, b1 = 2.0 * vv * v, b2 = v * v;
        double w = b0 * (double)prof->wp0 + b1 * (double)prof->wp1 + b2 * (double)prof->wp2;
        *r_out = (b0 * (double)prof->wr0 + b1 * (double)prof->wr1 + b2 * (double)prof->wr2) / w;
        *z_out = (b0 * (double)prof->wz0 + b1 * (double)prof->wz1 + b2 * (double)prof->wz2) / w;
    }
}

/* ============================================================================
 * 1. brep_hxs_check_helix_params
 * ============================================================================ */
static void test_check_helix_params(void) {
    printf("[1] brep_hxs_check_helix_params (ISO M8, LH 3-4-5, fail-closed)...\n");

    BrepHxsSpec m8;
    memset(&m8, 0, sizeof(m8));
    m8.frame = make_unit_frame(0, 0, 0);
    m8.radius = 4000;
    m8.pitch = 1250;
    m8.n_quarters = 8;
    m8.handedness = 1;
    m8.profile_r_min = 680;
    m8.profile_r_max = 0;
    m8.profile_z_height = 1080;

    BrepHxsCert cert;
    memset(&cert, 0x5A, sizeof(cert));
    u64 rc = leanqbe_brep_hxs_check_helix_params(&m8, &cert);
    check(rc == BREP_HXS_OK, "ISO M8 valid spec returns BREP_HXS_OK");
    check(cert.r_inner == 3320 && cert.r_outer == 4000 &&
          cert.pitch_clearance == 170 && cert.total_axial_4 == 10000,
          "ISO M8 cert values exact (r_inner=3320, r_outer=4000, pc=170, tot4=10000)");

    BrepHxsSpec lh = m8;
    lh.frame = make_rot345_frame(120, -340, 560);
    lh.handedness = -1;
    rc = leanqbe_brep_hxs_check_helix_params(&lh, &cert);
    check(rc == BREP_HXS_OK, "Left-handed 3-4-5 rotated frame returns BREP_HXS_OK");

    /* Fail-closed: self-intersecting pitch (profile_z_height == pitch and > pitch). */
    BrepHxsSpec bad = m8;
    bad.profile_z_height = bad.pitch;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject self-intersecting pitch (profile_z_height == pitch)");
    bad.profile_z_height = bad.pitch + 100;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject overlapping pitch (profile_z_height > pitch)");

    /* Fail-closed: radial collapse (profile_r_min >= radius). */
    bad = m8;
    bad.profile_r_min = bad.radius;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject radial collapse (profile_r_min == radius)");

    /* Fail-closed: left-handed (reflected) frame det = -s^3. */
    bad = m8;
    bad.frame.wz = -1;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject reflected frame (det = -s^3)");

    /* Fail-closed: non-orthogonal frame, bad handedness, NULLs. */
    bad = m8;
    bad.frame.vx = 1;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject non-orthogonal frame");
    bad = m8;
    bad.handedness = 0;
    check(leanqbe_brep_hxs_check_helix_params(&bad, &cert) == BREP_HXS_ERR_DEGENERATE,
          "Reject invalid handedness = 0");
    check(leanqbe_brep_hxs_check_helix_params(NULL, &cert) == BREP_HXS_ERR_DEGENERATE &&
          leanqbe_brep_hxs_check_helix_params(&m8, NULL) == BREP_HXS_ERR_DEGENERATE,
          "Reject NULL spec or out_cert");
}

/* ============================================================================
 * 2. brep_hxs_gen_helix_quarter_arc (25 sample points/quarter, RH & LH)
 * ============================================================================ */
static void test_quarter_arc_suite(const BrepHxsSpec *spec, const char *label) {
    BrepHxsQuarterArc arcs[8];
    bool all_ok = true;
    bool all_cyl = true;
    bool all_mono = true;
    bool all_aabb = true;
    bool all_c0 = true;
    bool all_c1 = true;

    for (u64 q = 0; q < 8; q++) {
        u64 rc = leanqbe_brep_hxs_gen_helix_quarter_arc(spec, q, &arcs[q]);
        if (rc != BREP_HXS_OK) all_ok = false;
        if (arcs[q].quarter_idx != (i64)q ||
            arcs[q].z_start_4 != (i64)q * spec->pitch ||
            arcs[q].z_end_4 != ((i64)q + 1) * spec->pitch) {
            all_ok = false;
        }
        double prev_z = -1e30;
        for (int k = 0; k <= 24; k++) {
            double t = (double)k / 24.0;
            Vec3d p = eval_cubic_rational(arcs[q].pts, t);
            double lu, lv, lw;
            frame_local_coords(&spec->frame, p, &lu, &lv, &lw);
            double r_err = fabs(lu * lu + lv * lv - (double)spec->radius * (double)spec->radius);
            if (r_err > 1e-6 * (double)spec->radius * (double)spec->radius) all_cyl = false;
            double z_exp = ((double)q + t) * (double)spec->pitch / 4.0;
            if (fabs(lw - z_exp) > 1e-9 || (k > 0 && !(lw > prev_z))) all_mono = false;
            prev_z = lw;
            if (!point_in_box(p, &arcs[q].aabb)) all_aabb = false;
        }
        if (q > 0) {
            Vec3d p_end = eval_cubic_rational(arcs[q - 1].pts, 1.0);
            Vec3d p_beg = eval_cubic_rational(arcs[q].pts, 0.0);
            if (vec3_dist(p_end, p_beg) > 1e-9) all_c0 = false;
            Vec3d d_end = eval_cubic_deriv1(arcs[q - 1].pts);
            Vec3d d_beg = eval_cubic_deriv0(arcs[q].pts);
            if (vec3_dist(d_end, d_beg) > 1e-7) all_c1 = false;
        }
    }

    char buf[160];
    snprintf(buf, sizeof(buf), "%s: 8 quarter arcs generated OK", label);
    check(all_ok, buf);
    snprintf(buf, sizeof(buf), "%s: exact cylinder radius at 8x25=200 sample points", label);
    check(all_cyl, buf);
    snprintf(buf, sizeof(buf), "%s: strictly monotonic axial advance z(t)=(q+t)*P/4", label);
    check(all_mono, buf);
    snprintf(buf, sizeof(buf), "%s: convex-hull AABB encloses all 200 sample points", label);
    check(all_aabb, buf);
    snprintf(buf, sizeof(buf), "%s: exact C0 & C1 continuity across all 7 quarter seams", label);
    check(all_c0 && all_c1, buf);

    /* Fail-closed q >= n_quarters. */
    BrepHxsQuarterArc bad_arc;
    check(leanqbe_brep_hxs_gen_helix_quarter_arc(spec, (u64)spec->n_quarters, &bad_arc) ==
              BREP_HXS_ERR_DEGENERATE,
          "Quarter arc rejects q >= n_quarters");
}

static void test_gen_quarter_arcs(void) {
    printf("[2] brep_hxs_gen_helix_quarter_arc (2-turn RH & LH 3-4-5)...\n");
    BrepHxsSpec rh;
    memset(&rh, 0, sizeof(rh));
    rh.frame = make_unit_frame(100, -200, 300);
    rh.radius = 4000; rh.pitch = 1250; rh.n_quarters = 8; rh.handedness = 1;
    rh.profile_r_min = 680; rh.profile_r_max = 0; rh.profile_z_height = 1080;
    test_quarter_arc_suite(&rh, "RH ISO M8");

    BrepHxsSpec lh = rh;
    lh.frame = make_rot345_frame(-50, 75, -100);
    lh.handedness = -1;
    test_quarter_arc_suite(&lh, "LH 3-4-5");
}

/* ============================================================================
 * 3 & 5. brep_hxs_sweep_thread_patch + brep_hxs_eval_helix_aabb_and_seams
 * ============================================================================ */
static void test_thread_and_spring_sweeps(void) {
    printf("[3] brep_hxs_sweep_thread_patch & brep_hxs_eval_helix_aabb_and_seams...\n");

    /* 3a. ISO M8 right-handed 2-turn linear V-thread flank */
    BrepHxsSpec m8;
    memset(&m8, 0, sizeof(m8));
    m8.frame = make_unit_frame(0, 0, 0);
    m8.radius = 4000; m8.pitch = 1250; m8.n_quarters = 8; m8.handedness = 1;
    m8.profile_r_min = 680; m8.profile_r_max = 0; m8.profile_z_height = 1080;

    BrepHxsProfile vflank;
    memset(&vflank, 0, sizeof(vflank));
    vflank.profile_kind = BREP_HXS_PROF_LINEAR;
    vflank.wr0 = 3320; vflank.wz0 = 0;   vflank.wp0 = 1;
    vflank.wr2 = 4000; vflank.wz2 = 540; vflank.wp2 = 1;

    BrepHxsThreadPatch patches[8];
    bool sw_ok = true, geom_ok = true, disjoint_ok = true, seam_ok = true;
    for (u64 q = 0; q < 8; q++) {
        if (leanqbe_brep_hxs_sweep_thread_patch(&m8, q, &vflank, &patches[q]) != BREP_HXS_OK) {
            sw_ok = false;
        }
        for (int iu = 0; iu <= 4; iu++) {
            double u = (double)iu / 4.0;
            for (int iv = 0; iv <= 4; iv++) {
                double v = (double)iv / 4.0;
                Vec3d p = eval_thread_patch(patches[q].pts, u, v);
                double lu, lv, lw, re, ze;
                frame_local_coords(&m8.frame, p, &lu, &lv, &lw);
                eval_profile_rz(&vflank, v, &re, &ze);
                double r_err = fabs(lu * lu + lv * lv - re * re);
                double z_exp = ze + ((double)q + u) * (double)m8.pitch / 4.0;
                if (r_err > 1e-5 * re * re || fabs(lw - z_exp) > 1e-7 ||
                    !point_in_box(p, &patches[q].aabb)) {
                    geom_ok = false;
                }
            }
        }
        if (q > 0) {
            for (int j = 0; j < 3; j++) {
                const BrepHxsCtrlPt *a = &patches[q - 1].pts[9 + j];
                const BrepHxsCtrlPt *b = &patches[q].pts[j];
                if (a->wx != b->wx || a->wy != b->wy || a->wz != b->wz || a->w != b->w) {
                    seam_ok = false;
                }
            }
        }
        if (q >= 4) {
            for (int iu = 0; iu <= 4; iu++) {
                double u = (double)iu / 4.0;
                Vec3d p_lo = eval_thread_patch(patches[q - 4].pts, u, 1.0);
                Vec3d p_hi = eval_thread_patch(patches[q].pts, u, 0.0);
                double lu0, lv0, lw0, lu1, lv1, lw1;
                frame_local_coords(&m8.frame, p_lo, &lu0, &lv0, &lw0);
                frame_local_coords(&m8.frame, p_hi, &lu1, &lv1, &lw1);
                if (!(lw0 < lw1)) disjoint_ok = false;
            }
        }
    }
    check(sw_ok, "ISO M8 2-turn (8 quarters) V-thread swept OK");
    check(geom_ok, "ISO M8 8x25=200 surface samples match exact r(v), z(u,v), & AABB");
    check(seam_ok, "ISO M8 exact bit-for-bit C0 control-point seams across all 7 transitions");
    check(disjoint_ok, "ISO M8 strict turn-to-turn axial separation (turn 0 < turn 1)");

    BrepHxsAssemblyCert ac;
    memset(&ac, 0, sizeof(ac));
    u64 rc = leanqbe_brep_hxs_eval_helix_aabb_and_seams(patches, 8, &ac);
    check(rc == BREP_HXS_OK && ac.n_patches == 8 && ac.n_seams_ok == 7 &&
          ac.n_turn_gaps_ok == 4,
          "ISO M8 8-quarter assembly certified OK (n=8, seams=7, turn_gaps=4)");

    /* 3b. Circular helical coil spring (rational quadratic arc profile, LH 3-4-5 frame) */
    BrepHxsSpec spring;
    memset(&spring, 0, sizeof(spring));
    spring.frame = make_rot345_frame(200, -100, 50);
    spring.radius = 5000; spring.pitch = 2000; spring.n_quarters = 8; spring.handedness = -1;
    spring.profile_r_min = 600; spring.profile_r_max = 600; spring.profile_z_height = 1200;

    /* Rational quadratic wire semicircle arc: (R-a, 0, w=1) -> (R+a, a, w=1) -> (R-a, 2a, w=2)
     *Wait: keep exact homogeneous coords within [r_inner*wp, r_outer*wp] & [0, zh*wp]: */
    BrepHxsProfile wire;
    memset(&wire, 0, sizeof(wire));
    wire.profile_kind = BREP_HXS_PROF_QUAD_ARC;
    wire.wr0 = 4400; wire.wz0 = 0;    wire.wp0 = 1; /* (4400, 0) */
    wire.wr1 = 5600; wire.wz1 = 600;  wire.wp1 = 1; /* (5600, 600) */
    wire.wr2 = 8800; wire.wz2 = 2400; wire.wp2 = 2; /* (4400, 1200), w=2 */

    BrepHxsThreadPatch sp_patches[8];
    bool sp_ok = true, sp_geom = true;
    for (u64 q = 0; q < 8; q++) {
        if (leanqbe_brep_hxs_sweep_thread_patch(&spring, q, &wire, &sp_patches[q]) != BREP_HXS_OK) {
            sp_ok = false;
        }
        for (int iu = 0; iu <= 4; iu++) {
            double u = (double)iu / 4.0;
            for (int iv = 0; iv <= 4; iv++) {
                double v = (double)iv / 4.0;
                Vec3d p = eval_thread_patch(sp_patches[q].pts, u, v);
                double lu, lv, lw, re, ze;
                frame_local_coords(&spring.frame, p, &lu, &lv, &lw);
                eval_profile_rz(&wire, v, &re, &ze);
                double r_err = fabs(lu * lu + lv * lv - re * re);
                double z_exp = ze + ((double)q + u) * (double)spring.pitch / 4.0;
                if (r_err > 1e-5 * re * re || fabs(lw - z_exp) > 1e-7 ||
                    !point_in_box(p, &sp_patches[q].aabb)) {
                    sp_geom = false;
                }
            }
        }
    }
    check(sp_ok && sp_geom, "LH 3-4-5 circular coil spring (quad arc profile) 200 samples exact");
    rc = leanqbe_brep_hxs_eval_helix_aabb_and_seams(sp_patches, 8, &ac);
    check(rc == BREP_HXS_OK && ac.n_patches == 8 && ac.n_seams_ok == 7 &&
          ac.n_turn_gaps_ok == 4,
          "Coil spring 8-quarter assembly certified OK");

    /* 3c. Fail-closed pitch / profile / tampering checks */
    BrepHxsSpec bad_sp = m8;
    bad_sp.profile_z_height = m8.pitch; /* self-intersecting! */
    BrepHxsThreadPatch tmp;
    check(leanqbe_brep_hxs_sweep_thread_patch(&bad_sp, 0, &vflank, &tmp) == BREP_HXS_ERR_DEGENERATE,
          "Sweep rejects self-intersecting pitch (zh == P)");

    BrepHxsProfile bad_pr = wire;
    bad_pr.wp1 = 5; /* invalid weight */
    check(leanqbe_brep_hxs_sweep_thread_patch(&spring, 0, &bad_pr, &tmp) == BREP_HXS_ERR_DEGENERATE,
          "Sweep rejects invalid profile weight wp=5");

    /* Adversarial assembly tampering: seam break, axial order, turn gap, AABB shrink */
    BrepHxsThreadPatch tampered[8];
    memcpy(tampered, patches, sizeof(patches));
    tampered[3].pts[1].wx += 1;
    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(tampered, 8, &ac) == BREP_HXS_ERR_TOPO,
          "Assembly certifier rejects 1-unit seam mismatch");

    memcpy(tampered, patches, sizeof(patches));
    tampered[2].z_start_48 = tampered[1].z_start_48;
    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(tampered, 8, &ac) == BREP_HXS_ERR_TOPO,
          "Assembly certifier rejects non-monotonic z_start_48");

    memcpy(tampered, patches, sizeof(patches));
    tampered[0].z_max_48 = tampered[4].z_min_48;
    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(tampered, 8, &ac) == BREP_HXS_ERR_TOPO,
          "Assembly certifier rejects turn-to-turn axial overlap (z_max(0) >= z_min(4))");

    memcpy(tampered, patches, sizeof(patches));
    tampered[5].aabb.xmax -= 1;
    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(tampered, 8, &ac) == BREP_HXS_ERR_TOPO,
          "Assembly certifier rejects tightened AABB violating convex hull");

    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(patches, 0, &ac) == BREP_HXS_ERR_DEGENERATE &&
          leanqbe_brep_hxs_eval_helix_aabb_and_seams(patches, 129, &ac) == BREP_HXS_ERR_DEGENERATE,
          "Assembly certifier rejects n_patches=0 and n_patches=129");
}

/* ============================================================================
 * 4. brep_hxs_twist_extrude_patch (Helical Gear Tooth Flanks)
 * ============================================================================ */
static void test_twist_extrude(void) {
    printf("[4] brep_hxs_twist_extrude_patch (helical gear tooth flanks, RH & LH)...\n");

    BrepHxsTwistSpec ts;
    memset(&ts, 0, sizeof(ts));
    ts.frame = make_rot345_frame(50, -75, 100);
    ts.z_base = 200;
    ts.height = 1500;
    ts.twist_num = 1;
    ts.twist_den = 4;

    /* Two adjacent involute tooth flank segments sharing (2300, 150). */
    BrepHxsSeg2 seg1 = { 2000, 0, 2300, 150 };
    BrepHxsSeg2 seg2 = { 2300, 150, 2500, 400 };
    BrepHxsTwistPatch tp1, tp2;

    u64 rc1 = leanqbe_brep_hxs_twist_extrude_patch(&ts, &seg1, &tp1);
    u64 rc2 = leanqbe_brep_hxs_twist_extrude_patch(&ts, &seg2, &tp2);
    check(rc1 == BREP_HXS_OK && rc2 == BREP_HXS_OK,
          "Two adjacent helical gear flank patches generated OK");
    check(tp1.r0_sq == 2000LL * 2000LL &&
          tp1.r1_sq == 2300LL * 2300LL + 150LL * 150LL &&
          tp1.z_top == 1700,
          "Twist patch metadata exact (r0_sq, r1_sq, z_top)");

    bool rad_ok = true, caps_ok = true, mono_ok = true, aabb_ok = true, seam_ok = true;
    for (int iv = 0; iv <= 4; iv++) {
        double v = (double)iv / 4.0;
        double sx = (1.0 - v) * (double)seg1.x0 + v * (double)seg1.x1;
        double sy = (1.0 - v) * (double)seg1.y0 + v * (double)seg1.y1;
        double r2_exp = sx * sx + sy * sy;
        double prev_z = -1e30;
        for (int iu = 0; iu <= 4; iu++) {
            double u = (double)iu / 4.0;
            Vec3d p = eval_twist_patch(tp1.pts, u, v);
            double lu, lv, lw;
            frame_local_coords(&ts.frame, p, &lu, &lv, &lw);
            if (fabs(lu * lu + lv * lv - r2_exp) > 1e-6 * r2_exp) rad_ok = false;
            if (iu == 0 && (fabs(lu - sx) > 1e-7 || fabs(lv - sy) > 1e-7 ||
                            fabs(lw - (double)ts.z_base) > 1e-7)) {
                caps_ok = false;
            }
            if (iu == 4 && fabs(lw - (double)(ts.z_base + ts.height)) > 1e-7) {
                caps_ok = false;
            }
            if (iu > 0 && !(lw > prev_z)) mono_ok = false;
            prev_z = lw;
            if (!point_in_box(p, &tp1.aabb)) aabb_ok = false;
        }
    }
    for (int iu = 0; iu <= 8; iu++) {
        double u = (double)iu / 8.0;
        Vec3d a = eval_twist_patch(tp1.pts, u, 1.0);
        Vec3d b = eval_twist_patch(tp2.pts, u, 0.0);
        if (vec3_dist(a, b) > 1e-9) seam_ok = false;
    }
    check(rad_ok, "Twist patch preserves exact radial distance r(u,v)^2 = r_seg(v)^2");
    check(caps_ok, "Twist patch matches exact bottom (z=z_base) & top (z=z_base+H) caps");
    check(mono_ok, "Twist patch axial coordinate strictly monotonic in u");
    check(aabb_ok, "Twist patch convex-hull AABB encloses all 25 sample points");
    check(seam_ok, "Watertight seam matching across adjacent gear tooth flank segments");

    /* Left-handed twist (-1/3) + fail-closed invalid twist_num/twist_den/height. */
    ts.twist_num = -1; ts.twist_den = 3;
    check(leanqbe_brep_hxs_twist_extrude_patch(&ts, &seg1, &tp1) == BREP_HXS_OK,
          "Left-handed twist (-1/3) returns BREP_HXS_OK");

    BrepHxsTwistSpec bad_ts = ts;
    bad_ts.twist_num = 5; bad_ts.twist_den = 4;
    check(leanqbe_brep_hxs_twist_extrude_patch(&bad_ts, &seg1, &tp1) == BREP_HXS_ERR_DEGENERATE,
          "Twist rejects |twist_num| > twist_den");
    bad_ts = ts;
    bad_ts.height = 0;
    check(leanqbe_brep_hxs_twist_extrude_patch(&bad_ts, &seg1, &tp1) == BREP_HXS_ERR_DEGENERATE,
          "Twist rejects height = 0");
}

/* ============================================================================
 * 5. Live mprotect(PROT_NONE) Guard-Page OOB Probes on ALL 5 Exports
 * ============================================================================ */
static void test_guard_pages(void) {
    printf("[5] Live mprotect(PROT_NONE) guard-page OOB probes (all 5 exports)...\n");

    GuardBuf g_spec = guard_alloc(sizeof(BrepHxsSpec));
    GuardBuf g_cert = guard_alloc(sizeof(BrepHxsCert));
    GuardBuf g_arc  = guard_alloc(sizeof(BrepHxsQuarterArc));
    GuardBuf g_prof = guard_alloc(sizeof(BrepHxsProfile));
    GuardBuf g_pats = guard_alloc(8 * sizeof(BrepHxsThreadPatch));
    GuardBuf g_ac   = guard_alloc(sizeof(BrepHxsAssemblyCert));
    GuardBuf g_ts   = guard_alloc(sizeof(BrepHxsTwistSpec));
    GuardBuf g_seg  = guard_alloc(sizeof(BrepHxsSeg2));
    GuardBuf g_tp   = guard_alloc(sizeof(BrepHxsTwistPatch));

    BrepHxsSpec *spec = (BrepHxsSpec *)g_spec.ptr;
    spec->frame = make_unit_frame(0, 0, 0);
    spec->radius = 4000; spec->pitch = 1250; spec->n_quarters = 8; spec->handedness = 1;
    spec->profile_r_min = 680; spec->profile_r_max = 0; spec->profile_z_height = 1080;

    BrepHxsProfile *prof = (BrepHxsProfile *)g_prof.ptr;
    prof->profile_kind = BREP_HXS_PROF_LINEAR;
    prof->wr0 = 3320; prof->wz0 = 0; prof->wp0 = 1;
    prof->wr2 = 4000; prof->wz2 = 540; prof->wp2 = 1;

    BrepHxsTwistSpec *ts = (BrepHxsTwistSpec *)g_ts.ptr;
    ts->frame = make_unit_frame(0, 0, 0);
    ts->z_base = 0; ts->height = 1000; ts->twist_num = 1; ts->twist_den = 4;

    BrepHxsSeg2 *seg = (BrepHxsSeg2 *)g_seg.ptr;
    seg->x0 = 2000; seg->y0 = 0; seg->x1 = 2400; seg->y1 = 200;

    check(leanqbe_brep_hxs_check_helix_params(spec, (BrepHxsCert *)g_cert.ptr) == BREP_HXS_OK,
          "Guard-page Export 1 (brep_hxs_check_helix_params) zero OOB");
    check(leanqbe_brep_hxs_gen_helix_quarter_arc(spec, 7, (BrepHxsQuarterArc *)g_arc.ptr) == BREP_HXS_OK,
          "Guard-page Export 2 (brep_hxs_gen_helix_quarter_arc) zero OOB");

    BrepHxsThreadPatch *pats = (BrepHxsThreadPatch *)g_pats.ptr;
    bool all_sw = true;
    for (u64 q = 0; q < 8; q++) {
        if (leanqbe_brep_hxs_sweep_thread_patch(spec, q, prof, &pats[q]) != BREP_HXS_OK) all_sw = false;
    }
    check(all_sw, "Guard-page Export 3 (brep_hxs_sweep_thread_patch x8) zero OOB");
    check(leanqbe_brep_hxs_twist_extrude_patch(ts, seg, (BrepHxsTwistPatch *)g_tp.ptr) == BREP_HXS_OK,
          "Guard-page Export 4 (brep_hxs_twist_extrude_patch) zero OOB");
    check(leanqbe_brep_hxs_eval_helix_aabb_and_seams(pats, 8, (BrepHxsAssemblyCert *)g_ac.ptr) ==
              BREP_HXS_OK,
          "Guard-page Export 5 (brep_hxs_eval_helix_aabb_and_seams) zero OOB");

    guard_free(g_spec); guard_free(g_cert); guard_free(g_arc);
    guard_free(g_prof); guard_free(g_pats); guard_free(g_ac);
    guard_free(g_ts);   guard_free(g_seg);  guard_free(g_tp);
}

int main(void) {
    printf("=== NativeBRepHelixSweep Live Silicon E2E & Guard-Page Suite ===\n");
    test_check_helix_params();
    test_gen_quarter_arcs();
    test_thread_and_spring_sweeps();
    test_twist_extrude();
    test_guard_pages();
    printf("=== SUMMARY: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
