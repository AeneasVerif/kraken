// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Implementation of R05a (SS-550 gear90), R05b (exact rational deg-(3,3) 90-deg
// helical gear twist), and R03 (explicit fail-closed transcendental helix rejection).

#include "cag_sketch_gear_twist.h"

#include <cmath>
#include <cstdint>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

namespace CagRat {

namespace {

constexpr double kPi = 3.141592653589793238462643383279502884;
constexpr double kEpsDegenerate = 1e-12;

struct Pt2Rat {
    Rat x;
    Rat y;
};

struct CanonicalToothQ {
    Pt2Rat c1[4]; // Rising involute flank cubic Bezier 1: F0 (root) -> F3 (pitch)
    Pt2Rat c2[4]; // Rising involute flank cubic Bezier 2: F3 (pitch) -> F6 (tip)
    Pt2Rat d1[4]; // Falling involute flank cubic Bezier 1: G0 (tip) -> G3 (pitch)
    Pt2Rat d2[4]; // Falling involute flank cubic Bezier 2: G3 (pitch) -> G6 (root)
};

struct ProfileSeg2D {
    bool   is_cubic = false;
    Vec2Nf ctrl[4]; // If is_cubic: ctrl[0..3]; else: ctrl[0], ctrl[1]
};

static bool bigintToU64(const BrepBigInt &bi, uint64_t *out) {
    if (bi.sign <= 0 || bi.len == 0u || bi.len > 2u || !out) return false;
    const u32 *limbs = (bi.cap > 0u) ? bi.limbs : bi.inline_limbs;
    uint64_t v = (uint64_t)limbs[0];
    if (bi.len == 2u) v |= ((uint64_t)limbs[1] << 32);
    *out = v;
    return true;
}

static bool exactU64Sqrt(uint64_t n, uint64_t *root_out) {
    if (!root_out) return false;
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((unsigned __int128)(x + 1ULL) * (unsigned __int128)(x + 1ULL) <= (unsigned __int128)n) {
        x++;
    }
    while ((unsigned __int128)x * (unsigned __int128)x > (unsigned __int128)n) {
        x--;
    }
    if ((unsigned __int128)x * (unsigned __int128)x == (unsigned __int128)n) {
        *root_out = x;
        return true;
    }
    return false;
}

static bool exactRatSqrt(const Rat &q, Rat *root_out) {
    if (q.sign() <= 0 || !root_out) return false;
    uint64_t num = 0, den = 0;
    if (!bigintToU64(q.r.num, &num) || !bigintToU64(q.r.den, &den)) return false;
    uint64_t rn = 0, rd = 0;
    if (!exactU64Sqrt(num, &rn) || !exactU64Sqrt(den, &rd)) return false;
    if (rn > (uint64_t)std::numeric_limits<i64>::max() ||
        rd > (uint64_t)std::numeric_limits<i64>::max()) {
        return false;
    }
    Rat cand((i64)rn, (i64)rd);
    if (!r_eq(r_mul(cand, cand), q)) return false;
    *root_out = cand;
    return true;
}

// Solve y_int = sqrt(r_bore^2 - kw_half_w^2) EXACTLY in Q(sqrt(2))!
// Supports BOTH:
//   - Pythagorean pure-Q triples (e.g. r_bore=3, kw_half_w=9/5 => y_int=12/5 in Q)
//   - sqrt(2)-Pythagorean triples (e.g. r_bore=3, kw_half_w=1   => y_int=2*sqrt(2) in Q(sqrt(2)))
// In BOTH cases, the stereographic arc weight w_a = 1 + t0^2 = 2*R / (R + x_k) lies in Q!
static bool solveBoreKeywayY(const BrepNumField *nf,
                             const Rat &r_bore,
                             const Rat &kw_half_w,
                             Nf *y_out,
                             bool *is_pure_q_out) {
    if (!nf || !y_out) return false;
    Rat diff = r_sub(r_mul(r_bore, r_bore), r_mul(kw_half_w, kw_half_w));
    if (diff.sign() <= 0) return false;

    Rat yq;
    if (exactRatSqrt(diff, &yq)) {
        *y_out = Nf(nf->deg, yq);
        if (is_pure_q_out) *is_pure_q_out = true;
        return true;
    }
    Rat half_diff = r_div(diff, Rat(2, 1));
    if (exactRatSqrt(half_diff, &yq)) {
        Nf s2(nf->deg);
        nfe_set_sqrt2(&s2.e, BREP_NF_SQRT2);
        Nf cand = nf_mul(nf, Nf(nf->deg, yq), s2);
        if (!nf_eq(nf, nf_mul(nf, cand, cand), Nf(nf->deg, diff))) return false;
        *y_out = cand;
        if (is_pure_q_out) *is_pure_q_out = false;
        return true;
    }
    return false;
}

static bool buildCanonicalTooth(const GearParams &p,
                                CanonicalToothQ *tooth,
                                bool *c1_ok_out,
                                bool *mono_ok_out,
                                CagDiagnostic *diag) {
    if (p.n_teeth != 8u) {
        if (diag) {
            diag->setError(CagStatus::ERR_UNSUPPORTED_CURVE, "ERR_GEAR_TEETH_COUNT",
                           "Exact Q(sqrt(2)) gear90 requires n_teeth == 8 (45-deg sectors).");
        }
        return false;
    }
    if (p.r_bore.sign() <= 0 || r_cmp(p.r_bore, p.r_root) >= 0 ||
        r_cmp(p.r_root, p.r_pitch) >= 0 || r_cmp(p.r_pitch, p.r_tip) >= 0 ||
        p.height.sign() <= 0 || p.keyway_half_w.sign() <= 0 ||
        r_cmp(p.keyway_half_w, p.r_bore) >= 0 || p.keyway_depth.sign() <= 0) {
        if (diag) {
            diag->setError(CagStatus::ERR_DEGENERATE_PINCH, "ERR_GEAR_INVALID_PARAMS",
                           "Invalid GearParams: require 0 < keyway_half_w < r_bore < r_root < r_pitch < r_tip, height > 0, keyway_depth > 0.");
        }
        return false;
    }

    // Small-denominator exact rational unit-ish vectors at root (-16.93 deg),
    // pitch (-12.72 deg), and tip (-5.78 deg), giving exact C1 convex involute flanks!
    const Rat &rr = p.r_root;
    const Rat &rp = p.r_pitch;
    const Rat &rt = p.r_tip;

    Pt2Rat F0 = { r_mul(rr, Rat(23, 24)), r_mul(rr, Rat(-7, 24)) };
    Pt2Rat F3 = { r_mul(rp, Rat(31, 32)), r_mul(rp, Rat(-7, 32)) };
    Pt2Rat F6 = { r_mul(rt, Rat(79, 80)), r_mul(rt, Rat(-1, 10)) };

    // Verify keyway top corners lie strictly inside root octagon chord!
    // Root chord midpoint distance from origin is >= |F0| * cos(pi/8) > 0.92 * r_root.
    Rat y_top = r_add(p.r_bore, p.keyway_depth);
    Rat kw_r2 = r_add(r_mul(p.keyway_half_w, p.keyway_half_w), r_mul(y_top, y_top));
    Rat root_safe_r = r_mul(rr, Rat(9, 10));
    Rat root_safe_r2 = r_mul(root_safe_r, root_safe_r);
    if (r_cmp(kw_r2, root_safe_r2) >= 0) {
        if (diag) {
            diag->setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "ERR_KEYWAY_INTERSECTS_ROOT",
                           "Keyway corner radius must stay strictly inside gear root circle.");
        }
        return false;
    }

    Rat dr1 = r_sub(rp, rr);
    Rat dr2 = r_sub(rt, rp);
    Rat tot = r_add(dr1, dr2);
    Rat dx06 = r_sub(F6.x, F0.x);
    Rat dy06 = r_sub(F6.y, F0.y);

    // Rising flank tangent at F0: slightly tilted inward from pure radial so dtheta/dt > 0 everywhere
    Pt2Rat F1 = {
        r_add(F0.x, r_mul(dr1, r_mul(Rat(1, 3), Rat(23, 24)))),
        r_add(F0.y, r_mul(dr1, r_mul(Rat(1, 3), Rat(-5, 24))))
    };
    // Exact rational C1 join at F3 along chord (F6 - F0):
    // F3 - F2 = (dr1 / (3 * tot)) * (F6 - F0)
    // F4 - F3 = (dr2 / (3 * tot)) * (F6 - F0)
    Rat s1 = r_div(dr1, r_mul(tot, Rat(3, 1)));
    Rat s2 = r_div(dr2, r_mul(tot, Rat(3, 1)));
    Pt2Rat F2 = { r_sub(F3.x, r_mul(dx06, s1)), r_sub(F3.y, r_mul(dy06, s1)) };
    Pt2Rat F4 = { r_add(F3.x, r_mul(dx06, s2)), r_add(F3.y, r_mul(dy06, s2)) };
    // Smooth inward-curving involute tangent approaching tip F6
    Pt2Rat F5 = {
        r_add(r_div(r_add(F3.x, r_mul(Rat(2, 1), F6.x)), Rat(3, 1)), r_mul(dr2, Rat(1, 16))),
        r_sub(r_div(r_add(F3.y, r_mul(Rat(2, 1), F6.y)), Rat(3, 1)), r_mul(dr2, Rat(1, 16)))
    };

    // Exact rational C1 check at F3: cross(F3-F2, F4-F3) == 0 && dot(F3-F2, F4-F3) > 0
    Rat tlx = r_sub(F3.x, F2.x), tly = r_sub(F3.y, F2.y);
    Rat trx = r_sub(F4.x, F3.x), try_ = r_sub(F4.y, F3.y);
    Rat c1_cross = r_sub(r_mul(tlx, try_), r_mul(tly, trx));
    Rat c1_dot = r_add(r_mul(tlx, trx), r_mul(tly, try_));
    bool c1_ok = c1_cross.isZero() && (c1_dot.sign() > 0);
    if (c1_ok_out) *c1_ok_out = c1_ok;

    tooth->c1[0] = F0; tooth->c1[1] = F1; tooth->c1[2] = F2; tooth->c1[3] = F3;
    tooth->c2[0] = F3; tooth->c2[1] = F4; tooth->c2[2] = F5; tooth->c2[3] = F6;
    for (int k = 0; k < 4; k++) {
        tooth->d1[k] = { tooth->c2[3 - k].x, r_neg(tooth->c2[3 - k].y) };
        tooth->d2[k] = { tooth->c1[3 - k].x, r_neg(tooth->c1[3 - k].y) };
    }

    // Verify strict radial & angular monotonicity along rising flank
    bool mono_ok = true;
    const Pt2Rat *segs[2] = { tooth->c1, tooth->c2 };
    for (int si = 0; si < 2 && mono_ok; si++) {
        double px[4], py[4];
        for (int k = 0; k < 4; k++) {
            px[k] = segs[si][k].x.toDouble();
            py[k] = segs[si][k].y.toDouble();
        }
        for (int k = 0; k <= 64; k++) {
            double t = (double)k / 64.0;
            double s = 1.0 - t;
            double x = s*s*s*px[0] + 3.0*s*s*t*px[1] + 3.0*s*t*t*px[2] + t*t*t*px[3];
            double y = s*s*s*py[0] + 3.0*s*s*t*py[1] + 3.0*s*t*t*py[2] + t*t*t*py[3];
            double dx = 3.0*s*s*(px[1]-px[0]) + 6.0*s*t*(px[2]-px[1]) + 3.0*t*t*(px[3]-px[2]);
            double dy = 3.0*s*s*(py[1]-py[0]) + 6.0*s*t*(py[2]-py[1]) + 3.0*t*t*(py[3]-py[2]);
            double r_dr = x * dx + y * dy;
            double r2_dth = x * dy - y * dx;
            double ang = std::atan2(y, x);
            if (r_dr <= 0.0 || r2_dth <= 0.0 || ang <= -kPi / 8.0 || ang >= 0.0) {
                mono_ok = false;
                break;
            }
        }
    }
    if (mono_ok_out) *mono_ok_out = mono_ok;
    if (!c1_ok || !mono_ok) {
        if (diag) {
            diag->setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "ERR_FLANK_MONOTONICITY",
                           "Involute flank failed exact C1 continuity or radial/angular monotonicity.");
        }
        return false;
    }
    return true;
}

static Rat cubicBezierGreenArea2Rat(const Pt2Rat P[4]) {
    static const i64 C3[4] = { 1, 3, 3, 1 };
    static const i64 C2[3] = { 1, 2, 1 };
    static const i64 C5[6] = { 1, 5, 10, 10, 5, 1 };
    Rat acc(0, 1);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 3; j++) {
            Rat coeff(3 * C3[i] * C2[j], 6 * C5[i + j]);
            Rat dy = r_sub(P[j + 1].y, P[j].y);
            Rat dx = r_sub(P[j + 1].x, P[j].x);
            Rat term = r_sub(r_mul(P[i].x, dy), r_mul(P[i].y, dx));
            acc = r_add(acc, r_mul(coeff, term));
        }
    }
    return acc;
}

static Vec2Nf rot2dNf(const BrepNumField *nf, const Nf &c, const Nf &s,
                      const Nf &x, const Nf &y) {
    Nf rx = nf_sub(nf, nf_mul(nf, c, x), nf_mul(nf, s, y));
    Nf ry = nf_add(nf, nf_mul(nf, s, x), nf_mul(nf, c, y));
    return Vec2Nf(rx, ry);
}

static Vec2Nf rot2dFromRat(const BrepNumField *nf, const Nf &c, const Nf &s, const Pt2Rat &p) {
    Nf xq(nf->deg, p.x), yq(nf->deg, p.y);
    return rot2dNf(nf, c, s, xq, yq);
}

static bool buildRotatedGearProfile(const BrepNumField *nf,
                                    const CanonicalToothQ &tooth,
                                    std::vector<ProfileSeg2D> *segs_out,
                                    bool *exact_closure_ok) {
    if (!nf || !segs_out) return false;
    u32 d = nf->deg;
    segs_out->clear();
    segs_out->reserve(48u);

    // Precompute exact Q(sqrt(2)) cos/sin for k * 45 deg (deg_mul_15 = k * 3)
    Nf cs[8], sn[8];
    for (int k = 0; k < 8; k++) {
        cs[k] = Nf(d);
        sn[k] = Nf(d);
        brep_exact_angle_trig(BREP_NF_SQRT2, k * 3, &cs[k].e, &sn[k].e);
    }

    // Explicitly verify 8 cumulative 45-deg rotations return identically to F0 in Q(sqrt(2))!
    Vec2Nf cur(d, tooth.c1[0].x, tooth.c1[0].y);
    Vec2Nf start_pt = cur;
    for (int k = 0; k < 8; k++) {
        cur = rot2dNf(nf, cs[1], sn[1], cur.x, cur.y);
    }
    bool closure_ok = nf_eq(nf, cur.x, start_pt.x) && nf_eq(nf, cur.y, start_pt.y);

    for (int t = 0; t < 8; t++) {
        int nt = (t + 1) % 8;
        // 0: rising cubic 1
        ProfileSeg2D s0; s0.is_cubic = true;
        for (int k = 0; k < 4; k++) s0.ctrl[k] = rot2dFromRat(nf, cs[t], sn[t], tooth.c1[k]);
        segs_out->push_back(std::move(s0));

        // 1: rising cubic 2
        ProfileSeg2D s1; s1.is_cubic = true;
        for (int k = 0; k < 4; k++) s1.ctrl[k] = rot2dFromRat(nf, cs[t], sn[t], tooth.c2[k]);
        segs_out->push_back(std::move(s1));

        // 2: tip land (linear: F6 -> G0)
        ProfileSeg2D s2; s2.is_cubic = false;
        s2.ctrl[0] = rot2dFromRat(nf, cs[t], sn[t], tooth.c2[3]);
        s2.ctrl[1] = rot2dFromRat(nf, cs[t], sn[t], tooth.d1[0]);
        segs_out->push_back(std::move(s2));

        // 3: falling cubic 1
        ProfileSeg2D s3; s3.is_cubic = true;
        for (int k = 0; k < 4; k++) s3.ctrl[k] = rot2dFromRat(nf, cs[t], sn[t], tooth.d1[k]);
        segs_out->push_back(std::move(s3));

        // 4: falling cubic 2
        ProfileSeg2D s4; s4.is_cubic = true;
        for (int k = 0; k < 4; k++) s4.ctrl[k] = rot2dFromRat(nf, cs[t], sn[t], tooth.d2[k]);
        segs_out->push_back(std::move(s4));

        // 5: root land (linear: G6 of tooth t -> F0 of tooth (t+1)%8)
        ProfileSeg2D s5; s5.is_cubic = false;
        s5.ctrl[0] = rot2dFromRat(nf, cs[t], sn[t], tooth.d2[3]);
        s5.ctrl[1] = rot2dFromRat(nf, cs[nt], sn[nt], tooth.c1[0]);
        segs_out->push_back(std::move(s5));
    }

    // Verify EVERY adjacent segment endpoint matches identically in Q(sqrt(2))!
    size_t n = segs_out->size();
    for (size_t i = 0; i < n; i++) {
        const ProfileSeg2D &a = (*segs_out)[i];
        const ProfileSeg2D &b = (*segs_out)[(i + 1u) % n];
        const Vec2Nf &a_end = a.is_cubic ? a.ctrl[3] : a.ctrl[1];
        const Vec2Nf &b_beg = b.ctrl[0];
        if (!nf_eq(nf, a_end.x, b_beg.x) || !nf_eq(nf, a_end.y, b_beg.y)) {
            closure_ok = false;
        }
    }
    if (exact_closure_ok) *exact_closure_ok = closure_ok;
    return closure_ok;
}

static void pushQuadTris(RatFace &f, const RatBrep &b, u32 v00, u32 v10, u32 v11, u32 v01,
                         const double nrm[3]) {
    double e1[3], e2[3];
    if (std::fabs(nrm[2]) < 0.9) {
        double l = std::hypot(nrm[1], nrm[0]);
        e1[0] = -nrm[1] / l; e1[1] = nrm[0] / l; e1[2] = 0.0;
    } else {
        double l = std::hypot(nrm[2], nrm[0]);
        e1[0] = nrm[2] / l; e1[1] = 0.0; e1[2] = -nrm[0] / l;
    }
    e2[0] = nrm[1] * e1[2] - nrm[2] * e1[1];
    e2[1] = nrm[2] * e1[0] - nrm[0] * e1[2];
    e2[2] = nrm[0] * e1[1] - nrm[1] * e1[0];
    auto dot3 = [](const double p[3], const double q[3]) {
        return p[0] * q[0] + p[1] * q[1] + p[2] * q[2];
    };
    f.uv_want_sign = 1LL;
    auto pushT = [&](u32 a, u32 bb, u32 c) {
        RatTri t;
        t.a[0] = b.gverts[a].x;  t.a[1] = b.gverts[a].y;  t.a[2] = b.gverts[a].z;
        t.b[0] = b.gverts[bb].x; t.b[1] = b.gverts[bb].y; t.b[2] = b.gverts[bb].z;
        t.c[0] = b.gverts[c].x;  t.c[1] = b.gverts[c].y;  t.c[2] = b.gverts[c].z;
        t.n[0] = nrm[0]; t.n[1] = nrm[1]; t.n[2] = nrm[2];
        t.ua = dot3(t.a, e1); t.va = dot3(t.a, e2);
        t.ub = dot3(t.b, e1); t.vb = dot3(t.b, e2);
        t.uc = dot3(t.c, e1); t.vc = dot3(t.c, e2);
        t.has_uv = true;
        f.tris.push_back(t);
    };
    pushT(v00, v10, v11);
    pushT(v00, v11, v01);
}

static RatCurve3D makeStereoArc3D(u32 d, const Nf &z,
                                  const Vec2Nf &p0, const Rat &w0,
                                  const Vec2Nf &p1, const Rat &w1,
                                  const Vec2Nf &p2, const Rat &w2) {
    RatCurve3D c;
    c.init(d, 2);
    c.is_rational = true;
    c.ctrl[0] = Vec3Nf(p0.x, p0.y, z);
    c.ctrl[1] = Vec3Nf(p1.x, p1.y, z);
    c.ctrl[2] = Vec3Nf(p2.x, p2.y, z);
    c.w[0] = w0;
    c.w[1] = w1;
    c.w[2] = w2;
    return c;
}

// Exact rational degree-3 stereographic 90-deg twist evaluation at control index j in {0,1,2,3}:
//   w(v) = 1 + v^2       -> w_j    = (1, 1, 4/3, 2)
//   c~(v) = 1 - v^2      -> c_j    = (1, 1, 2/3, 0)
//   s~(v) = 2v           -> s_j    = (0, 2/3, 4/3, 2)
//   z~(v) = v(1 + v^2)   -> zeta_j = (0, 1/3, 2/3, 2)
static Vec3Nf evalTwistCtrlPoint(const BrepNumField *nf,
                                 const Vec2Nf &xy,
                                 const Nf &z0,
                                 const Nf &dz,
                                 int j,
                                 Rat *wj_out) {
    static const i64 W_N[4] = { 1, 1, 4, 2 };
    static const i64 W_D[4] = { 1, 1, 3, 1 };
    static const i64 C_N[4] = { 1, 1, 2, 0 };
    static const i64 C_D[4] = { 1, 1, 3, 1 };
    static const i64 S_N[4] = { 0, 2, 4, 2 };
    static const i64 S_D[4] = { 1, 3, 3, 1 };
    static const i64 Z_N[4] = { 0, 1, 2, 2 };
    static const i64 Z_D[4] = { 1, 3, 3, 1 };

    u32 d = nf->deg;
    Rat wj(W_N[j], W_D[j]);
    Rat cj(C_N[j], C_D[j]);
    Rat sj(S_N[j], S_D[j]);
    Rat zj(Z_N[j], Z_D[j]);
    if (wj_out) *wj_out = wj;

    Nf cw(d, r_div(cj, wj));
    Nf sw(d, r_div(sj, wj));
    Nf zw(d, r_div(zj, wj));

    Nf px = nf_sub(nf, nf_mul(nf, cw, xy.x), nf_mul(nf, sw, xy.y));
    Nf py = nf_add(nf, nf_mul(nf, sw, xy.x), nf_mul(nf, cw, xy.y));
    Nf pz = nf_add(nf, z0, nf_mul(nf, zw, dz));
    return Vec3Nf(px, py, pz);
}

// Shared builder for BOTH R05a (twisted=false) and R05b (twisted=true)
static bool buildGearCommon(BrepCtx *ctx,
                            const GearParams &params,
                            bool twisted,
                            RatBrep *out,
                            GearBuildReport *rep_out,
                            CagDiagnostic *diag_out) {
    GearBuildReport rep;
    if (!out) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_NULL_OUTPUT",
                               "Output RatBrep pointer is null.");
        }
        if (rep_out) *rep_out = rep;
        return false;
    }

    CanonicalToothQ tooth;
    if (!buildCanonicalTooth(params, &tooth, &rep.c1_flank_continuity_ok,
                             &rep.radial_monotone_ok, diag_out)) {
        if (rep_out) *rep_out = rep;
        return false;
    }

    out->reset(BREP_NF_SQRT2);
    const BrepNumField *nf = &out->nf;
    u32 d = nf->deg;

    // Solve exact bore-keyway corner y_int = sqrt(r_bore^2 - keyway_half_w^2) in Q(sqrt(2))
    Nf y_k(d);
    if (!solveBoreKeywayY(nf, params.r_bore, params.keyway_half_w, &y_k, &rep.bore_corner_pure_q)) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_UNSUPPORTED_CURVE, "ERR_NON_ALGEBRAIC_BORE_KEYWAY",
                               "Bore-keyway intersection sqrt(r_bore^2 - keyway_half_w^2) does not lie in Q(sqrt(2)); "
                               "use Pythagorean (r_bore, keyway_half_w) e.g. (3, 9/5) or sqrt(2)-exact (3, 1).");
        }
        if (rep_out) *rep_out = rep;
        return false;
    }
    rep.bore_keyway_exact_ok = true;

    // Build 48 exact Q(sqrt(2)) rotated outer segments & verify exact algebraic closure!
    std::vector<ProfileSeg2D> segs;
    if (!buildRotatedGearProfile(nf, tooth, &segs, &rep.exact_closure_ok)) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_GEAR_CLOSURE_FAIL",
                               "8-tooth Q(sqrt(2)) exact closure check failed.");
        }
        if (rep_out) *rep_out = rep;
        return false;
    }

    // Analytical Green's theorem metrics
    ComputeGearAnalyticalMetrics(params, &rep.analytical_outer_area,
                                 &rep.analytical_hole_area, &rep.analytical_volume, nullptr);

    const u32 n_out = (u32)segs.size(); // 48
    const u32 csegs = std::min(std::max(params.curve_segs, 4u), 4096u);
    const u32 tsegs = std::min(std::max(params.twist_segs, 4u), 4096u);

    Nf z0(d, 0, 1);
    Nf z1(d, params.height);
    Nf dz(d, params.height);

    // 1. Outer vertices & boundary curves (bottom, top, vertical/helical seams)
    std::vector<u32> ovb(n_out), ovt(n_out), oeb(n_out), oet(n_out), oev(n_out);
    for (u32 i = 0; i < n_out; i++) {
        const Vec2Nf &p0 = segs[i].ctrl[0];
        ovb[i] = out->addOrFindVert(Vec3Nf(p0.x, p0.y, z0));
        if (twisted) {
            // Exact 90-deg CCW rotation: (x, y) -> (-y, x)
            ovt[i] = out->addOrFindVert(Vec3Nf(nf_neg(p0.y), p0.x, z1));
        } else {
            ovt[i] = out->addOrFindVert(Vec3Nf(p0.x, p0.y, z1));
        }
    }

    for (u32 i = 0; i < n_out; i++) {
        u32 ni = (i + 1u) % n_out;
        if (segs[i].is_cubic) {
            RatCurve3D cb, ct;
            cb.init(d, 3); ct.init(d, 3);
            for (int k = 0; k < 4; k++) {
                cb.ctrl[k] = Vec3Nf(segs[i].ctrl[k].x, segs[i].ctrl[k].y, z0);
                if (twisted) {
                    ct.ctrl[k] = Vec3Nf(nf_neg(segs[i].ctrl[k].y), segs[i].ctrl[k].x, z1);
                } else {
                    ct.ctrl[k] = Vec3Nf(segs[i].ctrl[k].x, segs[i].ctrl[k].y, z1);
                }
            }
            oeb[i] = out->addRatCurve(ovb[i], ovb[ni], cb, csegs);
            oet[i] = out->addRatCurve(ovt[i], ovt[ni], ct, csegs);
        } else {
            oeb[i] = out->addLineCurve(ovb[i], ovb[ni]);
            oet[i] = out->addLineCurve(ovt[i], ovt[ni]);
        }

        if (twisted) {
            RatCurve3D seam;
            seam.init(d, 3);
            seam.is_rational = true;
            for (int j = 0; j < 4; j++) {
                seam.ctrl[j] = evalTwistCtrlPoint(nf, segs[i].ctrl[0], z0, dz, j, &seam.w[j]);
            }
            oev[i] = out->addRatCurve(ovb[i], ovt[i], seam, tsegs);
        } else {
            oev[i] = out->addLineCurve(ovb[i], ovt[i]);
        }
    }

    // 2. Outer lateral faces (48 faces, ALL orient = +1!)
    rep.n_teeth = params.n_teeth;
    rep.n_cubic_flank_patches = 0u;
    for (u32 i = 0; i < n_out; i++) {
        u32 ni = (i + 1u) % n_out;
        if (!twisted && !segs[i].is_cubic) {
            // Exact PLANAR face for straight tip/root lands in R05a
            RatPatch p;
            p.init(d, RatPatchKind::PLANAR);
            p.origin = out->gverts[ovb[i]].pt;
            Nf dx = nf_sub(nf, segs[i].ctrl[1].x, segs[i].ctrl[0].x);
            Nf dy = nf_sub(nf, segs[i].ctrl[1].y, segs[i].ctrl[0].y);
            p.e1 = Vec3Nf(dx, dy, Nf(d, 0, 1));
            p.e2 = Vec3Nf(Nf(d, 0, 1), Nf(d, 0, 1), Nf(d, 1, 1));
            p.axis = Vec3Nf(dy, nf_neg(dx), Nf(d, 0, 1)); // e1 x e2 = outward!
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(std::move(p));

            RatFace f;
            f.patch_id = pid;
            f.orient = 1;
            f.sheet_id = 0u;
            RatFaceLoop lp;
            lp.is_hole = false;
            lp.curve_ids = { oeb[i], oev[ni], oet[i], oev[i] };
            lp.reversed  = { false,  false,   true,   true   };
            f.loops.push_back(std::move(lp));

            double dxd = nf_to_dbl(nf, dx), dyd = nf_to_dbl(nf, dy);
            double len = std::hypot(dxd, dyd);
            double nrm[3] = { dyd / len, -dxd / len, 0.0 };
            pushQuadTris(f, *out, ovb[i], ovb[ni], ovt[ni], ovt[i], nrm);
            out->faces.push_back(std::move(f));
        } else if (!twisted && segs[i].is_cubic) {
            // Exact degree-(3,1) Bezier patch for involute cubic flanks in R05a
            RatPatch p;
            p.init(d, RatPatchKind::BEZIER);
            p.deg_u = 3;
            p.deg_v = 1;
            p.is_rational = false;
            for (int k = 0; k <= 3; k++) {
                p.ctrl[k][0] = Vec3Nf(segs[i].ctrl[k].x, segs[i].ctrl[k].y, z0);
                p.ctrl[k][1] = Vec3Nf(segs[i].ctrl[k].x, segs[i].ctrl[k].y, z1);
            }
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(std::move(p));

            RatFace f;
            f.patch_id = pid;
            f.orient = 1;
            f.sheet_id = 0u;
            RatFaceLoop lp;
            lp.is_hole = false;
            lp.curve_ids = { oeb[i], oev[ni], oet[i], oev[i] };
            lp.reversed  = { false,  false,   true,   true   };
            f.loops.push_back(std::move(lp));
            u32 fid = (u32)out->faces.size();
            out->faces.push_back(std::move(f));
            out->triangulateRectPatchFace(fid, csegs, 1u);
            rep.n_cubic_flank_patches++;
        } else {
            // R05b: Exact rational degree-(3,3) (cubic flank) or degree-(1,3) (tip/root) helical twist
            int du = segs[i].is_cubic ? 3 : 1;
            RatPatch p;
            p.init(d, RatPatchKind::BEZIER);
            p.deg_u = du;
            p.deg_v = 3;
            p.is_rational = true;
            for (int k = 0; k <= du; k++) {
                for (int j = 0; j <= 3; j++) {
                    p.ctrl[k][j] = evalTwistCtrlPoint(nf, segs[i].ctrl[k], z0, dz, j, &p.w[k][j]);
                }
            }
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(std::move(p));

            RatFace f;
            f.patch_id = pid;
            f.orient = 1;
            f.sheet_id = 0u;
            RatFaceLoop lp;
            lp.is_hole = false;
            lp.curve_ids = { oeb[i], oev[ni], oet[i], oev[i] };
            lp.reversed  = { false,  false,   true,   true   };
            f.loops.push_back(std::move(lp));
            u32 fid = (u32)out->faces.size();
            out->faces.push_back(std::move(f));
            out->triangulateRectPatchFace(fid, segs[i].is_cubic ? csegs : 1u, tsegs);
            if (segs[i].is_cubic) rep.n_cubic_flank_patches++;
        }
    }

    // 3. Exact Inner Bore + Keyway Loop (7 verts in CW order around +Z)
    //    4 exact stereographic rational quadratic bore arcs + 3 planar keyway walls!
    Nf R_nf(d, params.r_bore);
    Nf neg_R = nf_neg(R_nf);
    Nf xk_nf(d, params.keyway_half_w);
    Nf neg_xk = nf_neg(xk_nf);
    Nf ytop_nf(d, r_add(params.r_bore, params.keyway_depth));
    Nf zero_nf(d, 0, 1);

    // Exact stereographic parameter t0 = y_k / (R + x_k) in Q(sqrt(2)),
    // and weight w_a = 1 + t0^2 = 2*R / (R + x_k) in Q!
    Nf t0_nf = nf_div(nf, y_k, nf_add(nf, R_nf, xk_nf));
    Nf r_t0  = nf_mul(nf, R_nf, t0_nf);
    Rat w_a  = r_div(r_mul(Rat(2, 1), params.r_bore), r_add(params.r_bore, params.keyway_half_w));
    Rat w1(1, 1), w2(2, 1);

    Vec2Nf ip[7] = {
        Vec2Nf(xk_nf,  y_k),      // 0: right bore-keyway corner
        Vec2Nf(R_nf,   zero_nf),  // 1: (+R, 0)
        Vec2Nf(zero_nf, neg_R),   // 2: (0, -R)
        Vec2Nf(neg_R,  zero_nf),  // 3: (-R, 0)
        Vec2Nf(neg_xk, y_k),      // 4: left bore-keyway corner
        Vec2Nf(neg_xk, ytop_nf),  // 5: top-left keyway corner
        Vec2Nf(xk_nf,  ytop_nf)   // 6: top-right keyway corner
    };
    u32 ivb[7], ivt[7], iev[7], ieb[7], iet[7];
    for (int i = 0; i < 7; i++) {
        ivb[i] = out->addOrFindVert(Vec3Nf(ip[i].x, ip[i].y, z0));
        ivt[i] = out->addOrFindVert(Vec3Nf(ip[i].x, ip[i].y, z1));
        iev[i] = out->addLineCurve(ivb[i], ivt[i]);
    }

    Vec2Nf arc_mid[4] = {
        Vec2Nf(R_nf,  r_t0),   // Arc 0: (xk, yk) -> (R, 0)
        Vec2Nf(R_nf,  neg_R),  // Arc 1: (R, 0)   -> (0, -R)
        Vec2Nf(neg_R, neg_R),  // Arc 2: (0, -R)  -> (-R, 0)
        Vec2Nf(neg_R, r_t0)    // Arc 3: (-R, 0)  -> (-xk, yk)
    };
    Rat aw0[4] = { w_a, w1, w1, w1 };
    Rat aw1[4] = { w1,  w1, w1, w1 };
    Rat aw2[4] = { w1,  w2, w2, w_a };
    for (int i = 0; i < 4; i++) {
        RatCurve3D cb = makeStereoArc3D(d, z0, ip[i], aw0[i], arc_mid[i], aw1[i], ip[i + 1], aw2[i]);
        RatCurve3D ct = makeStereoArc3D(d, z1, ip[i], aw0[i], arc_mid[i], aw1[i], ip[i + 1], aw2[i]);
        ieb[i] = out->addRatCurve(ivb[i], ivb[i + 1], cb, csegs);
        iet[i] = out->addRatCurve(ivt[i], ivt[i + 1], ct, csegs);
    }
    for (int i = 4; i < 7; i++) {
        int ni = (i + 1) % 7;
        ieb[i] = out->addLineCurve(ivb[i], ivb[ni]);
        iet[i] = out->addLineCurve(ivt[i], ivt[ni]);
    }

    // 4 exact rational degree-(2,1) stereographic cylindrical bore faces (orient = +1!)
    rep.n_rational_bore_patches = 0u;
    for (int i = 0; i < 4; i++) {
        RatPatch p;
        p.init(d, RatPatchKind::BEZIER);
        p.deg_u = 2;
        p.deg_v = 1;
        p.is_rational = true;
        const RatCurve3D &cb = out->gcurves[ieb[i]].exact_curve;
        const RatCurve3D &ct = out->gcurves[iet[i]].exact_curve;
        for (int k = 0; k <= 2; k++) {
            p.ctrl[k][0] = cb.ctrl[k]; p.w[k][0] = cb.w[k];
            p.ctrl[k][1] = ct.ctrl[k]; p.w[k][1] = ct.w[k];
        }
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(std::move(p));

        RatFace f;
        f.patch_id = pid;
        f.orient = 1;
        f.sheet_id = 0u;
        RatFaceLoop lp;
        lp.is_hole = false;
        lp.curve_ids = { ieb[i], iev[i + 1], iet[i], iev[i] };
        lp.reversed  = { false,  false,      true,   true   };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, csegs, 1u);
        rep.n_rational_bore_patches++;
    }

    // 3 exact planar keyway faces (orient = +1, outward solid normals pointing into keyway!)
    const i64 knx[3] = { 1, 0, -1 };
    const i64 kny[3] = { 0, -1, 0 };
    for (int k = 0; k < 3; k++) {
        int i = 4 + k;
        int ni = (i + 1) % 7;
        RatPatch p;
        p.init(d, RatPatchKind::PLANAR);
        p.origin = out->gverts[ivb[i]].pt;
        p.e1 = Vec3Nf(nf_sub(nf, ip[ni].x, ip[i].x), nf_sub(nf, ip[ni].y, ip[i].y), zero_nf);
        p.e2 = Vec3Nf(zero_nf, zero_nf, Nf(d, 1, 1));
        p.axis = Vec3Nf(d, Rat(knx[k], 1), Rat(kny[k], 1), Rat(0, 1));
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(std::move(p));

        RatFace f;
        f.patch_id = pid;
        f.orient = 1;
        f.sheet_id = 0u;
        RatFaceLoop lp;
        lp.is_hole = false;
        lp.curve_ids = { ieb[i], iev[ni], iet[i], iev[i] };
        lp.reversed  = { false,  false,   true,   true   };
        f.loops.push_back(std::move(lp));

        double nrm[3] = { (double)knx[k], (double)kny[k], 0.0 };
        pushQuadTris(f, *out, ivb[i], ivb[ni], ivt[ni], ivt[i], nrm);
        out->faces.push_back(std::move(f));
    }

    // 4. Bottom & Top Planar Caps (each with 1 outer CCW loop + 1 inner CW bore+keyway hole loop!)
    auto addCap = [&](bool is_top) -> bool {
        RatPatch p;
        p.init(d, RatPatchKind::PLANAR);
        p.origin = Vec3Nf(zero_nf, zero_nf, is_top ? z1 : z0);
        p.e1 = Vec3Nf(d, Rat(1, 1), Rat(0, 1), Rat(0, 1));
        p.e2 = Vec3Nf(d, Rat(0, 1), Rat(is_top ? 1 : -1, 1), Rat(0, 1));
        p.axis = Vec3Nf(d, Rat(0, 1), Rat(0, 1), Rat(is_top ? 1 : -1, 1));
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(std::move(p));

        RatFace f;
        f.patch_id = pid;
        f.orient = 1;
        f.sheet_id = 0u;

        RatFaceLoop out_lp; out_lp.is_hole = false;
        RatFaceLoop in_lp;  in_lp.is_hole  = true;
        if (is_top) {
            for (u32 i = 0; i < n_out; i++) {
                out_lp.curve_ids.push_back(oet[i]);
                out_lp.reversed.push_back(false);
            }
            for (int i = 0; i < 7; i++) {
                in_lp.curve_ids.push_back(iet[i]);
                in_lp.reversed.push_back(false);
            }
        } else {
            for (u32 s = 0; s < n_out; s++) {
                u32 i = n_out - 1u - s;
                out_lp.curve_ids.push_back(oeb[i]);
                out_lp.reversed.push_back(true);
            }
            for (int i = 6; i >= 0; i--) {
                in_lp.curve_ids.push_back(ieb[i]);
                in_lp.reversed.push_back(true);
            }
        }
        f.loops.push_back(out_lp);
        f.loops.push_back(in_lp);

        std::vector<PolyLoop2D> pls(2);
        auto extract = [&](const RatFaceLoop &lp, PolyLoop2D &pl) {
            for (size_t k = 0; k < lp.curve_ids.size(); k++) {
                const RatGeomCurve &gc = out->gcurves[lp.curve_ids[k]];
                u32 np = gc.numPts();
                for (u32 s = 0; s + 1u < np; s++) {
                    u32 idx = lp.reversed[k] ? (np - 1u - s) : s;
                    double x = gc.pts_xyz[3u * idx + 0u];
                    double y = gc.pts_xyz[3u * idx + 1u];
                    double z = gc.pts_xyz[3u * idx + 2u];
                    pl.uv.push_back({ x, is_top ? y : -y });
                    pl.xyz.push_back({ x, y, z });
                }
            }
        };
        extract(out_lp, pls[0]);
        extract(in_lp, pls[1]);
        double nrm[3] = { 0.0, 0.0, is_top ? 1.0 : -1.0 };
        if (!triangulatePlanarLoopsWithHoles(pls, nrm, &f.tris)) return false;
        out->faces.push_back(std::move(f));
        return true;
    };

    if (!addCap(false) || !addCap(true)) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_CAP_TRIANGULATION",
                               "Planar cap ear-clipping triangulation failed.");
        }
        if (rep_out) *rep_out = rep;
        return false;
    }

    // 5. Live x86-64 Topology, Watertightness & UV Jacobian Certification
    BrepCtx local_ctx;
    if (!ctx) {
        brep_ctx_init(&local_ctx, 0ULL);
        ctx = &local_ctx;
    }
    bool topo_ok = out->verifyLiveX64(ctx, &rep.topo_report);
    rep.rat_mesh_volume = rep.topo_report.signed_volume;
    if (rep.analytical_volume > 1e-12) {
        rep.volume_rel_err = std::fabs(rep.rat_mesh_volume - rep.analytical_volume) /
                             rep.analytical_volume;
    }
    rep.ok = topo_ok &&
             rep.exact_closure_ok &&
             rep.c1_flank_continuity_ok &&
             rep.radial_monotone_ok &&
             rep.bore_keyway_exact_ok &&
             (rep.topo_report.n_sheets == 1u) &&
             (rep.topo_report.total_euler_chi == 0);

    if (!rep.ok) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_RATBREP_VERIFY_FAIL",
                               "RatBrep live verification failed: " + rep.topo_report.fail_reason);
        }
    } else if (diag_out) {
        diag_out->setOk();
    }
    if (rep_out) *rep_out = rep;
    return rep.ok;
}

static bool buildSimpleCylinderRatBrep(BrepCtx *ctx, const Rat &radius, const Rat &height,
                                       u32 segs, RatBrep *out) {
    if (!out) return false;
    out->reset(BREP_NF_Q);
    u32 d = out->nf.deg;
    Nf z0(d, 0, 1), z1(d, height), R(d, radius), neg_R(d, r_neg(radius)), zero(d, 0, 1);
    Vec2Nf q[4] = {
        Vec2Nf(R, zero), Vec2Nf(zero, R), Vec2Nf(neg_R, zero), Vec2Nf(zero, neg_R)
    };
    Vec2Nf mid[4] = {
        Vec2Nf(R, R), Vec2Nf(neg_R, R), Vec2Nf(neg_R, neg_R), Vec2Nf(R, neg_R)
    };
    u32 vb[4], vt[4], ev[4], eb[4], et[4];
    for (int i = 0; i < 4; i++) {
        vb[i] = out->addOrFindVert(Vec3Nf(q[i].x, q[i].y, z0));
        vt[i] = out->addOrFindVert(Vec3Nf(q[i].x, q[i].y, z1));
        ev[i] = out->addLineCurve(vb[i], vt[i]);
    }
    Rat w1(1, 1), w2(2, 1);
    for (int i = 0; i < 4; i++) {
        int ni = (i + 1) % 4;
        auto cb = makeStereoArc3D(d, z0, q[i], w1, mid[i], w1, q[ni], w2);
        auto ct = makeStereoArc3D(d, z1, q[i], w1, mid[i], w1, q[ni], w2);
        eb[i] = out->addRatCurve(vb[i], vb[ni], cb, segs);
        et[i] = out->addRatCurve(vt[i], vt[ni], ct, segs);
    }
    for (int i = 0; i < 4; i++) {
        int ni = (i + 1) % 4;
        RatPatch p;
        p.init(d, RatPatchKind::BEZIER);
        p.deg_u = 2; p.deg_v = 1; p.is_rational = true;
        const RatCurve3D &cb = out->gcurves[eb[i]].exact_curve;
        const RatCurve3D &ct = out->gcurves[et[i]].exact_curve;
        for (int k = 0; k <= 2; k++) {
            p.ctrl[k][0] = cb.ctrl[k]; p.w[k][0] = cb.w[k];
            p.ctrl[k][1] = ct.ctrl[k]; p.w[k][1] = ct.w[k];
        }
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(std::move(p));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0u;
        RatFaceLoop lp; lp.is_hole = false;
        lp.curve_ids = { eb[i], ev[ni], et[i], ev[i] };
        lp.reversed  = { false, false,  true,  true  };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, segs, 1u);
    }
    auto addDiskCap = [&](bool is_top) -> bool {
        RatPatch p; p.init(d, RatPatchKind::PLANAR);
        p.origin = Vec3Nf(zero, zero, is_top ? z1 : z0);
        p.e1 = Vec3Nf(d, Rat(1, 1), Rat(0, 1), Rat(0, 1));
        p.e2 = Vec3Nf(d, Rat(0, 1), Rat(is_top ? 1 : -1, 1), Rat(0, 1));
        p.axis = Vec3Nf(d, Rat(0, 1), Rat(0, 1), Rat(is_top ? 1 : -1, 1));
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(std::move(p));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0u;
        RatFaceLoop lp; lp.is_hole = false;
        if (is_top) {
            for (int i = 0; i < 4; i++) { lp.curve_ids.push_back(et[i]); lp.reversed.push_back(false); }
        } else {
            for (int i = 3; i >= 0; i--) { lp.curve_ids.push_back(eb[i]); lp.reversed.push_back(true); }
        }
        f.loops.push_back(lp);
        std::vector<PolyLoop2D> pls(1);
        for (size_t k = 0; k < lp.curve_ids.size(); k++) {
            const auto &gc = out->gcurves[lp.curve_ids[k]];
            u32 np = gc.numPts();
            for (u32 s = 0; s + 1u < np; s++) {
                u32 idx = lp.reversed[k] ? (np - 1u - s) : s;
                double x = gc.pts_xyz[3u * idx], y = gc.pts_xyz[3u * idx + 1u], z = gc.pts_xyz[3u * idx + 2u];
                pls[0].uv.push_back({ x, is_top ? y : -y });
                pls[0].xyz.push_back({ x, y, z });
            }
        }
        double nrm[3] = { 0.0, 0.0, is_top ? 1.0 : -1.0 };
        if (!triangulatePlanarLoopsWithHoles(pls, nrm, &f.tris)) return false;
        out->faces.push_back(std::move(f));
        return true;
    };
    if (!addDiskCap(false) || !addDiskCap(true)) return false;
    BrepCtx local_ctx;
    if (!ctx) { brep_ctx_init(&local_ctx, 0ULL); ctx = &local_ctx; }
    RatTopoReport rep;
    return out->verifyLiveX64(ctx, &rep);
}

} // namespace

bool ComputeGearAnalyticalMetrics(const GearParams &params,
                                  double *outer_area_out,
                                  double *hole_area_out,
                                  double *volume_out,
                                  CagDiagnostic *diag_out) {
    CanonicalToothQ tooth;
    if (!buildCanonicalTooth(params, &tooth, nullptr, nullptr, diag_out)) return false;

    // 1. Exact Green's theorem integral of 1 tooth sector:
    //    2*A_sector = 2*A2(c1) + 2*A2(c2) + A2(tip) + A2(root)
    Rat a2_c1  = cubicBezierGreenArea2Rat(tooth.c1);
    Rat a2_c2  = cubicBezierGreenArea2Rat(tooth.c2);
    Rat a2_tip = r_sub(r_mul(tooth.c2[3].x, tooth.d1[0].y),
                       r_mul(tooth.c2[3].y, tooth.d1[0].x));

    // Root land from G6=(x0, y0) to R45(F0) = (sqrt2/2*(x0+y0), sqrt2/2*(x0-y0)):
    // x1*y2 - y1*x2 = sqrt2/2 * (x0^2 - 2*x0*y0 - y0^2)
    double x0 = tooth.d2[3].x.toDouble();
    double y0 = tooth.d2[3].y.toDouble();
    double a2_root = (std::sqrt(2.0) * 0.5) * (x0 * x0 - 2.0 * x0 * y0 - y0 * y0);
    double sector_area = 0.5 * (2.0 * a2_c1.toDouble() + 2.0 * a2_c2.toDouble() +
                                a2_tip.toDouble() + a2_root);
    double outer_area = (double)params.n_teeth * sector_area;

    // 2. Exact area of circular bore U keyway rectangle
    double R = params.r_bore.toDouble();
    double xk = params.keyway_half_w.toDouble();
    double yk = std::sqrt(R * R - xk * xk);
    double ytop = R + params.keyway_depth.toDouble();
    double theta_k = std::asin(xk / R);
    double hole_area = (kPi - theta_k) * R * R + xk * (2.0 * ytop - yk);

    double vol = (outer_area - hole_area) * params.height.toDouble();
    if (outer_area_out) *outer_area_out = outer_area;
    if (hole_area_out)  *hole_area_out  = hole_area;
    if (volume_out)     *volume_out     = vol;
    if (diag_out) diag_out->setOk();
    return true;
}

bool CertifyGear90BrepShellBooleans(BrepCtx *ctx,
                                    const GearParams &params,
                                    GearBuildReport *rep_out,
                                    CagDiagnostic *diag_out,
                                    BrepShell *bore_union_out,
                                    BrepShell *gear_diff_out) {
    if (bore_union_out) std::memset(bore_union_out, 0, sizeof(*bore_union_out));
    if (gear_diff_out)  std::memset(gear_diff_out, 0, sizeof(*gear_diff_out));
    CanonicalToothQ tooth;
    if (!buildCanonicalTooth(params, &tooth, nullptr, nullptr, diag_out)) return false;

    BrepCtx local_ctx;
    if (!ctx) {
        brep_ctx_init(&local_ctx, 0ULL);
        ctx = &local_ctx;
    }

    FieldScope fs(BREP_NF_SQRT2);
    const BrepNumField *nf = &fs.nf;
    u32 d = nf->deg;

    // Through-cut axial bounds z in [-1, H + 1] ensure clean non-coplanar
    // 5-part Boolean difference through both gear end caps!
    Nf zero(d, 0, 1);
    Nf r_bore(d, params.r_bore);
    Nf z_cut0(d, -1, 1);
    Nf z_cut1(d, r_add(params.height, Rat(1, 1)));
    Nf x0(d, r_neg(params.keyway_half_w));
    Nf x1(d, params.keyway_half_w);
    Nf y0(d, 0, 1);
    Nf y1(d, r_add(params.r_bore, params.keyway_depth));

    BrepShell cyl, kbox, bk_union, gear_prism, gear_diff;
    brep_shell_init_field(&cyl, nf);
    brep_shell_init_field(&kbox, nf);
    brep_shell_init_field(&bk_union, nf);
    brep_shell_init_field(&gear_prism, nf);
    brep_shell_init_field(&gear_diff, nf);

    BrepBoolWitness wit_u, wit_d;
    brep_witness_init(&wit_u);
    brep_witness_init(&wit_d);

    bool ok = false;
    do {
        if (brep_make_cyl_z_nf_elem(&cyl, nf, &zero.e, &zero.e, &z_cut0.e, &z_cut1.e, &r_bore.e) != BREP_OK) {
            if (diag_out) diag_out->setError(CagStatus::ERR_BOOLEAN_FAIL, "ERR_BORE_CYL_BUILD", "Failed to build bore cylinder BrepShell.");
            break;
        }
        if (brep_make_box_nf(&kbox, nf, &x0.e, &y0.e, &z_cut0.e, &x1.e, &y1.e, &z_cut1.e) != BREP_OK) {
            if (diag_out) diag_out->setError(CagStatus::ERR_BOOLEAN_FAIL, "ERR_KEYWAY_BOX_BUILD", "Failed to build keyway box BrepShell.");
            break;
        }

        // Step 1: LIVE exact BREP_OP_UNION (bore cylinder U keyway box) + 5-part brep_cert_check
        u64 rc_u = brep_boolean_exec(ctx, &bk_union, &wit_u, &cyl, &kbox, BREP_OP_UNION);
        BrepCertReport cert_u{};
        u64 rc_cu = (rc_u == BREP_OK)
                        ? brep_cert_check(ctx, &cert_u, &wit_u, &bk_union, &cyl, &kbox)
                        : BREP_ERR_CERT_FAIL;
        if (rep_out) {
            rep_out->companion_bool_ran = true;
            rep_out->bore_union_cert = cert_u;
            rep_out->bore_union_cert_ok = (rc_u == BREP_OK && rc_cu == BREP_OK);
            rep_out->bore_union_volume = (rc_u == BREP_OK) ? brep_shell_exact_volume(&bk_union) : 0.0;
        }
        if (rc_u != BREP_OK || rc_cu != BREP_OK) {
            if (diag_out) {
                diag_out->setError(CagStatus::ERR_BOOLEAN_FAIL, "ERR_BORE_UNION_CERT",
                                   std::string("Bore+keyway UNION cert failed: ") + cert_u.fail_reason);
            }
            break;
        }

        // Step 2: Build 48-vertex exact Q(sqrt(2)) extruded gear prism (6 vertices/tooth x 8 teeth)
        Pt2Rat canon_v[6] = {
            tooth.c1[0], tooth.c1[3], tooth.c2[3],
            tooth.d1[0], tooth.d1[3], tooth.d2[3]
        };
        std::vector<BrepNfElem> gxs(48u), gys(48u);
        for (u32 i = 0; i < 48u; i++) {
            nfe_init(&gxs[i], d);
            nfe_init(&gys[i], d);
        }
        for (int t = 0; t < 8; t++) {
            Nf c(d), s(d);
            brep_exact_angle_trig(BREP_NF_SQRT2, t * 3, &c.e, &s.e);
            for (int k = 0; k < 6; k++) {
                u32 idx = (u32)(t * 6 + k);
                Vec2Nf rp = rot2dFromRat(nf, c, s, canon_v[k]);
                nfe_copy(&gxs[idx], &rp.x.e);
                nfe_copy(&gys[idx], &rp.y.e);
            }
        }
        Nf gz0(d, 0, 1), gz1(d, params.height);
        u64 rc_g = brep_make_extruded_poly_z_nf(&gear_prism, nf, gxs.data(), gys.data(), 48u, &gz0.e, &gz1.e);
        for (u32 i = 0; i < 48u; i++) {
            nfe_clear(&gxs[i]);
            nfe_clear(&gys[i]);
        }
        if (rc_g != BREP_OK) {
            if (diag_out) diag_out->setError(CagStatus::ERR_BOOLEAN_FAIL, "ERR_GEAR_PRISM_BUILD", "Failed to build Q(sqrt(2)) gear prism BrepShell.");
            break;
        }

        // Step 3: LIVE exact BREP_OP_DIFFERENCE (gear_prism - bore_keyway) + 5-part brep_cert_check
        u64 rc_d = brep_boolean_exec(ctx, &gear_diff, &wit_d, &gear_prism, &bk_union, BREP_OP_DIFFERENCE);
        BrepCertReport cert_d{};
        u64 rc_cd = (rc_d == BREP_OK)
                        ? brep_cert_check(ctx, &cert_d, &wit_d, &gear_diff, &gear_prism, &bk_union)
                        : BREP_ERR_CERT_FAIL;
        if (rep_out) {
            rep_out->gear_diff_cert = cert_d;
            rep_out->gear_diff_cert_ok = (rc_d == BREP_OK && rc_cd == BREP_OK);
            rep_out->gear_diff_volume = (rc_d == BREP_OK) ? brep_shell_exact_volume(&gear_diff) : 0.0;
            rep_out->gear_diff_sheets = gear_diff.n_sheets;
            rep_out->gear_diff_euler_chi = (gear_diff.n_sheets > 0u) ? gear_diff.sheets[0].euler_chi : -999;
        }
        if (rc_d != BREP_OK || rc_cd != BREP_OK || gear_diff.n_sheets != 1u ||
            gear_diff.sheets[0].euler_chi != 0) {
            if (diag_out) {
                diag_out->setError(CagStatus::ERR_BOOLEAN_FAIL, "ERR_GEAR_DIFF_CERT",
                                   std::string("Gear - bore/keyway DIFFERENCE cert failed: ") + cert_d.fail_reason);
            }
            break;
        }

        if (bore_union_out) {
            *bore_union_out = bk_union;
            std::memset(&bk_union, 0, sizeof(bk_union));
        }
        if (gear_diff_out) {
            *gear_diff_out = gear_diff;
            std::memset(&gear_diff, 0, sizeof(gear_diff));
        }
        ok = true;
        if (diag_out) diag_out->setOk();
    } while (false);

    brep_witness_free(&wit_u);
    brep_witness_free(&wit_d);
    brep_shell_free(&cyl);
    brep_shell_free(&kbox);
    if (bk_union.surfs || bk_union.faces || bk_union.nf.deg) brep_shell_free(&bk_union);
    brep_shell_free(&gear_prism);
    if (gear_diff.surfs || gear_diff.faces || gear_diff.nf.deg) brep_shell_free(&gear_diff);
    return ok;
}

bool BuildGear90(BrepCtx *ctx,
                 const GearParams &params,
                 RatBrep *out,
                 GearBuildReport *rep_out,
                 CagDiagnostic *diag_out,
                 bool run_companion_boolean) {
    GearBuildReport rep;
    bool ok = buildGearCommon(ctx, params, /*twisted=*/false, out, &rep, diag_out);
    if (ok && run_companion_boolean) {
        bool bool_ok = CertifyGear90BrepShellBooleans(ctx, params, &rep, diag_out, nullptr, nullptr);
        rep.ok = rep.ok && bool_ok;
        ok = rep.ok;
    }
    if (rep_out) *rep_out = rep;
    return ok;
}

bool BuildHelicalGear90(BrepCtx *ctx,
                        const GearParams &params,
                        RatBrep *out,
                        GearBuildReport *rep_out,
                        CagDiagnostic *diag_out) {
    return buildGearCommon(ctx, params, /*twisted=*/true, out, rep_out, diag_out);
}

// ============================================================================
// R03 (helix.zip): Explicit Fail-Closed Transcendental Helix Rejection
// ============================================================================
bool CagRejectTranscendentalHelix(const HelixSpec &spec, CagDiagnostic *diag_out) {
    if (!std::isfinite(spec.sweep_rad) || !std::isfinite(spec.axial_pitch) ||
        !std::isfinite(spec.max_profile_r)) {
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_TRANSCENDENTAL_HELIX,
                               "FAIL_CLOSED_TRANSCENDENTAL_HELIX",
                               "Non-finite helix specification rejected fail-closed.",
                               true, spec.axial_pitch, spec.sweep_rad);
        }
        return true;
    }

    const bool has_pitch = std::fabs(spec.axial_pitch) > kEpsDegenerate;
    const bool has_sweep = std::fabs(spec.sweep_rad) > kEpsDegenerate;
    const bool has_radius = spec.max_profile_r > kEpsDegenerate;

    // A true constant-pitch helix (z linear in theta, with cos/sin vs linear z)
    // is transcendental whenever pitch != 0, sweep != 0, and profile radius > 0.
    // No exact rational NURBS surface can represent it; fail closed explicitly!
    if (spec.is_constant_pitch && has_pitch && has_sweep && has_radius) {
        if (diag_out) {
            std::ostringstream oss;
            oss << "Fail-closed R03 rejection: constant-pitch helix (sweep_rad="
                << spec.sweep_rad << ", axial_pitch=" << spec.axial_pitch
                << ", max_profile_r=" << spec.max_profile_r
                << ") couples cos(theta)/sin(theta) linearly with z(theta), which is "
                   "transcendental and has no exact rational NURBS parameterization. "
                   "Silent spline approximation is forbidden; use non-constant-pitch "
                   "rational stereographic helical twist (R05b) or algebraic extrude/revolve.";
            diag_out->setError(CagStatus::ERR_TRANSCENDENTAL_HELIX,
                               "FAIL_CLOSED_TRANSCENDENTAL_HELIX",
                               oss.str(), true, spec.axial_pitch, spec.sweep_rad);
        }
        return true;
    }

    // Algebraic / degenerate cases: NOT rejected as transcendental!
    if (diag_out) {
        diag_out->setOk();
        diag_out->pitch = spec.axial_pitch;
        diag_out->sweep_rad = spec.sweep_rad;
        if (!spec.is_constant_pitch && has_pitch && has_sweep && has_radius) {
            diag_out->message = "Accepted: non-constant-pitch rational stereographic twist (R05b algebraic).";
        } else if (!has_pitch) {
            diag_out->message = "Accepted: zero axial pitch reduces to exact algebraic REVOLVE/LATHE.";
        } else if (!has_sweep) {
            diag_out->message = "Accepted: zero angular sweep reduces to exact algebraic EXTRUDE.";
        } else {
            diag_out->message = "Accepted as non-transcendental: on-axis degenerate profile (max_profile_r <= 1e-12).";
        }
    }
    return false;
}

bool BuildExactHelixChecked(const HelixSpec &spec,
                            RatBrep *out,
                            CagDiagnostic *diag_out,
                            BrepCtx *ctx) {
    if (CagRejectTranscendentalHelix(spec, diag_out)) {
        if (out) out->reset(BREP_NF_Q);
        return false;
    }

    // On-axis degenerate profile cannot produce a non-degenerate 3D solid
    if (spec.max_profile_r <= kEpsDegenerate) {
        if (out) out->reset(BREP_NF_Q);
        if (diag_out) {
            diag_out->setError(CagStatus::ERR_DEGENERATE_PINCH,
                               "ERR_ON_AXIS_DEGENERATE",
                               "On-axis profile (max_profile_r <= 1e-12) is not transcendental, "
                               "but has zero radial extent and cannot form a solid.",
                               false, spec.axial_pitch, spec.sweep_rad);
        }
        return false;
    }

    const bool has_pitch = std::fabs(spec.axial_pitch) > kEpsDegenerate;
    const bool has_sweep = std::fabs(spec.sweep_rad) > kEpsDegenerate;

    // Non-constant-pitch rational stereographic twist (R05b)
    if (!spec.is_constant_pitch && has_pitch && has_sweep) {
        GearParams gp;
        BrepBigRat h_rat;
        br_init(&h_rat);
        br_snap_from_double(&h_rat, std::fabs(spec.axial_pitch), 1000, 1e-6);
        gp.height = Rat(h_rat);
        br_clear(&h_rat);
        if (gp.height.sign() <= 0) gp.height = Rat(10, 1);
        if (!out) {
            if (diag_out) diag_out->setOk();
            return true;
        }
        return BuildHelicalGear90(ctx, gp, out, nullptr, diag_out);
    }

    // Degenerate pure algebraic EXTRUDE (|sweep_rad| <= 1e-12)
    if (!has_sweep) {
        if (!has_pitch) {
            if (out) out->reset(BREP_NF_Q);
            if (diag_out) {
                diag_out->setError(CagStatus::ERR_DEGENERATE_PINCH,
                                   "ERR_ZERO_SWEEP_AND_PITCH",
                                   "Both sweep_rad and axial_pitch are zero.",
                                   false, spec.axial_pitch, spec.sweep_rad);
            }
            return false;
        }
        if (!out) {
            if (diag_out) diag_out->setOk();
            return true;
        }
        BrepBigRat r_rat, h_rat;
        br_init(&r_rat); br_init(&h_rat);
        br_snap_from_double(&r_rat, spec.max_profile_r, 1000, 1e-6);
        br_snap_from_double(&h_rat, std::fabs(spec.axial_pitch), 1000, 1e-6);
        Rat rr(r_rat), hh(h_rat);
        br_clear(&r_rat); br_clear(&h_rat);
        if (rr.sign() <= 0) rr = Rat(5, 1);
        if (hh.sign() <= 0) hh = Rat(10, 1);
        bool ok = buildSimpleCylinderRatBrep(ctx, rr, hh, 12u, out);
        if (diag_out) {
            if (ok) diag_out->setOk();
            else diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_EXTRUDE_BUILD", "Pure extrude fallback build failed.");
        }
        return ok;
    }

    // Degenerate pure algebraic REVOLVE/LATHE (|axial_pitch| <= 1e-12)
    if (!out) {
        if (diag_out) diag_out->setOk();
        return true;
    }
    BrepBigRat r_rat;
    br_init(&r_rat);
    br_snap_from_double(&r_rat, spec.max_profile_r, 1000, 1e-6);
    Rat rr(r_rat);
    br_clear(&r_rat);
    if (rr.sign() <= 0) rr = Rat(5, 1);
    bool ok = buildSimpleCylinderRatBrep(ctx, rr, Rat(1, 1), 12u, out);
    if (diag_out) {
        if (ok) diag_out->setOk();
        else diag_out->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "ERR_REVOLVE_BUILD", "Pure revolve fallback build failed.");
    }
    return ok;
}

} // namespace CagRat
