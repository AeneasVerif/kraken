// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// Internal exact rational, number-field, and raw BrepShell construction helpers.

#ifndef SOLVESPACE_CAG_SKETCH_INTERNAL_H
#define SOLVESPACE_CAG_SKETCH_INTERNAL_H

#include "cag_sketch_builders.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <utility>
#include <vector>

namespace SolveSpace {
namespace cag_detail {

// ---- Small RAII wrappers around BrepBigRat & BrepNfElem ----
struct Rat {
    BrepBigRat r;
    Rat() { br_init(&r); }
    explicit Rat(i64 n, i64 d = 1) { br_init(&r); br_set_i64(&r, n, d); }
    Rat(const BrepBigRat &src) { br_init(&r); br_copy(&r, &src); }
    Rat(const Rat &o) { br_init(&r); br_copy(&r, &o.r); }
    Rat(Rat &&o) noexcept { br_init(&r); br_copy(&r, &o.r); }
    Rat &operator=(const Rat &o) { if (this != &o) br_copy(&r, &o.r); return *this; }
    Rat &operator=(Rat &&o) noexcept { if (this != &o) br_copy(&r, &o.r); return *this; }
    ~Rat() { br_clear(&r); }
    double toDouble() const { return br_to_double(&r); }
    bool isZero() const { return br_is_zero(&r); }
    int sign() const { return r.num.sign; }
};

inline Rat r_add(const Rat &a, const Rat &b) { Rat o; br_add(&o.r, &a.r, &b.r); return o; }
inline Rat r_sub(const Rat &a, const Rat &b) { Rat o; br_sub(&o.r, &a.r, &b.r); return o; }
inline Rat r_mul(const Rat &a, const Rat &b) { Rat o; br_mul(&o.r, &a.r, &b.r); return o; }
inline Rat r_div(const Rat &a, const Rat &b) { Rat o; br_div(&o.r, &a.r, &b.r); return o; }
inline Rat r_neg(const Rat &a) { Rat o; Rat z(0); br_sub(&o.r, &z.r, &a.r); return o; }
inline Rat r_abs(const Rat &a) { return (a.sign() < 0) ? r_neg(a) : a; }
inline int r_cmp(const Rat &a, const Rat &b) { return br_cmp(&a.r, &b.r); }
inline Rat r_snap(double x, const CagSnapConfig &cfg) { Rat o; CagSnapDoubleToRat(&o.r, x, cfg); return o; }

inline u32 nf_deg(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1u;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3) return 2u;
    return 4u;
}

struct Nf {
    BrepNfElem e;
    explicit Nf(u32 d = 1) { nfe_init(&e, d); }
    Nf(u32 d, i64 n, i64 den = 1) { nfe_init(&e, d); nfe_set_i64(&e, d, n, den); }
    Nf(u32 d, const Rat &q) { nfe_init(&e, d); nfe_set_rat(&e, d, &q.r); }
    Nf(const BrepNfElem &src) { nfe_init(&e, src.deg ? src.deg : 1u); nfe_copy(&e, &src); }
    Nf(const Nf &o) { nfe_init(&e, o.e.deg ? o.e.deg : 1u); nfe_copy(&e, &o.e); }
    Nf(Nf &&o) noexcept { nfe_init(&e, o.e.deg ? o.e.deg : 1u); nfe_copy(&e, &o.e); }
    Nf &operator=(const Nf &o) {
        if (this != &o) {
            nfe_clear(&e);
            nfe_init(&e, o.e.deg ? o.e.deg : 1u);
            nfe_copy(&e, &o.e);
        }
        return *this;
    }
    ~Nf() { nfe_clear(&e); }
};

inline Nf nf_add(const BrepNumField *nf, const Nf &a, const Nf &b) { Nf o(nf->deg); nfe_add(&o.e, nf, &a.e, &b.e); return o; }
inline Nf nf_sub(const BrepNumField *nf, const Nf &a, const Nf &b) { Nf o(nf->deg); nfe_sub(&o.e, nf, &a.e, &b.e); return o; }
inline Nf nf_mul(const BrepNumField *nf, const Nf &a, const Nf &b) { Nf o(nf->deg); nfe_mul(&o.e, nf, &a.e, &b.e); return o; }
inline Nf nf_div(const BrepNumField *nf, const Nf &a, const Nf &b) { Nf o(nf->deg); nfe_div(&o.e, nf, &a.e, &b.e); return o; }
inline Nf nf_neg(const Nf &a) { Nf o(a.e.deg); nfe_neg(&o.e, &a.e); return o; }
inline i32 nf_sgn(const BrepNumField *nf, const Nf &a) { return nfe_sgn(nf, &a.e); }
inline bool nf_is_zero(const Nf &a) { return nfe_is_zero(&a.e); }
inline Nf nf_embed(BrepNfKind dst_k, const Nf &a, BrepNfKind src_k) {
    Nf o(nf_deg(dst_k));
    nfe_embed(&o.e, dst_k, &a.e, src_k);
    return o;
}

struct Vec3Nf {
    Nf x, y, z;
    explicit Vec3Nf(u32 d = 1) : x(d), y(d), z(d) {}
    Vec3Nf(const Nf &ax, const Nf &ay, const Nf &az) : x(ax), y(ay), z(az) {}
    Vec3Nf(u32 d, const Rat &ax, const Rat &ay, const Rat &az) : x(d, ax), y(d, ay), z(d, az) {}
};

inline Vec3Nf v3_add(const BrepNumField *nf, const Vec3Nf &a, const Vec3Nf &b) {
    return Vec3Nf(nf_add(nf, a.x, b.x), nf_add(nf, a.y, b.y), nf_add(nf, a.z, b.z));
}
inline Vec3Nf v3_sub(const BrepNumField *nf, const Vec3Nf &a, const Vec3Nf &b) {
    return Vec3Nf(nf_sub(nf, a.x, b.x), nf_sub(nf, a.y, b.y), nf_sub(nf, a.z, b.z));
}
inline Vec3Nf v3_scale(const BrepNumField *nf, const Vec3Nf &a, const Nf &s) {
    return Vec3Nf(nf_mul(nf, a.x, s), nf_mul(nf, a.y, s), nf_mul(nf, a.z, s));
}
inline void v3_write(BrepVec3Nf *dst, const Vec3Nf &src) {
    nfe_copy(&dst->x, &src.x.e);
    nfe_copy(&dst->y, &src.y.e);
    nfe_copy(&dst->z, &src.z.e);
}

// ---- Exact Continued-Fraction Bounded-Denominator Snap ----
inline void snap_double_to_rat_impl(BrepBigRat *out, double x, const CagSnapConfig &cfg) {
    if (!std::isfinite(x)) { br_set_i64(out, 0, 1); return; }
    if (cfg.coord_tol <= 0.0 || std::fabs(x) > 1e14) {
        br_set_double_exact(out, x);
        return;
    }
    if (std::fabs(x) <= cfg.coord_tol) { br_set_i64(out, 0, 1); return; }
    bool neg = (x < 0.0);
    double ax = std::fabs(x);
    i64 nearest = (i64)std::llround(ax);
    if (std::fabs(ax - (double)nearest) <= cfg.coord_tol) {
        br_set_i64(out, neg ? -nearest : nearest, 1);
        return;
    }
    i64 max_den = (cfg.max_den >= 1) ? cfg.max_den : 1000000LL;
    __int128 p_prev = 0, q_prev = 1;
    __int128 p_cur = 1, q_cur = 0;
    double rem = ax;
    __int128 best_p = nearest, best_q = 1;
    double best_err = std::fabs(ax - (double)nearest);

    for (int iter = 0; iter < 64; iter++) {
        double fl = std::floor(rem);
        if (fl > 1e15) break;
        __int128 a = (__int128)(i64)fl;
        __int128 q_next = a * q_cur + q_prev;
        if (q_next > (__int128)max_den) {
            if (q_cur > 0) {
                __int128 k = ((__int128)max_den - q_prev) / q_cur;
                if (k >= 1) {
                    __int128 sp = k * p_cur + p_prev;
                    __int128 sq = k * q_cur + q_prev;
                    double err = std::fabs((double)sp / (double)sq - ax);
                    if (err < best_err) { best_p = sp; best_q = sq; best_err = err; }
                }
            }
            break;
        }
        __int128 p_next = a * p_cur + p_prev;
        if (p_next > ((__int128)1 << 62)) break;
        double err = std::fabs((double)p_next / (double)q_next - ax);
        if (err < best_err) { best_p = p_next; best_q = q_next; best_err = err; }
        p_prev = p_cur; q_prev = q_cur;
        p_cur = p_next; q_cur = q_next;
        if (err <= cfg.coord_tol) break;
        double frac = rem - fl;
        if (frac <= 1e-15) break;
        rem = 1.0 / frac;
    }
    i64 pn = (i64)best_p;
    i64 qn = (i64)best_q;
    br_set_i64(out, neg ? -pn : pn, qn);
}

// ---- Exact Angle -> (cos, sin) and Half-Angle Tangent u = tan(phi/2) ----
// For phi in [0, pi/2], returns field kind and exact u = tan(phi/2) in [0, 1].
// Exact for 0, 30, 45, 60, 90 deg in Q / Q(sqrt2) / Q(sqrt3); Cayley rational otherwise.
inline BrepNfKind snap_quad_half_tan(double phi_rad, Nf *u_out, const CagSnapConfig &cfg) {
    if (phi_rad < 0.0) phi_rad = 0.0;
    if (phi_rad > 0.5 * PI) phi_rad = 0.5 * PI;
    double deg = phi_rad * (180.0 / PI);
    double atol_deg = cfg.angle_tol * (180.0 / PI);
    if (std::fabs(deg - 0.0) <= atol_deg) {
        *u_out = Nf(1, 0, 1);
        return BREP_NF_Q;
    }
    if (std::fabs(deg - 90.0) <= atol_deg) {
        *u_out = Nf(1, 1, 1);
        return BREP_NF_Q;
    }
    if (std::fabs(deg - 45.0) <= atol_deg) {
        // tan(22.5 deg) = sqrt(2) - 1
        BrepNumField nf; nf_init_field(&nf, BREP_NF_SQRT2);
        Nf s2(2), one(2, 1, 1);
        nfe_set_sqrt2(&s2.e, BREP_NF_SQRT2);
        *u_out = nf_sub(&nf, s2, one);
        nf_clear_field(&nf);
        return BREP_NF_SQRT2;
    }
    if (std::fabs(deg - 30.0) <= atol_deg) {
        // tan(15 deg) = 2 - sqrt(3)
        BrepNumField nf; nf_init_field(&nf, BREP_NF_SQRT3);
        Nf s3(2), two(2, 2, 1);
        nfe_set_sqrt3(&s3.e, BREP_NF_SQRT3);
        *u_out = nf_sub(&nf, two, s3);
        nf_clear_field(&nf);
        return BREP_NF_SQRT3;
    }
    if (std::fabs(deg - 60.0) <= atol_deg) {
        // tan(30 deg) = sqrt(3) / 3
        BrepNumField nf; nf_init_field(&nf, BREP_NF_SQRT3);
        Nf s3(2), three(2, 3, 1);
        nfe_set_sqrt3(&s3.e, BREP_NF_SQRT3);
        *u_out = nf_div(&nf, s3, three);
        nf_clear_field(&nf);
        return BREP_NF_SQRT3;
    }
    Rat t = r_snap(std::tan(0.5 * phi_rad), cfg);
    Rat zero(0), one(1);
    if (r_cmp(t, zero) < 0) t = zero;
    if (r_cmp(t, one) > 0) t = one;
    *u_out = Nf(1, t);
    return BREP_NF_Q;
}

inline BrepNfKind snap_angle_trig_impl(double angle_rad, BrepNfElem *cos_out, BrepNfElem *sin_out,
                                       const CagSnapConfig &cfg) {
    // Reduce angle modulo 2*PI to [0, 2*PI)
    double a = std::fmod(angle_rad, 2.0 * PI);
    if (a < 0.0) a += 2.0 * PI;
    double step15 = PI / 12.0;
    double k_flt = std::round(a / step15);
    if (std::fabs(a - k_flt * step15) <= cfg.angle_tol) {
        i32 k = ((i32)k_flt % 24 + 24) % 24;
        BrepNfKind fk = BREP_NF_SQRT2_SQRT3;
        if (k % 6 == 0)      fk = BREP_NF_Q;
        else if (k % 3 == 0) fk = BREP_NF_SQRT2;
        else if (k % 2 == 0) fk = BREP_NF_SQRT3;
        u32 d = nf_deg(fk);
        nfe_clear(cos_out); nfe_init(cos_out, d);
        nfe_clear(sin_out); nfe_init(sin_out, d);
        brep_exact_angle_trig(fk, k, cos_out, sin_out);
        return fk;
    }
    // Quadrant reduction so Cayley parameter |t| <= tan(pi/8) < 0.42 (zero tan(pi/2) blowup!)
    int quad = (int)std::floor((a + 0.25 * PI) / (0.5 * PI)) & 3;
    double rem = a - (double)quad * (0.5 * PI);
    if (rem > PI) rem -= 2.0 * PI;
    Rat t = r_snap(std::tan(0.5 * rem), cfg);
    Nf c0(1), s0(1);
    brep_cayley_angle_trig(BREP_NF_Q, &t.r, &c0.e, &s0.e);
    nfe_clear(cos_out); nfe_init(cos_out, 1);
    nfe_clear(sin_out); nfe_init(sin_out, 1);
    if (quad == 0)      { nfe_copy(cos_out, &c0.e); nfe_copy(sin_out, &s0.e); }
    else if (quad == 1) { nfe_neg(cos_out, &s0.e);  nfe_copy(sin_out, &c0.e); }
    else if (quad == 2) { nfe_neg(cos_out, &c0.e);  nfe_neg(sin_out, &s0.e);  }
    else                { nfe_copy(cos_out, &s0.e); nfe_neg(sin_out, &c0.e);  }
    return BREP_NF_Q;
}

// ---- Exact SO(3) Orthogonal Matrix from Orthonormal Double Frame (U, V, N) or Quaternion ----
// Always satisfies R^T * R == I and det(R) == +1 IDENTICALLY in Q(theta)!
inline BrepNfKind exact_rot_from_quat(Quaternion q, BrepNfElem rot[3][3], const CagSnapConfig &cfg) {
    double mag = std::sqrt(q.w*q.w + q.vx*q.vx + q.vy*q.vy + q.vz*q.vz);
    if (mag < 1e-15) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                nfe_clear(&rot[i][j]); nfe_init(&rot[i][j], 1);
                nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
            }
        return BREP_NF_Q;
    }
    q.w /= mag; q.vx /= mag; q.vy /= mag; q.vz /= mag;
    if (q.w < 0.0) { q.w = -q.w; q.vx = -q.vx; q.vy = -q.vy; q.vz = -q.vz; }

    // Fast path: identity or pure coordinate-axis rotation by multiple of 15 deg
    double vmag = std::sqrt(q.vx*q.vx + q.vy*q.vy + q.vz*q.vz);
    if (vmag <= cfg.angle_tol) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                nfe_clear(&rot[i][j]); nfe_init(&rot[i][j], 1);
                nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
            }
        return BREP_NF_Q;
    }
    double ax[3] = { q.vx / vmag, q.vy / vmag, q.vz / vmag };
    double ang = 2.0 * std::atan2(vmag, q.w);
    for (int axis_idx = 0; axis_idx < 3; axis_idx++) {
        if (std::fabs(std::fabs(ax[axis_idx]) - 1.0) <= cfg.angle_tol) {
            double signed_ang = (ax[axis_idx] >= 0.0) ? ang : -ang;
            BrepNfElem ca, sa; nfe_init(&ca, 1); nfe_init(&sa, 1);
            BrepNfKind fk = snap_angle_trig_impl(signed_ang, &ca, &sa, cfg);
            u32 d = nf_deg(fk);
            BrepNfElem nsa; nfe_init(&nsa, d); nfe_neg(&nsa, &sa);
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    nfe_clear(&rot[i][j]); nfe_init(&rot[i][j], d);
                    nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
                }
            if (axis_idx == 0) {
                nfe_copy(&rot[1][1], &ca);  nfe_copy(&rot[1][2], &nsa);
                nfe_copy(&rot[2][1], &sa);  nfe_copy(&rot[2][2], &ca);
            } else if (axis_idx == 1) {
                nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][2], &sa);
                nfe_copy(&rot[2][0], &nsa); nfe_copy(&rot[2][2], &ca);
            } else {
                nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][1], &nsa);
                nfe_copy(&rot[1][0], &sa);  nfe_copy(&rot[1][1], &ca);
            }
            nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
            return fk;
        }
    }

    // General 3D rotation: snap quaternion (w, x, y, z) to Q^4 and build exact rational SO(3)!
    Rat pw = r_snap(q.w, cfg), px = r_snap(q.vx, cfg), py = r_snap(q.vy, cfg), pz = r_snap(q.vz, cfg);
    Rat w2 = r_mul(pw, pw), x2 = r_mul(px, px), y2 = r_mul(py, py), z2 = r_mul(pz, pz);
    Rat norm2 = r_add(r_add(w2, x2), r_add(y2, z2));
    if (norm2.isZero()) {
        pw = Rat(1); norm2 = Rat(1); w2 = Rat(1);
    }
    Rat two(2);
    Rat xy = r_mul(two, r_mul(px, py)), xz = r_mul(two, r_mul(px, pz)), yz = r_mul(two, r_mul(py, pz));
    Rat wx = r_mul(two, r_mul(pw, px)), wy = r_mul(two, r_mul(pw, py)), wz = r_mul(two, r_mul(pw, pz));
    Rat M[3][3] = {
        { r_div(r_sub(r_add(w2, x2), r_add(y2, z2)), norm2), r_div(r_sub(xy, wz), norm2), r_div(r_add(xz, wy), norm2) },
        { r_div(r_add(xy, wz), norm2), r_div(r_sub(r_add(w2, y2), r_add(x2, z2)), norm2), r_div(r_sub(yz, wx), norm2) },
        { r_div(r_sub(xz, wy), norm2), r_div(r_add(yz, wx), norm2), r_div(r_sub(r_add(w2, z2), r_add(x2, y2)), norm2) }
    };
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_clear(&rot[i][j]); nfe_init(&rot[i][j], 1);
            nfe_set_rat(&rot[i][j], 1, &M[i][j].r);
        }
    return BREP_NF_Q;
}

inline BrepNfKind exact_rot_from_frame(Vector U, Vector V, Vector N, BrepNfElem rot[3][3],
                                       const CagSnapConfig &cfg) {
    U = U.WithMagnitude(1.0);
    N = N.WithMagnitude(1.0);
    V = N.Cross(U).WithMagnitude(1.0);
    U = V.Cross(N).WithMagnitude(1.0);
    // Check exact signed axis-aligned permutation fast path (zero rational bloat!)
    auto is_axis = [&](const Vector &v, int *idx, int *sgn) -> bool {
        double c[3] = { v.x, v.y, v.z };
        int hit = -1, s = 0;
        for (int i = 0; i < 3; i++) {
            if (std::fabs(std::fabs(c[i]) - 1.0) <= cfg.angle_tol) {
                if (hit >= 0) return false;
                hit = i; s = (c[i] > 0.0) ? 1 : -1;
            } else if (std::fabs(c[i]) > cfg.angle_tol) {
                return false;
            }
        }
        if (hit < 0) return false;
        *idx = hit; *sgn = s;
        return true;
    };
    int iu, su, iv, sv, in, sn;
    if (is_axis(U, &iu, &su) && is_axis(V, &iv, &sv) && is_axis(N, &in, &sn) &&
        iu != iv && iv != in && iu != in) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                nfe_clear(&rot[i][j]); nfe_init(&rot[i][j], 1);
                nfe_set_i64(&rot[i][j], 1, 0, 1);
            }
        nfe_set_i64(&rot[iu][0], 1, su, 1);
        nfe_set_i64(&rot[iv][1], 1, sv, 1);
        nfe_set_i64(&rot[in][2], 1, sn, 1);
        return BREP_NF_Q;
    }
    // Convert orthonormal matrix [U V N] -> Quaternion -> exact SO(3)
    Quaternion q = Quaternion::From(U, V);
    return exact_rot_from_quat(q, rot, cfg);
}

// ---- Low-Level C-Heap Raw BrepShell Builder Helpers (100% compatible with brep_shell_free!) ----
inline BrepSurf *raw_add_surf(BrepShell *sh, u32 *sid_out = nullptr) {
    if (sh->n_surfs == sh->cap_surfs) {
        u32 nc = sh->cap_surfs ? sh->cap_surfs * 2u : 16u;
        sh->surfs = (BrepSurf *)std::realloc(sh->surfs, (size_t)nc * sizeof(BrepSurf));
        sh->cap_surfs = nc;
    }
    u32 id = sh->n_surfs++;
    BrepSurf *s = &sh->surfs[id];
    std::memset(s, 0, sizeof(*s));
    u32 d = sh->nf.deg;
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    nfe_init(&s->origin.x, d); nfe_init(&s->origin.y, d); nfe_init(&s->origin.z, d);
    nfe_init(&s->e1.x, d);     nfe_init(&s->e1.y, d);     nfe_init(&s->e1.z, d);
    nfe_init(&s->e2.x, d);     nfe_init(&s->e2.y, d);     nfe_init(&s->e2.z, d);
    nfe_init(&s->axis.x, d);   nfe_init(&s->axis.y, d);   nfe_init(&s->axis.z, d);
    nfe_init(&s->r_major, d);  nfe_init(&s->r_minor, d);
    nfe_init(&s->z0, d);       nfe_init(&s->z1, d);
    for (int i = 0; i < 10; i++) nfe_init(&s->imp_q[i], d);
    if (sid_out) *sid_out = id;
    return s;
}

inline BrepFace *raw_add_face(BrepShell *sh, u32 surf_id, i32 orient, u32 *fid_out = nullptr) {
    if (sh->n_faces == sh->cap_faces) {
        u32 nc = sh->cap_faces ? sh->cap_faces * 2u : 16u;
        sh->faces = (BrepFace *)std::realloc(sh->faces, (size_t)nc * sizeof(BrepFace));
        sh->cap_faces = nc;
    }
    u32 id = sh->n_faces++;
    BrepFace *f = &sh->faces[id];
    std::memset(f, 0, sizeof(*f));
    u32 d = sh->nf.deg;
    f->surf_id = surf_id;
    f->orient = orient;
    br_init(&f->wit_u); br_init(&f->wit_v);
    nfe_init(&f->wit_pt3.x, d); nfe_init(&f->wit_pt3.y, d); nfe_init(&f->wit_pt3.z, d);
    if (fid_out) *fid_out = id;
    return f;
}

inline BrepUvLoop *raw_push_loop(BrepFace *f, bool is_hole) {
    if (f->n_loops == f->cap_loops) {
        u32 nc = f->cap_loops ? f->cap_loops * 2u : 4u;
        f->loops = (BrepUvLoop *)std::realloc(f->loops, (size_t)nc * sizeof(BrepUvLoop));
        f->cap_loops = nc;
    }
    BrepUvLoop *l = &f->loops[f->n_loops++];
    l->is_hole = is_hole;
    l->n_segs = 0; l->cap_segs = 0; l->segs = nullptr;
    return l;
}

inline void raw_ra_init(BrepRealAlg *r, u32 d) {
    std::memset(r, 0, sizeof(*r));
    r->is_nf = true;
    nfe_init(&r->val, d);
    r->poly = nullptr;
    br_init(&r->lo); br_init(&r->hi);
}

inline void raw_ra_set_nf(BrepRealAlg *r, const Nf &v) {
    r->is_nf = true;
    nfe_copy(&r->val, &v.e);
    if (v.e.deg == 1u) {
        br_copy(&r->lo, &v.e.c[0]);
        br_copy(&r->hi, &v.e.c[0]);
    }
}

inline void raw_ra_set_rat(BrepRealAlg *r, u32 d, const Rat &q) {
    r->is_nf = true;
    nfe_set_rat(&r->val, d, &q.r);
    br_copy(&r->lo, &q.r);
    br_copy(&r->hi, &q.r);
}

inline BrepUvSeg *raw_push_seg(BrepUvLoop *l, u32 d) {
    if (l->n_segs == l->cap_segs) {
        u32 nc = l->cap_segs ? l->cap_segs * 2u : 8u;
        l->segs = (BrepUvSeg *)std::realloc(l->segs, (size_t)nc * sizeof(BrepUvSeg));
        l->cap_segs = nc;
    }
    BrepUvSeg *e = &l->segs[l->n_segs++];
    std::memset(e, 0, sizeof(*e));
    e->kind = BREP_UV_SEG_LINE;
    raw_ra_init(&e->u0, d); raw_ra_init(&e->v0, d);
    raw_ra_init(&e->u1, d); raw_ra_init(&e->v1, d);
    e->curve_g = nullptr;
    e->u_monotone = true;
    br_init(&e->mid_param);
    raw_ra_init(&e->mid_val, d);
    br_init(&e->mid_lo); br_init(&e->mid_hi);
    e->alg_branch_rank = -1;
    e->geom_curve_id = UINT32_MAX;
    e->src_vert_id = UINT32_MAX;
    e->dst_vert_id = UINT32_MAX;
    return e;
}

// Allocate & populate quadratic circle polynomial in plane UV:
//   (u - uc)^2 + (v - vc)^2 - r^2 = u^2 - 2*uc*u + v^2 - 2*vc*v + (uc^2 + vc^2 - r^2) = 0
inline BrepPoly2 *raw_alloc_circle_poly2(const BrepNumField *nf,
                                         const Nf &uc, const Nf &vc, const Nf &r_sq) {
    u32 d = nf->deg;
    BrepPoly2 *p = (BrepPoly2 *)std::calloc(1, sizeof(BrepPoly2));
    p->deg_u = 2; p->deg_v = 2;
    p->alloc_u = 2; p->alloc_v = 2;
    for (int i = 0; i <= 2; i++)
        for (int j = 0; j <= 2; j++) nfe_init(&p->c[i][j], d);
    Nf two(d, 2, 1);
    Nf m2uc = nf_neg(nf_mul(nf, two, uc));
    Nf m2vc = nf_neg(nf_mul(nf, two, vc));
    Nf c00 = nf_sub(nf, nf_add(nf, nf_mul(nf, uc, uc), nf_mul(nf, vc, vc)), r_sq);
    nfe_set_i64(&p->c[2][0], d, 1, 1);
    nfe_copy(&p->c[1][0], &m2uc.e);
    nfe_set_i64(&p->c[0][2], d, 1, 1);
    nfe_copy(&p->c[0][1], &m2vc.e);
    nfe_copy(&p->c[0][0], &c00.e);
    return p;
}

// Evaluate exact quadratic p(v) = v^2 - 2*vc*v + ((u - uc)^2 + vc^2 - r^2) at rational u_q
// and construct exact BrepRealAlg for either lower (branch=0) or upper (branch=1) root in (0, 1).
inline void raw_set_circle_alg_mid(const BrepNumField *nf, BrepUvSeg *seg,
                                   const Nf &uc, const Nf &vc, const Nf &r_sq,
                                   const Rat &u_mid, bool upper_branch) {
    u32 d = nf->deg;
    br_copy(&seg->mid_param, &u_mid.r);
    seg->alg_branch_rank = upper_branch ? 1 : 0;

    double ucd = nfe_to_double(nf, &uc.e);
    double vcd = nfe_to_double(nf, &vc.e);
    double r2d = nfe_to_double(nf, &r_sq.e);
    double umd = u_mid.toDouble();
    double disc_d = r2d - (umd - ucd) * (umd - ucd);
    double root_d = vcd + (upper_branch ? 1.0 : -1.0) * std::sqrt(std::max(0.0, disc_d));

    // Exact polynomial fv(v) = v^2 - 2*vc*v + ((u_mid - uc)^2 + vc^2 - r_sq)
    Nf un(d, u_mid);
    Nf du = nf_sub(nf, un, uc);
    Nf two(d, 2, 1);
    Nf c0 = nf_sub(nf, nf_add(nf, nf_mul(nf, du, du), nf_mul(nf, vc, vc)), r_sq);
    Nf c1 = nf_neg(nf_mul(nf, two, vc));
    Nf c2(d, 1, 1);

    auto eval_sgn = [&](const Rat &vq) -> i32 {
        Nf vn(d, vq);
        Nf val = nf_add(nf, nf_mul(nf, vn, nf_add(nf, nf_mul(nf, c2, vn), c1)), c0);
        return nfe_sgn(nf, &val.e);
    };

    // Check if root happens to be exact rational (e.g. Pythagorean midpoint)
    double half_span = 0.25 * std::max(1e-6, std::sqrt(std::max(0.0, disc_d)));
    Rat lo_r, hi_r;
    // Pick clean dyadic isolating bracket [lo_r, hi_r] strictly separating the two branches!
    // Midpoint between branches is vc; evaluate sign at vc (must be < 0 since disc > 0).
    double vc_lo = upper_branch ? vcd : 0.0;
    double vc_hi = upper_branch ? 1.0 : vcd;
    auto make_dyadic = [](double x, int bits) -> Rat {
        double sc = std::ldexp(1.0, bits);
        return Rat((i64)std::llround(x * sc), 1LL << bits);
    };
    bool bracketed = false;
    for (int bits = 10; bits <= 36 && !bracketed; bits += 4) {
        double eps = std::min(half_span, std::ldexp(1.0, -(bits - 2)));
        double a = std::max(vc_lo, root_d - eps);
        double b = std::min(vc_hi, root_d + eps);
        if (b <= a) continue;
        Rat ra = make_dyadic(a, bits);
        Rat rb = make_dyadic(b, bits);
        if (r_cmp(ra, rb) >= 0) continue;
        i32 sa = eval_sgn(ra), sb = eval_sgn(rb);
        if (sa == 0) {
            raw_ra_set_rat(&seg->mid_val, d, ra);
            br_copy(&seg->mid_lo, &ra.r);
            br_copy(&seg->mid_hi, &ra.r);
            return;
        }
        if (sb == 0) {
            raw_ra_set_rat(&seg->mid_val, d, rb);
            br_copy(&seg->mid_lo, &rb.r);
            br_copy(&seg->mid_hi, &rb.r);
            return;
        }
        if (sa * sb < 0) {
            lo_r = ra; hi_r = rb;
            bracketed = true;
            // Refine a few steps to ~50 bits so ra_to_double is ultra-accurate
            for (int k = 0; k < 28; k++) {
                Rat mid = r_mul(r_add(lo_r, hi_r), Rat(1, 2));
                i32 sm = eval_sgn(mid);
                if (sm == 0) {
                    raw_ra_set_rat(&seg->mid_val, d, mid);
                    br_copy(&seg->mid_lo, &mid.r);
                    br_copy(&seg->mid_hi, &mid.r);
                    return;
                }
                if (sm == sa) { lo_r = mid; sa = sm; }
                else          { hi_r = mid; sb = sm; }
            }
            BrepPoly1 *p1 = (BrepPoly1 *)std::calloc(1, sizeof(BrepPoly1));
            p1->deg = 2; p1->alloc_deg = 2;
            for (int k = 0; k <= 2; k++) nfe_init(&p1->c[k], d);
            nfe_copy(&p1->c[0], &c0.e);
            nfe_copy(&p1->c[1], &c1.e);
            nfe_copy(&p1->c[2], &c2.e);
            seg->mid_val.is_nf = false;
            seg->mid_val.poly = p1;
            br_copy(&seg->mid_val.lo, &lo_r.r);
            br_copy(&seg->mid_val.hi, &hi_r.r);
            seg->mid_val.sgn_lo = sa;
            seg->mid_val.sgn_hi = sb;
            br_copy(&seg->mid_lo, &lo_r.r);
            br_copy(&seg->mid_hi, &hi_r.r);
        }
    }
    if (!bracketed) {
        // Fallback exact rational approximation (only if disc ~ 0)
        Rat rv = make_dyadic(root_d, 30);
        raw_ra_set_rat(&seg->mid_val, d, rv);
        br_copy(&seg->mid_lo, &rv.r);
        br_copy(&seg->mid_hi, &rv.r);
    }
}

// Pick a clean dyadic rational strictly inside (a, b) where a, b are in Q(theta) and a < b.
inline Rat pick_dyadic_between(const BrepNumField *nf, const Nf &a, const Nf &b) {
    double ad = nfe_to_double(nf, &a.e);
    double bd = nfe_to_double(nf, &b.e);
    double diff = bd - ad;
    int k0 = (diff >= 1.0) ? 0 : (int)std::ceil(-std::log2(std::max(diff, 1e-15))) + 1;
    if (k0 < 1) k0 = 1;
    for (int k = k0; k <= 48; k++) {
        double sc = std::ldexp(1.0, k);
        i64 n = (i64)std::llround(0.5 * (ad + bd) * sc);
        Rat cand(n, 1LL << k);
        Nf cn(nf->deg, cand);
        if (nf_sgn(nf, nf_sub(nf, cn, a)) > 0 && nf_sgn(nf, nf_sub(nf, b, cn)) > 0) {
            return cand;
        }
    }
    // Pure rational fallback when deg == 1
    if (nf->deg == 1u) {
        return r_mul(r_add(Rat(a.e.c[0]), Rat(b.e.c[0])), Rat(1, 2));
    }
    return Rat(1, 2);
}

// Add a rectangular UV loop [u0, u1] x [v0, v1] (CCW) on a curved/planar face,
// tagging pole edge index (0=bottom v=v0, 2=top v=v1, -1=none).
inline void raw_set_rect_uv_loop(const BrepNumField *nf, BrepFace *f,
                                 const Nf &u0, const Nf &u1, const Nf &v0, const Nf &v1,
                                 int pole_edge_idx = -1) {
    u32 d = nf->deg;
    BrepUvLoop *l = raw_push_loop(f, false);
    const Nf *us[4][2] = { {&u0, &u1}, {&u1, &u1}, {&u1, &u0}, {&u0, &u0} };
    const Nf *vs[4][2] = { {&v0, &v0}, {&v0, &v1}, {&v1, &v1}, {&v1, &v0} };
    for (int i = 0; i < 4; i++) {
        BrepUvSeg *e = raw_push_seg(l, d);
        e->kind = (i == pole_edge_idx) ? BREP_UV_SEG_POLE : BREP_UV_SEG_LINE;
        raw_ra_set_nf(&e->u0, *us[i][0]);
        raw_ra_set_nf(&e->v0, *vs[i][0]);
        raw_ra_set_nf(&e->u1, *us[i][1]);
        raw_ra_set_nf(&e->v1, *vs[i][1]);
    }
    Rat wu = pick_dyadic_between(nf, u0, u1);
    Rat wv = pick_dyadic_between(nf, v0, v1);
    br_copy(&f->wit_u, &wu.r);
    br_copy(&f->wit_v, &wv.r);
}

// Finalize a raw_sh constructed in local frame by transforming it via brep_shell_transform_nf
// into world frame (rot, trans), which automatically runs surf_finalize_and_certify on every
// surface AND runs brep_shell_finalize (BVH + 14-DOP + Two-Layer Sheet Topology)!
inline bool finalize_raw_shell_transformed(BrepShell *raw_sh, BrepNfKind rot_nf,
                                           const BrepNfElem rot[3][3], const Vec3Nf &trans,
                                           CagShell *out) {
    out->Clear();
    BrepVec3Nf tr;
    u32 dr = nf_deg(rot_nf);
    nfe_init(&tr.x, dr); nfe_init(&tr.y, dr); nfe_init(&tr.z, dr);
    v3_write(&tr, trans);
    u64 rc = brep_shell_transform_nf(&out->sh, raw_sh, rot_nf, rot, &tr);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    if (rc != BREP_OK) {
        brep_shell_free(&out->sh);
        return false;
    }
    // Verify algebraic self-certification of EVERY surface!
    for (u32 i = 0; i < out->sh.n_surfs; i++) {
        if (!out->sh.surfs[i].certified) {
            brep_shell_free(&out->sh);
            return false;
        }
    }
    out->initialized = true;
    return true;
}

inline void emit_face_meta(std::vector<CagFaceMeta> *vec, const CagFaceTagCallback &cb,
                           uint32_t face_idx, CagFaceRole role,
                           uint32_t entity = 0, int32_t auxA = 0,
                           int32_t loop_i = -1, int32_t curve_i = -1) {
    if (!vec && !cb) return;
    CagFaceMeta m{ face_idx, role, entity, auxA, loop_i, curve_i };
    if (vec) vec->push_back(m);
    if (cb) cb(m);
}

// ---- Exact 2D Mixed Line+Arc Loop Representation (shared by Extrude caps & Revolve caps) ----
struct Exact2dSeg {
    bool is_arc = false;
    // Exact endpoints in 2D local sketch coordinates (x, y) over Q(theta)
    Nf x0, y0, x1, y1;
    // If is_arc: exact circle center (cx, cy), radius R, cardinal quadrant q in 0..3,
    // stereographic parameters t0, t1 in [0, 1] inside quadrant q, ccw flag (true if t1 > t0).
    Nf cx, cy, R;
    int quad = 0;
    Nf t0, t1;
    bool ccw = true;
    // Source curve metadata
    uint32_t entity = 0;
    int32_t  auxA = 0;
    int32_t  src_loop = -1;
    int32_t  src_curve = -1;
};

struct Exact2dLoop {
    bool is_hole = false;
    std::vector<Exact2dSeg> segs;
};

// Recognize whether a degree-2 SBezier in 2D plane (x, y) is a circular arc.
// Returns true and fills (cx, cy, R, a_start, a_sweep) where a_sweep in (-pi, pi) nonzero.
inline bool recognize_2d_arc(const SBezier &sb, Vector orig, Vector U, Vector V,
                             double tol, double *cx_o, double *cy_o, double *R_o,
                             double *a0_o, double *da_o) {
    if (sb.deg != 2) return false;
    auto proj = [&](Vector p) -> std::pair<double, double> {
        Vector d = p.Minus(orig);
        return { d.Dot(U), d.Dot(V) };
    };
    auto p0 = proj(sb.ctrl[0]);
    auto p1 = proj(sb.ctrl[1]);
    auto p2 = proj(sb.ctrl[2]);
    // Collinearity check
    double dx02 = p2.first - p0.first, dy02 = p2.second - p0.second;
    double chord = std::hypot(dx02, dy02);
    if (chord < 1e-12) return false;
    double area2 = std::fabs((p1.first - p0.first) * dy02 - (p1.second - p0.second) * dx02);
    if (area2 < tol * chord) return false;
    // Tangent vectors at p0 and p2 are (p1 - p0) and (p2 - p1); normals intersect at center
    double tx0 = p1.first - p0.first, ty0 = p1.second - p0.second;
    double tx2 = p2.first - p1.first, ty2 = p2.second - p1.second;
    // Line 0: p0 + s*(-ty0, tx0), Line 2: p2 + t*(-ty2, tx2)
    double nx0 = -ty0, ny0 = tx0;
    double nx2 = -ty2, ny2 = tx2;
    double det = nx0 * (-ny2) - ny0 * (-nx2);
    if (std::fabs(det) < 1e-14) return false;
    double rx = p2.first - p0.first, ry = p2.second - p0.second;
    double s = (rx * (-ny2) - ry * (-nx2)) / det;
    double cx = p0.first + s * nx0;
    double cy = p0.second + s * ny0;
    double r0 = std::hypot(p0.first - cx, p0.second - cy);
    double r2 = std::hypot(p2.first - cx, p2.second - cy);
    if (std::fabs(r0 - r2) > tol * (1.0 + r0)) return false;
    // Check signed sweep angle (using midpoint p(0.5) to disambiguate direction!)
    auto pm = proj(sb.PointAt(0.5));
    double rm = std::hypot(pm.first - cx, pm.second - cy);
    if (std::fabs(rm - r0) > tol * (1.0 + r0)) return false;
    double a0 = std::atan2(p0.second - cy, p0.first - cx);
    double am = std::atan2(pm.second - cy, pm.first - cx);
    double a2 = std::atan2(p2.second - cy, p2.first - cx);
    auto wrap_pos = [](double a) {
        double r = std::fmod(a, 2.0 * PI);
        return (r < 0.0) ? (r + 2.0 * PI) : r;
    };
    double d_ccw_m = wrap_pos(am - a0);
    double d_ccw_2 = wrap_pos(a2 - a0);
    double da = 0.0;
    if (d_ccw_m < d_ccw_2 && d_ccw_2 < PI + 1e-6) {
        da = d_ccw_2; // CCW
    } else {
        double d_cw_m = wrap_pos(a0 - am);
        double d_cw_2 = wrap_pos(a0 - a2);
        if (d_cw_m < d_cw_2 && d_cw_2 < PI + 1e-6) {
            da = -d_cw_2; // CW
        } else {
            return false;
        }
    }
    // Check rational weight consistency: weight[1] / sqrt(weight[0]*weight[2]) == cos(|da|/2)
    double w_norm = sb.weight[1] / std::sqrt(std::max(1e-30, sb.weight[0] * sb.weight[2]));
    if (std::fabs(w_norm - std::cos(0.5 * std::fabs(da))) > std::max(tol, 1e-4)) return false;
    *cx_o = cx; *cy_o = cy; *R_o = 0.5 * (r0 + r2);
    *a0_o = a0; *da_o = da;
    return true;
}

// Compute exact (cos, sin) inside cardinal quadrant q from stereographic t in [0, 1]
inline void quad_stereographic_cs(const BrepNumField *nf, int q, const Nf &t, Nf *c_out, Nf *s_out) {
    u32 d = nf->deg;
    Nf one(d, 1, 1), two(d, 2, 1);
    Nf t2 = nf_mul(nf, t, t);
    Nf w = nf_add(nf, one, t2);
    Nf cq = nf_div(nf, nf_sub(nf, one, t2), w);
    Nf sq = nf_div(nf, nf_mul(nf, two, t), w);
    q &= 3;
    if (q == 0)      { *c_out = cq;          *s_out = sq; }
    else if (q == 1) { *c_out = nf_neg(sq);  *s_out = cq; }
    else if (q == 2) { *c_out = nf_neg(cq);  *s_out = nf_neg(sq); }
    else             { *c_out = sq;          *s_out = nf_neg(cq); }
}

// Build a planar cap BrepFace from Exact2dLoop[] (outer CCW loop 0 + CW hole loops 1..).
// The plane has origin O, basis E1 = L*eU, E2 = L*eV, normal N (with eU x eV == N).
// If mirror_x is true, maps local x -> (x_max - x) (with E1 = -L*eU) and reverses loop order
// so the cap faces the opposite normal while remaining CCW in UV!
inline bool add_planar_2d_face(BrepShell *sh,
                               const Vec3Nf &plane_origin,
                               const Vec3Nf &eU, const Vec3Nf &eV, const Vec3Nf &plane_normal,
                               const std::vector<Exact2dLoop> &loops,
                               bool flip_u_and_reverse,
                               u32 *fid_out = nullptr) {
    if (loops.empty()) return false;
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;

    // 1. Compute bounding box enclosing ALL vertices AND ALL full arc circles [cx-R, cx+R]x[cy-R, cy+R]
    //    so every BREP_UV_SEG_ALG circle has strictly 2 roots in v in (0,1) (constant alg_branch_rank!).
    double xmin = 1e300, xmax = -1e300, ymin = 1e300, ymax = -1e300;
    bool has_arc = false;
    auto exp_pt = [&](double x, double y) {
        if (x < xmin) xmin = x;
        if (x > xmax) xmax = x;
        if (y < ymin) ymin = y;
        if (y > ymax) ymax = y;
    };
    for (const auto &lp : loops) {
        for (const auto &seg : lp.segs) {
            exp_pt(nfe_to_double(nf, &seg.x0.e), nfe_to_double(nf, &seg.y0.e));
            exp_pt(nfe_to_double(nf, &seg.x1.e), nfe_to_double(nf, &seg.y1.e));
            if (seg.is_arc) {
                has_arc = true;
                double cx = nfe_to_double(nf, &seg.cx.e);
                double cy = nfe_to_double(nf, &seg.cy.e);
                double R  = nfe_to_double(nf, &seg.R.e);
                exp_pt(cx - R, cy - R);
                exp_pt(cx + R, cy + R);
            }
        }
    }
    double span = std::max(xmax - xmin, ymax - ymin);
    if (span < 1e-12) return false;
    // Clean exact rational bounding square strictly enclosing everything (pad >= span/8 if arcs exist)
    double pad = has_arc ? (0.125 * span) : (0.0625 * span);
    i64 L_int = (i64)std::ceil(span + 2.0 * pad);
    if (L_int < 1) L_int = 1;
    // For tiny features (< 1 mm), use power-of-two rational L
    Rat L_rat, bx_rat, by_rat;
    if (span + 2.0 * pad >= 0.5) {
        L_rat = Rat(L_int, 1);
        bx_rat = Rat((i64)std::floor(xmin - pad), 1);
        by_rat = Rat((i64)std::floor(ymin - pad), 1);
        // Ensure box covers xmax + pad and ymax + pad
        while (bx_rat.toDouble() + L_rat.toDouble() <= xmax + 0.5 * pad ||
               by_rat.toDouble() + L_rat.toDouble() <= ymax + 0.5 * pad) {
            L_rat = r_add(L_rat, Rat(1, 1));
        }
    } else {
        int sh_bits = (int)std::ceil(-std::log2(span + 2.0 * pad)) + 1;
        if (sh_bits < 1) sh_bits = 1;
        if (sh_bits > 30) sh_bits = 30;
        double sc = std::ldexp(1.0, sh_bits);
        i64 xi = (i64)std::floor((xmin - pad) * sc);
        i64 yi = (i64)std::floor((ymin - pad) * sc);
        i64 li = (i64)std::ceil((span + 3.0 * pad) * sc);
        bx_rat = Rat(xi, 1LL << sh_bits);
        by_rat = Rat(yi, 1LL << sh_bits);
        L_rat  = Rat(li, 1LL << sh_bits);
    }

    Nf bx(d, bx_rat), by(d, by_rat), L(d, L_rat);
    Nf invL = nf_div(nf, Nf(d, 1, 1), L);

    // Plane frame:
    //   normal path (!flip): S(u,v) = O + (bx + u*L)*eU + (by + v*L)*eV, E1 = +L*eU, E2 = +L*eV
    //   flipped path (flip): S(u,v) = O + (bx + L - u*L)*eU + (by + v*L)*eV, E1 = -L*eU, E2 = +L*eV
    //   (Notice E1 x E2 = (-L^2)*(eU x eV) = +plane_normal when caller supplies plane_normal = -(eU x eV)!)
    Vec3Nf O_s = v3_add(nf, plane_origin,
                        v3_add(nf, v3_scale(nf, eU, flip_u_and_reverse ? nf_add(nf, bx, L) : bx),
                               v3_scale(nf, eV, by)));
    Vec3Nf E1_s = v3_scale(nf, eU, flip_u_and_reverse ? nf_neg(L) : L);
    Vec3Nf E2_s = v3_scale(nf, eV, L);

    u32 sid = 0;
    BrepSurf *s = raw_add_surf(sh, &sid);
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    v3_write(&s->origin, O_s);
    v3_write(&s->e1, E1_s);
    v3_write(&s->e2, E2_s);
    v3_write(&s->axis, plane_normal);

    u32 fid = 0;
    BrepFace *f = raw_add_face(sh, sid, 1, &fid);
    if (fid_out) *fid_out = fid;

    auto map_u = [&](const Nf &x) -> Nf {
        if (!flip_u_and_reverse) return nf_mul(nf, nf_sub(nf, x, bx), invL);
        return nf_mul(nf, nf_sub(nf, nf_add(nf, bx, L), x), invL);
    };
    auto map_v = [&](const Nf &y) -> Nf {
        return nf_mul(nf, nf_sub(nf, y, by), invL);
    };

    // Keep double-precision + exact curve list for certified interior witness finding
    struct WitSeg {
        bool is_arc;
        double u0, v0, u1, v1;
        double uc, vc, r;
        bool upper;
        Nf x0, y0, x1, y1, uc_nf, vc_nf, r2_nf;
    };
    std::vector<WitSeg> wsegs;
    std::vector<double> crit_v;

    for (size_t li = 0; li < loops.size(); li++) {
        const auto &lp = loops[li];
        BrepUvLoop *ul = raw_push_loop(f, lp.is_hole);
        size_t n = lp.segs.size();
        for (size_t step = 0; step < n; step++) {
            size_t si = flip_u_and_reverse ? (n - 1 - step) : step;
            const Exact2dSeg &seg = lp.segs[si];
            const Nf &sx0 = flip_u_and_reverse ? seg.x1 : seg.x0;
            const Nf &sy0 = flip_u_and_reverse ? seg.y1 : seg.y0;
            const Nf &sx1 = flip_u_and_reverse ? seg.x0 : seg.x1;
            const Nf &sy1 = flip_u_and_reverse ? seg.y0 : seg.y1;
            Nf u0 = map_u(sx0), v0 = map_v(sy0);
            Nf u1 = map_u(sx1), v1 = map_v(sy1);

            BrepUvSeg *e = raw_push_seg(ul, d);
            raw_ra_set_nf(&e->u0, u0); raw_ra_set_nf(&e->v0, v0);
            raw_ra_set_nf(&e->u1, u1); raw_ra_set_nf(&e->v1, v1);

            double u0d = nfe_to_double(nf, &u0.e), v0d = nfe_to_double(nf, &v0.e);
            double u1d = nfe_to_double(nf, &u1.e), v1d = nfe_to_double(nf, &v1.e);
            crit_v.push_back(v0d);
            crit_v.push_back(v1d);

            if (!seg.is_arc) {
                e->kind = BREP_UV_SEG_LINE;
                wsegs.push_back({ false, u0d, v0d, u1d, v1d, 0, 0, 0, false,
                                  u0, v0, u1, v1, Nf(d), Nf(d), Nf(d) });
            } else {
                e->kind = BREP_UV_SEG_ALG;
                e->u_monotone = true;
                Nf uc = map_u(seg.cx);
                Nf vc = map_v(seg.cy);
                Nf r_uv = nf_mul(nf, seg.R, invL);
                Nf r2_uv = nf_mul(nf, r_uv, r_uv);
                e->curve_g = raw_alloc_circle_poly2(nf, uc, vc, r2_uv);
                // Upper branch iff arc lies in y >= cy (quadrant 0 or 1 in original (x,y); v isn't flipped!)
                bool upper = (seg.quad == 0 || seg.quad == 1);
                // Ensure u_mid is strictly between min(u0,u1) and max(u0,u1)
                bool u_inc = (nf_sgn(nf, nf_sub(nf, u1, u0)) > 0);
                const Nf &umin_nf = u_inc ? u0 : u1;
                const Nf &umax_nf = u_inc ? u1 : u0;
                // If nf->deg == 1, we can even use exact rational stereographic midpoint!
                Rat umid;
                bool used_exact_stereo = false;
                if (d == 1u) {
                    Rat tm = r_mul(r_add(Rat(seg.t0.e.c[0]), Rat(seg.t1.e.c[0])), Rat(1, 2));
                    Nf cm(1), sm(1);
                    quad_stereographic_cs(nf, seg.quad, Nf(1, tm), &cm, &sm);
                    Nf xm = nf_add(nf, seg.cx, nf_mul(nf, seg.R, cm));
                    Nf ym = nf_add(nf, seg.cy, nf_mul(nf, seg.R, sm));
                    Nf um_nf = map_u(xm), vm_nf = map_v(ym);
                    if (nf_sgn(nf, nf_sub(nf, um_nf, umin_nf)) > 0 &&
                        nf_sgn(nf, nf_sub(nf, umax_nf, um_nf)) > 0) {
                        br_copy(&e->mid_param, &um_nf.e.c[0]);
                        raw_ra_set_nf(&e->mid_val, vm_nf);
                        br_copy(&e->mid_lo, &vm_nf.e.c[0]);
                        br_copy(&e->mid_hi, &vm_nf.e.c[0]);
                        e->alg_branch_rank = upper ? 1 : 0;
                        used_exact_stereo = true;
                    }
                }
                if (!used_exact_stereo) {
                    umid = pick_dyadic_between(nf, umin_nf, umax_nf);
                    raw_set_circle_alg_mid(nf, e, uc, vc, r2_uv, umid, upper);
                }
                double ucd = nfe_to_double(nf, &uc.e), vcd = nfe_to_double(nf, &vc.e);
                double rd  = nfe_to_double(nf, &r_uv.e);
                crit_v.push_back(vcd - rd);
                crit_v.push_back(vcd + rd);
                wsegs.push_back({ true, u0d, v0d, u1d, v1d, ucd, vcd, rd, upper,
                                  u0, v0, u1, v1, uc, vc, r2_uv });
            }
        }
    }

    // 2. Find & EXACTLY CERTIFY a clean dyadic rational interior witness (wit_u, wit_v) in Q^2!
    std::sort(crit_v.begin(), crit_v.end());
    std::vector<std::pair<double, double>> v_bands;
    for (size_t i = 0; i + 1 < crit_v.size(); i++) {
        if (crit_v[i + 1] - crit_v[i] > 1e-9) {
            v_bands.push_back({ crit_v[i + 1] - crit_v[i], 0.5 * (crit_v[i] + crit_v[i + 1]) });
        }
    }
    std::sort(v_bands.begin(), v_bands.end(),
              [](const auto &a, const auto &b) { return a.first > b.first; });

    auto exact_winding_at = [&](const Rat &uq, const Rat &vq, bool *on_bnd) -> i32 {
        *on_bnd = false;
        Nf un(d, uq), vn(d, vq);
        i32 wind = 0;
        for (const auto &ws : wsegs) {
            i32 c0 = nf_sgn(nf, nf_sub(nf, un, ws.x0));
            i32 c1 = nf_sgn(nf, nf_sub(nf, un, ws.x1));
            if ((c0 < 0 && c1 < 0) || (c0 > 0 && c1 > 0)) continue;
            if (c0 == 0 || c1 == 0) { *on_bnd = true; return 0; } // avoid vertex ambiguity
            bool goes_right = (c0 > 0); // u0 < un < u1
            if (!ws.is_arc) {
                Nf du = nf_sub(nf, ws.x1, ws.x0);
                Nf dv = nf_sub(nf, ws.y1, ws.y0);
                Nf det = nf_sub(nf, nf_mul(nf, du, nf_sub(nf, vn, ws.y0)),
                                    nf_mul(nf, dv, nf_sub(nf, un, ws.x0)));
                i32 s = nfe_sgn(nf, &det.e);
                if (s == 0) { *on_bnd = true; return 0; }
                if (goes_right && s < 0) wind += 1;
                else if (!goes_right && s > 0) wind -= 1;
            } else {
                // Exact sign of (vn - v_arc(un)) on circle (u-uc)^2 + (v-vc)^2 = r^2:
                // Let dv = vn - vc, rhs = r^2 - (un - uc)^2 > 0.
                // Upper branch: v_arc = vc + sqrt(rhs) => vn < v_arc iff (dv <= 0 || dv^2 < rhs)
                // Lower branch: v_arc = vc - sqrt(rhs) => vn < v_arc iff (dv < 0 && dv^2 > rhs)
                Nf dv = nf_sub(nf, vn, ws.vc_nf);
                Nf du = nf_sub(nf, un, ws.uc_nf);
                Nf rhs = nf_sub(nf, ws.r2_nf, nf_mul(nf, du, du));
                Nf diff = nf_sub(nf, nf_mul(nf, dv, dv), rhs);
                i32 s_dv = nfe_sgn(nf, &dv.e);
                i32 s_df = nfe_sgn(nf, &diff.e);
                bool below = false;
                if (ws.upper) {
                    if (s_dv >= 0 && s_df == 0) { *on_bnd = true; return 0; }
                    below = (s_dv <= 0 || s_df < 0);
                } else {
                    if (s_dv <= 0 && s_df == 0) { *on_bnd = true; return 0; }
                    below = (s_dv < 0 && s_df > 0);
                }
                if (below) wind += (goes_right ? 1 : -1);
            }
        }
        return wind;
    };

    auto snap_dyadic = [](double x, double span_w) -> Rat {
        int k = (span_w >= 1.0) ? 1 : (int)std::ceil(-std::log2(std::max(span_w, 1e-12))) + 2;
        if (k < 1) k = 1;
        if (k > 32) k = 32;
        double sc = std::ldexp(1.0, k);
        return Rat((i64)std::llround(x * sc), 1LL << k);
    };

    bool found_wit = false;
    Rat best_wu(1, 2), best_wv(1, 2);
    double best_score = -1.0;

    for (const auto &vb : v_bands) {
        double vq_d = vb.second;
        Rat vq = snap_dyadic(vq_d, vb.first);
        vq_d = vq.toDouble();
        std::vector<double> xs;
        for (const auto &ws : wsegs) {
            double vmin = std::min(ws.v0, ws.v1), vmax = std::max(ws.v0, ws.v1);
            if (!ws.is_arc) {
                if ((ws.v0 < vq_d && ws.v1 > vq_d) || (ws.v1 < vq_d && ws.v0 > vq_d)) {
                    double t = (vq_d - ws.v0) / (ws.v1 - ws.v0);
                    xs.push_back(ws.u0 + t * (ws.u1 - ws.u0));
                }
            } else {
                if (vq_d > vmin && vq_d < vmax) {
                    double dy = vq_d - ws.vc;
                    double rad2 = ws.r * ws.r - dy * dy;
                    if (rad2 >= 0.0) {
                        double dx = std::sqrt(rad2);
                        double umin = std::min(ws.u0, ws.u1), umax = std::max(ws.u0, ws.u1);
                        if (ws.uc + dx >= umin - 1e-9 && ws.uc + dx <= umax + 1e-9) xs.push_back(ws.uc + dx);
                        if (ws.uc - dx >= umin - 1e-9 && ws.uc - dx <= umax + 1e-9) xs.push_back(ws.uc - dx);
                    }
                }
            }
        }
        std::sort(xs.begin(), xs.end());
        for (size_t k = 0; k + 1 < xs.size(); k++) {
            double w = xs[k + 1] - xs[k];
            if (w <= 1e-9) continue;
            static const double fracs[5] = { 0.5, 0.375, 0.625, 0.25, 0.75 };
            for (int fi = 0; fi < 5; fi++) {
                double cand_u = xs[k] + fracs[fi] * w;
                Rat uq = snap_dyadic(cand_u, w);
                bool on_bnd = false;
                i32 wind = exact_winding_at(uq, vq, &on_bnd);
                if (!on_bnd && wind != 0) {
                    double sc = std::min(w * std::min(fracs[fi], 1.0 - fracs[fi]), vb.first);
                    if (sc > best_score) {
                        best_score = sc;
                        best_wu = uq; best_wv = vq;
                        found_wit = true;
                    }
                    break;
                }
            }
        }
        if (found_wit && best_score > 1e-3) break;
    }
    if (!found_wit) return false;
    br_copy(&f->wit_u, &best_wu.r);
    br_copy(&f->wit_v, &best_wv.r);
    return true;
}

} // namespace cag_detail
} // namespace SolveSpace

#endif // SOLVESPACE_CAG_SKETCH_INTERNAL_H
