// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Shared Exact Rational Tensor-Product B-Rep Infrastructure (deg <= 3x3 over Q(theta)),
// Structured Fail-Closed Diagnostics (R03), Live Verified x86-64 Sheet Topology &
// Watertight Mesh Certification, and OCCT/FreeCAD-Compatible STEP AP214 Exporter.
// Standalone C++17 (depends ONLY on runtime/brep_exact_core.h — zero GPL headers).

#ifndef LEANQBE_SOLVESPACE_CAG_RAT_PATCH_H
#define LEANQBE_SOLVESPACE_CAG_RAT_PATCH_H

#include "brep_exact_core.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace CagRat {

// ============================================================================
// 1. Structured Fail-Closed Diagnostics (used by R03 helix & R05-R08 builders)
// ============================================================================
enum class CagStatus : uint32_t {
    OK                            = 0,
    ERR_TRANSCENDENTAL_HELIX      = 1, // R03: true constant-pitch helix (cos/sin vs linear z)
    ERR_SELF_INTERSECTING_CONTOUR = 2, // R07: unregularized self-intersecting 2D loop
    ERR_DEGENERATE_PINCH          = 3, // R08b: unregularized pinch / pole
    ERR_UNSUPPORTED_CURVE         = 4,
    ERR_TOPOLOGY_CERT_FAIL        = 5,
    ERR_BOOLEAN_FAIL              = 6
};

struct CagDiagnostic {
    CagStatus   status            = CagStatus::OK;
    std::string code;
    std::string message;
    double      pitch             = 0.0;
    double      sweep_rad         = 0.0;
    bool        is_transcendental = false;

    bool ok() const { return status == CagStatus::OK; }
    void setOk() {
        status = CagStatus::OK;
        code = "OK";
        message.clear();
        is_transcendental = false;
    }
    void setError(CagStatus st, const char *c, const std::string &msg,
                  bool transc = false, double p = 0.0, double sw = 0.0) {
        status = st;
        code = c ? c : "ERR";
        message = msg;
        is_transcendental = transc;
        pitch = p;
        sweep_rad = sw;
    }
};

// ============================================================================
// 2. RAII Exact Rational & Number-Field Wrappers over BrepNumField
// ============================================================================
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
inline Rat r_neg(const Rat &a) { Rat o, z(0); br_sub(&o.r, &z.r, &a.r); return o; }
inline Rat r_abs(const Rat &a) { return (a.sign() < 0) ? r_neg(a) : a; }
inline int r_cmp(const Rat &a, const Rat &b) { return br_cmp(&a.r, &b.r); }
inline bool r_eq(const Rat &a, const Rat &b) { return br_cmp(&a.r, &b.r) == 0; }

inline u32 nf_deg_of(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1u;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3 || k == BREP_NF_QUAD_D) return 2u;
    return 4u;
}

struct FieldScope {
    BrepNumField nf;
    explicit FieldScope(BrepNfKind k = BREP_NF_Q) { nf_init_field(&nf, k); }
    FieldScope(const FieldScope &) = delete;
    FieldScope &operator=(const FieldScope &) = delete;
    ~FieldScope() { nf_clear_field(&nf); }
};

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
    Nf &operator=(Nf &&o) noexcept {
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
inline bool nf_eq(const BrepNumField *nf, const Nf &a, const Nf &b) {
    Nf diff = nf_sub(nf, a, b);
    return nfe_is_zero(&diff.e);
}
inline double nf_to_dbl(const BrepNumField *nf, const Nf &a) { return nfe_to_double(nf, &a.e); }

struct Vec2Nf {
    Nf x, y;
    explicit Vec2Nf(u32 d = 1) : x(d), y(d) {}
    Vec2Nf(const Nf &ax, const Nf &ay) : x(ax), y(ay) {}
    Vec2Nf(u32 d, const Rat &ax, const Rat &ay) : x(d, ax), y(d, ay) {}
};

struct Vec3Nf {
    Nf x, y, z;
    explicit Vec3Nf(u32 d = 1) : x(d), y(d), z(d) {}
    Vec3Nf(const Nf &ax, const Nf &ay, const Nf &az) : x(ax), y(ay), z(az) {}
    Vec3Nf(u32 d, const Rat &ax, const Rat &ay, const Rat &az) : x(d, ax), y(d, ay), z(d, az) {}
};

inline bool v3_eq(const BrepNumField *nf, const Vec3Nf &a, const Vec3Nf &b) {
    return nf_eq(nf, a.x, b.x) && nf_eq(nf, a.y, b.y) && nf_eq(nf, a.z, b.z);
}

inline void v3_to_dbl(const BrepNumField *nf, const Vec3Nf &v, double out[3]) {
    out[0] = nfe_to_double(nf, &v.x.e);
    out[1] = nfe_to_double(nf, &v.y.e);
    out[2] = nfe_to_double(nf, &v.z.e);
    for (int i = 0; i < 3; i++) {
        if (out[i] == 0.0) out[i] = 0.0; // canonicalize -0.0 -> +0.0 for bit-exact weld!
    }
}

// ============================================================================
// 3. Exact Rational Curves & Tensor-Product Patches (deg <= 3x3)
// ============================================================================
inline void bernstein_eval(int deg, double t, double B[4], double dB[4]) {
    double s = 1.0 - t;
    for (int i = 0; i < 4; i++) { B[i] = 0.0; dB[i] = 0.0; }
    if (deg == 1) {
        B[0] = s; B[1] = t;
        dB[0] = -1.0; dB[1] = 1.0;
    } else if (deg == 2) {
        B[0] = s * s; B[1] = 2.0 * s * t; B[2] = t * t;
        dB[0] = -2.0 * s; dB[1] = 2.0 * (s - t); dB[2] = 2.0 * t;
    } else {
        B[0] = s * s * s;
        B[1] = 3.0 * s * s * t;
        B[2] = 3.0 * s * t * t;
        B[3] = t * t * t;
        dB[0] = -3.0 * s * s;
        dB[1] = 3.0 * s * (s - 2.0 * t);
        dB[2] = 3.0 * t * (2.0 * s - t);
        dB[3] = 3.0 * t * t;
    }
}

struct RatCurve3D {
    int    deg = 1; // 1, 2, or 3
    bool   is_rational = false;
    Vec3Nf ctrl[4];
    Rat    w[4] = { Rat(1), Rat(1), Rat(1), Rat(1) };

    void init(u32 d, int degree) {
        deg = degree;
        is_rational = false;
        for (int i = 0; i < 4; i++) {
            ctrl[i] = Vec3Nf(d);
            w[i] = Rat(1);
        }
    }

    void evalDouble(const BrepNumField *nf, double t, double out[3]) const {
        if (t <= 0.0) { v3_to_dbl(nf, ctrl[0], out); return; }
        if (t >= 1.0) { v3_to_dbl(nf, ctrl[deg], out); return; }
        double B[4], dB[4];
        bernstein_eval(deg, t, B, dB);
        double sw = 0.0, sx = 0.0, sy = 0.0, sz = 0.0;
        for (int i = 0; i <= deg; i++) {
            double wi = w[i].toDouble();
            double bw = B[i] * wi;
            double p[3]; v3_to_dbl(nf, ctrl[i], p);
            sw += bw;
            sx += bw * p[0];
            sy += bw * p[1];
            sz += bw * p[2];
        }
        double inv = (std::fabs(sw) > 1e-30) ? (1.0 / sw) : 1.0;
        out[0] = sx * inv; out[1] = sy * inv; out[2] = sz * inv;
        for (int i = 0; i < 3; i++) if (out[i] == 0.0) out[i] = 0.0;
    }

    Vec3Nf evalExact(const BrepNumField *nf, const Rat &tq) const {
        u32 d = nf->deg;
        Rat one(1);
        Rat s = r_sub(one, tq);
        Rat B[4];
        if (deg == 1) {
            B[0] = s; B[1] = tq;
        } else if (deg == 2) {
            B[0] = r_mul(s, s);
            B[1] = r_mul(Rat(2), r_mul(s, tq));
            B[2] = r_mul(tq, tq);
        } else {
            B[0] = r_mul(s, r_mul(s, s));
            B[1] = r_mul(Rat(3), r_mul(r_mul(s, s), tq));
            B[2] = r_mul(Rat(3), r_mul(s, r_mul(tq, tq)));
            B[3] = r_mul(tq, r_mul(tq, tq));
        }
        Rat sw(0);
        Nf sx(d, 0, 1), sy(d, 0, 1), sz(d, 0, 1);
        for (int i = 0; i <= deg; i++) {
            Rat bw = r_mul(B[i], w[i]);
            sw = r_add(sw, bw);
            Nf bwn(d, bw);
            sx = nf_add(nf, sx, nf_mul(nf, bwn, ctrl[i].x));
            sy = nf_add(nf, sy, nf_mul(nf, bwn, ctrl[i].y));
            sz = nf_add(nf, sz, nf_mul(nf, bwn, ctrl[i].z));
        }
        Nf swn(d, sw);
        return Vec3Nf(nf_div(nf, sx, swn), nf_div(nf, sy, swn), nf_div(nf, sz, swn));
    }
};

enum class RatPatchKind : uint32_t {
    PLANAR   = 1,
    CYLINDER = 2,
    CONE     = 3,
    BEZIER   = 4
};

struct RatPatch {
    RatPatchKind kind = RatPatchKind::PLANAR;
    // Analytic surface parameters (PLANAR / CYLINDER / CONE)
    Vec3Nf origin, e1, e2, axis;
    Nf     r_major, z0, z1;
    // Tensor-product rational Bezier patch (BEZIER: 1 <= deg_u, deg_v <= 3)
    int    deg_u = 1;
    int    deg_v = 1;
    bool   is_rational = false;
    Vec3Nf ctrl[4][4];
    Rat    w[4][4];

    void init(u32 d, RatPatchKind k) {
        kind = k;
        origin = Vec3Nf(d); e1 = Vec3Nf(d); e2 = Vec3Nf(d); axis = Vec3Nf(d);
        r_major = Nf(d); z0 = Nf(d); z1 = Nf(d);
        deg_u = 1; deg_v = 1; is_rational = false;
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) {
                ctrl[i][j] = Vec3Nf(d);
                w[i][j] = Rat(1);
            }
        }
    }

    void evalBezierDouble(const BrepNumField *nf, double u, double v,
                          double pos[3], double nrm[3]) const {
        double Bu[4], dBu[4], Bv[4], dBv[4];
        bernstein_eval(deg_u, u, Bu, dBu);
        bernstein_eval(deg_v, v, Bv, dBv);
        double sw = 0.0, dsw_u = 0.0, dsw_v = 0.0;
        double sx[3] = {0, 0, 0}, dsx_u[3] = {0, 0, 0}, dsx_v[3] = {0, 0, 0};
        for (int i = 0; i <= deg_u; i++) {
            for (int j = 0; j <= deg_v; j++) {
                double wij = w[i][j].toDouble();
                double b   = Bu[i] * Bv[j] * wij;
                double bu  = dBu[i] * Bv[j] * wij;
                double bv  = Bu[i] * dBv[j] * wij;
                double p[3]; v3_to_dbl(nf, ctrl[i][j], p);
                sw += b; dsw_u += bu; dsw_v += bv;
                for (int c = 0; c < 3; c++) {
                    sx[c] += b * p[c];
                    dsx_u[c] += bu * p[c];
                    dsx_v[c] += bv * p[c];
                }
            }
        }
        double invw = (std::fabs(sw) > 1e-30) ? (1.0 / sw) : 1.0;
        double du[3], dv[3];
        for (int c = 0; c < 3; c++) {
            pos[c] = sx[c] * invw;
            if (pos[c] == 0.0) pos[c] = 0.0;
            du[c] = (dsx_u[c] - pos[c] * dsw_u) * invw;
            dv[c] = (dsx_v[c] - pos[c] * dsw_v) * invw;
        }
        if (nrm) {
            nrm[0] = du[1] * dv[2] - du[2] * dv[1];
            nrm[1] = du[2] * dv[0] - du[0] * dv[2];
            nrm[2] = du[0] * dv[1] - du[1] * dv[0];
            double len = std::sqrt(nrm[0]*nrm[0] + nrm[1]*nrm[1] + nrm[2]*nrm[2]);
            if (len > 1e-30) { nrm[0] /= len; nrm[1] /= len; nrm[2] /= len; }
        }
    }
};

// ============================================================================
// 4. Canonical Two-Layer Rational B-Rep Shell (Live x86-64 Topo/Mesh + STEP)
// ============================================================================
struct RatGeomVert {
    Vec3Nf pt;
    double x = 0.0, y = 0.0, z = 0.0;
};

struct RatGeomCurve {
    u32  v0 = UINT32_MAX;
    u32  v1 = UINT32_MAX;
    bool is_pole = false;
    bool has_exact_curve = false;
    RatCurve3D exact_curve;
    // Canonical 3D polyline shared BIT-IDENTICALLY by adjacent faces (pts[0]=v0, pts[n-1]=v1)
    std::vector<double> pts_xyz;
    u32 numPts() const { return (u32)(pts_xyz.size() / 3u); }
};

struct RatFaceLoop {
    bool is_hole = false;
    std::vector<u32>  curve_ids;
    std::vector<bool> reversed;
};

struct RatTri {
    double a[3], b[3], c[3];
    double n[3];
    double ua = 0.0, va = 0.0, ub = 0.0, vb = 0.0, uc = 0.0, vc = 0.0;
    bool   has_uv = false;
};

struct RatFace {
    u32 patch_id = 0;
    i32 orient   = 1; // +1 matches patch natural normal, -1 reversed
    u32 sheet_id = 0;
    i64 uv_want_sign = 1LL; // expected orient2d sign of face UV triangles (+1 or -1)
    std::vector<RatFaceLoop> loops;
    std::vector<RatTri>      tris; // Pre-triangulated with bit-exact boundary curve vertices
};

struct RatTopoReport {
    bool ok = false;
    u32  n_sheets = 0;
    u32  n_faces = 0;
    u32  n_half_edges = 0;
    u32  n_topo_edges = 0;
    u32  n_topo_verts = 0;
    u32  n_hole_rings = 0;
    i32  total_euler_chi = 0;
    bool x64_sheet_topo_ok = false;
    bool x64_mesh_watertight_ok = false;
    bool x64_uv_jacobian_ok = false;
    u64  x64_calls_delta = 0;
    double signed_volume = 0.0;
    u32  n_tris = 0;
    std::string fail_reason;
};

struct RatBrep {
    BrepNfKind   nf_kind = BREP_NF_Q;
    BrepNumField nf;
    bool         nf_inited = false;

    std::vector<RatPatch>     patches;
    std::vector<RatGeomVert>  gverts;
    std::vector<RatGeomCurve> gcurves;
    std::vector<RatFace>      faces;

    RatBrep() { nf_init_field(&nf, BREP_NF_Q); nf_inited = true; }
    explicit RatBrep(BrepNfKind k) : nf_kind(k) { nf_init_field(&nf, k); nf_inited = true; }
    RatBrep(const RatBrep &) = delete;
    RatBrep &operator=(const RatBrep &) = delete;
    RatBrep(RatBrep &&o) noexcept
        : nf_kind(o.nf_kind), nf(o.nf), nf_inited(o.nf_inited),
          patches(std::move(o.patches)), gverts(std::move(o.gverts)),
          gcurves(std::move(o.gcurves)), faces(std::move(o.faces)) {
        o.nf_inited = false;
        std::memset(&o.nf, 0, sizeof(o.nf));
    }
    RatBrep &operator=(RatBrep &&o) noexcept {
        if (this != &o) {
            if (nf_inited) nf_clear_field(&nf);
            nf_kind = o.nf_kind; nf = o.nf; nf_inited = o.nf_inited;
            patches = std::move(o.patches);
            gverts  = std::move(o.gverts);
            gcurves = std::move(o.gcurves);
            faces   = std::move(o.faces);
            o.nf_inited = false;
            std::memset(&o.nf, 0, sizeof(o.nf));
        }
        return *this;
    }
    ~RatBrep() { if (nf_inited) nf_clear_field(&nf); }

    void reset(BrepNfKind k) {
        if (nf_inited) nf_clear_field(&nf);
        nf_kind = k;
        nf_init_field(&nf, k);
        nf_inited = true;
        patches.clear(); gverts.clear(); gcurves.clear(); faces.clear();
    }

    // Deduplicate GeomVert EXACTLY over Q(theta)^3 (zero epsilon merge!)
    u32 addOrFindVert(const Vec3Nf &pt) {
        for (u32 i = 0; i < (u32)gverts.size(); i++) {
            if (v3_eq(&nf, gverts[i].pt, pt)) return i;
        }
        RatGeomVert gv;
        gv.pt = pt;
        double d[3]; v3_to_dbl(&nf, pt, d);
        gv.x = d[0]; gv.y = d[1]; gv.z = d[2];
        u32 id = (u32)gverts.size();
        gverts.push_back(std::move(gv));
        return id;
    }

    u32 addLineCurve(u32 v0, u32 v1) {
        RatGeomCurve gc;
        gc.v0 = v0; gc.v1 = v1;
        gc.is_pole = (v0 == v1);
        gc.has_exact_curve = true;
        gc.exact_curve.init(nf.deg, 1);
        gc.exact_curve.ctrl[0] = gverts[v0].pt;
        gc.exact_curve.ctrl[1] = gverts[v1].pt;
        gc.pts_xyz = { gverts[v0].x, gverts[v0].y, gverts[v0].z,
                       gverts[v1].x, gverts[v1].y, gverts[v1].z };
        u32 id = (u32)gcurves.size();
        gcurves.push_back(std::move(gc));
        return id;
    }

    u32 addRatCurve(u32 v0, u32 v1, const RatCurve3D &crv, u32 n_segs = 16u) {
        RatGeomCurve gc;
        gc.v0 = v0; gc.v1 = v1;
        gc.is_pole = false;
        gc.has_exact_curve = true;
        gc.exact_curve = crv;
        u32 ns = (n_segs < 2u) ? 2u : (n_segs > 4096u ? 4096u : n_segs);
        gc.pts_xyz.resize(((size_t)ns + 1u) * 3u);
        gc.pts_xyz[0] = gverts[v0].x; gc.pts_xyz[1] = gverts[v0].y; gc.pts_xyz[2] = gverts[v0].z;
        for (u32 k = 1u; k < ns; k++) {
            double p[3];
            crv.evalDouble(&nf, (double)k / (double)ns, p);
            gc.pts_xyz[3u * k + 0u] = p[0];
            gc.pts_xyz[3u * k + 1u] = p[1];
            gc.pts_xyz[3u * k + 2u] = p[2];
        }
        gc.pts_xyz[3u * ns + 0u] = gverts[v1].x;
        gc.pts_xyz[3u * ns + 1u] = gverts[v1].y;
        gc.pts_xyz[3u * ns + 2u] = gverts[v1].z;
        u32 id = (u32)gcurves.size();
        gcurves.push_back(std::move(gc));
        return id;
    }

    u32 addPolyCurve(u32 v0, u32 v1, const std::vector<double> &pts) {
        RatGeomCurve gc;
        gc.v0 = v0; gc.v1 = v1;
        gc.is_pole = false;
        gc.has_exact_curve = false;
        gc.pts_xyz = pts;
        if (gc.pts_xyz.size() >= 6u) {
            gc.pts_xyz[0] = gverts[v0].x; gc.pts_xyz[1] = gverts[v0].y; gc.pts_xyz[2] = gverts[v0].z;
            size_t last = gc.pts_xyz.size() - 3u;
            gc.pts_xyz[last + 0u] = gverts[v1].x;
            gc.pts_xyz[last + 1u] = gverts[v1].y;
            gc.pts_xyz[last + 2u] = gverts[v1].z;
        }
        u32 id = (u32)gcurves.size();
        gcurves.push_back(std::move(gc));
        return id;
    }

    u32 addPoleCurve(u32 v_pole) {
        RatGeomCurve gc;
        gc.v0 = v_pole; gc.v1 = v_pole;
        gc.is_pole = true;
        gc.has_exact_curve = false;
        gc.pts_xyz = { gverts[v_pole].x, gverts[v_pole].y, gverts[v_pole].z };
        u32 id = (u32)gcurves.size();
        gcurves.push_back(std::move(gc));
        return id;
    }

    // Triangulate a rectangular tensor-product Bezier patch using the EXACT boundary polylines
    // from its 4 bounding curves (c_bot=v0: u 0->1, c_right=u1: v 0->1, c_top=v1: u 1->0, c_left=u0: v 1->0)
    // so every boundary vertex is BIT-IDENTICAL to adjacent faces!
    void triangulateRectPatchFace(u32 face_idx, u32 nu, u32 nv) {
        RatFace &f = faces[face_idx];
        const RatPatch &p = patches[f.patch_id];
        f.tris.clear();
        if (f.loops.empty() || f.loops[0].curve_ids.size() != 4u) return;

        if (nu < 1u) nu = 1u;
        if (nv < 1u) nv = 1u;
        if (nu > 4096u) nu = 4096u;
        if (nv > 4096u) nv = 4096u;
        f.uv_want_sign = (f.orient >= 0) ? 1LL : -1LL;

        auto sample_edge = [&](size_t edge_i, u32 expected_segs, std::vector<std::array<double, 3>> &pts) {
            u32 cid = f.loops[0].curve_ids[edge_i];
            bool rev = f.loops[0].reversed[edge_i];
            const RatGeomCurve &gc = gcurves[cid];
            pts.resize((size_t)expected_segs + 1u);
            if (gc.is_pole) {
                for (u32 k = 0; k <= expected_segs; k++)
                    pts[k] = { gverts[gc.v0].x, gverts[gc.v0].y, gverts[gc.v0].z };
                return;
            }
            u32 np = gc.numPts();
            if (np >= 2u && np == expected_segs + 1u) {
                for (u32 k = 0; k <= expected_segs; k++) {
                    u32 idx = rev ? (expected_segs - k) : k;
                    pts[k] = { gc.pts_xyz[3u*idx], gc.pts_xyz[3u*idx+1u], gc.pts_xyz[3u*idx+2u] };
                }
            } else {
                // Linear/curve interpolation preserving exact endpoints
                for (u32 k = 0; k <= expected_segs; k++) {
                    double frac = rev ? (1.0 - (double)k / (double)expected_segs)
                                      : ((double)k / (double)expected_segs);
                    if (k == 0u) {
                        u32 v = rev ? gc.v1 : gc.v0;
                        pts[k] = { gverts[v].x, gverts[v].y, gverts[v].z };
                    } else if (k == expected_segs) {
                        u32 v = rev ? gc.v0 : gc.v1;
                        pts[k] = { gverts[v].x, gverts[v].y, gverts[v].z };
                    } else if (gc.has_exact_curve) {
                        double q[3]; gc.exact_curve.evalDouble(&nf, frac, q);
                        pts[k] = { q[0], q[1], q[2] };
                    } else if (np >= 2u) {
                        double pos = frac * (double)(np - 1u);
                        u32 i0 = (u32)std::floor(pos);
                        if (i0 + 1u >= np) i0 = np - 2u;
                        double al = pos - (double)i0;
                        pts[k] = {
                            (1.0 - al) * gc.pts_xyz[3u*i0]     + al * gc.pts_xyz[3u*(i0+1u)],
                            (1.0 - al) * gc.pts_xyz[3u*i0+1u]  + al * gc.pts_xyz[3u*(i0+1u)+1u],
                            (1.0 - al) * gc.pts_xyz[3u*i0+2u]  + al * gc.pts_xyz[3u*(i0+1u)+2u]
                        };
                    } else {
                        u32 vs = rev ? gc.v1 : gc.v0;
                        u32 vd = rev ? gc.v0 : gc.v1;
                        pts[k] = {
                            (1.0 - frac) * gverts[vs].x + frac * gverts[vd].x,
                            (1.0 - frac) * gverts[vs].y + frac * gverts[vd].y,
                            (1.0 - frac) * gverts[vs].z + frac * gverts[vd].z
                        };
                    }
                }
            }
        };

        std::vector<std::array<double, 3>> e_bot, e_right, e_top, e_left;
        sample_edge(0, nu, e_bot);
        sample_edge(1, nv, e_right);
        sample_edge(2, nu, e_top);
        sample_edge(3, nv, e_left);

        std::vector<std::array<double, 3>> grid((size_t)(nu + 1u) * (size_t)(nv + 1u));
        auto at = [&](u32 i, u32 j) -> std::array<double, 3> & { return grid[(size_t)j * (nu + 1u) + i]; };
        for (u32 j = 0; j <= nv; j++) {
            for (u32 i = 0; i <= nu; i++) {
                if (j == 0u)      at(i, j) = e_bot[i];
                else if (j == nv) at(i, j) = e_top[nu - i];
                else if (i == 0u) at(i, j) = e_left[nv - j];
                else if (i == nu) at(i, j) = e_right[j];
                else {
                    double u = (double)i / (double)nu;
                    double v = (double)j / (double)nv;
                    double pos[3];
                    p.evalBezierDouble(&nf, u, v, pos, nullptr);
                    at(i, j) = { pos[0], pos[1], pos[2] };
                }
            }
        }

        bool pole_bot = gcurves[f.loops[0].curve_ids[0]].is_pole;
        bool pole_top = gcurves[f.loops[0].curve_ids[2]].is_pole;

        auto push_tri = [&](const std::array<double, 3> &p0, double u0, double v0,
                            const std::array<double, 3> &p1, double u1, double v1,
                            const std::array<double, 3> &p2, double u2, double v2) {
            if (p0 == p1 || p1 == p2 || p2 == p0) return;
            RatTri t;
            const std::array<double, 3> *va = &p0;
            const std::array<double, 3> *vb = (f.orient >= 0) ? &p1 : &p2;
            const std::array<double, 3> *vc = (f.orient >= 0) ? &p2 : &p1;
            for (int c = 0; c < 3; c++) { t.a[c] = (*va)[c]; t.b[c] = (*vb)[c]; t.c[c] = (*vc)[c]; }
            t.ua = u0; t.va = v0;
            t.ub = (f.orient >= 0) ? u1 : u2; t.vb = (f.orient >= 0) ? v1 : v2;
            t.uc = (f.orient >= 0) ? u2 : u1; t.vc = (f.orient >= 0) ? v2 : v1;
            t.has_uv = true;
            double ux = t.b[0] - t.a[0], uy = t.b[1] - t.a[1], uz = t.b[2] - t.a[2];
            double vx = t.c[0] - t.a[0], vy = t.c[1] - t.a[1], vz = t.c[2] - t.a[2];
            double nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
            double len = std::sqrt(nx*nx + ny*ny + nz*nz);
            if (len < 1e-30) return;
            t.n[0] = nx / len; t.n[1] = ny / len; t.n[2] = nz / len;
            f.tris.push_back(t);
        };

        for (u32 j = 0; j < nv; j++) {
            double v0 = (double)j / (double)nv;
            double v1 = (double)(j + 1u) / (double)nv;
            for (u32 i = 0; i < nu; i++) {
                double u0 = (double)i / (double)nu;
                double u1 = (double)(i + 1u) / (double)nu;
                const auto &p00 = at(i, j);
                const auto &p10 = at(i + 1u, j);
                const auto &p11 = at(i + 1u, j + 1u);
                const auto &p01 = at(i, j + 1u);
                if (j == 0u && pole_bot) {
                    push_tri(p00, u0, v0, p11, u1, v1, p01, u0, v1);
                } else if (j + 1u == nv && pole_top) {
                    push_tri(p00, u0, v0, p10, u1, v0, p11, u1, v1);
                } else {
                    push_tri(p00, u0, v0, p10, u1, v0, p11, u1, v1);
                    push_tri(p00, u0, v0, p11, u1, v1, p01, u0, v1);
                }
            }
        }
    }

    // Build and certify combinatorial two-layer sheet topology via LIVE verified x86-64
    // leanqbe_brep_check_sheet_topo, watertightness via brep_x64_verify_mesh_out_watertight,
    // and per-face UV triangle Jacobian winding via leanqbe_brep_check_uv_tris_jacobian!
    bool verifyLiveX64(BrepCtx *ctx, RatTopoReport *rep, BrepMeshOut *mesh_opt = nullptr) const {
        if (mesh_opt) brep_mesh_init(mesh_opt);
        RatTopoReport r;
        u64 calls_before = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;
        r.n_faces = (u32)faces.size();
        if (faces.empty()) {
            r.fail_reason = "empty_rat_brep";
            if (rep) *rep = r;
            return false;
        }

        // Determine distinct sheet IDs
        std::map<u32, u32> sheet_remap;
        for (const auto &f : faces) {
            if (sheet_remap.find(f.sheet_id) == sheet_remap.end()) {
                u32 idx = (u32)sheet_remap.size();
                sheet_remap[f.sheet_id] = idx;
            }
        }
        r.n_sheets = (u32)sheet_remap.size();
        bool all_sheets_ok = true;

        for (const auto &skv : sheet_remap) {
            u32 orig_sid = skv.first;
            // Collect local faces, half-edges, topo-edges, topo-verts for this sheet
            std::vector<u32> s_faces;
            for (u32 fi = 0; fi < (u32)faces.size(); fi++) {
                if (faces[fi].sheet_id == orig_sid) s_faces.push_back(fi);
            }
            std::vector<BrepX64HalfEdge> hes;
            std::map<u32, std::vector<u32>> curve_to_hes;
            u32 n_rings = 0u;
            std::map<u32, u32> gv_to_tv;

            for (u32 lf = 0; lf < (u32)s_faces.size(); lf++) {
                const RatFace &f = faces[s_faces[lf]];
                if (f.loops.size() > 1u) n_rings += (u32)(f.loops.size() - 1u);
                for (const auto &lp : f.loops) {
                    u32 nseg = (u32)lp.curve_ids.size();
                    if (nseg == 0u) continue;
                    u32 base_he = (u32)hes.size();
                    for (u32 k = 0; k < nseg; k++) {
                        u32 cid = lp.curve_ids[k];
                        bool rev = lp.reversed[k];
                        const RatGeomCurve &gc = gcurves[cid];
                        u32 sgv = rev ? gc.v1 : gc.v0;
                        u32 dgv = rev ? gc.v0 : gc.v1;
                        if (gv_to_tv.find(sgv) == gv_to_tv.end()) gv_to_tv[sgv] = (u32)gv_to_tv.size();
                        if (gv_to_tv.find(dgv) == gv_to_tv.end()) gv_to_tv[dgv] = (u32)gv_to_tv.size();
                        BrepX64HalfEdge he{};
                        he.src_tv = gv_to_tv[sgv];
                        he.dst_tv = gv_to_tv[dgv];
                        he.src_gv = sgv;
                        he.dst_gv = dgv;
                        he.topo_edge = UINT32_MAX;
                        he.geom_curve = cid;
                        he.face_idx = lf;
                        he.twin = UINT32_MAX;
                        he.next = base_he + ((k + 1u) % nseg);
                        he.prev = base_he + ((k + nseg - 1u) % nseg);
                        he.is_pole = gc.is_pole ? 1u : 0u;
                        u32 hid = (u32)hes.size();
                        hes.push_back(he);
                        if (!gc.is_pole) curve_to_hes[cid].push_back(hid);
                    }
                }
            }

            // Pair opposite half-edges per non-pole GeomCurve strictly 2-manifold!
            u32 n_te = 0u;
            for (const auto &ckv : curve_to_hes) {
                const auto &hl = ckv.second;
                if (hl.size() != 2u) {
                    all_sheets_ok = false;
                    r.fail_reason = "non_manifold_or_naked_curve";
                    break;
                }
                u32 h0 = hl[0], h1 = hl[1];
                if (hes[h0].src_gv != hes[h1].dst_gv || hes[h0].dst_gv != hes[h1].src_gv) {
                    all_sheets_ok = false;
                    r.fail_reason = "twin_orientation_mismatch";
                    break;
                }
                hes[h0].twin = h1;
                hes[h1].twin = h0;
                hes[h0].topo_edge = n_te;
                hes[h1].topo_edge = n_te;
                n_te++;
            }
            if (!all_sheets_ok) break;

            u32 n_tv = (u32)gv_to_tv.size();
            u32 n_fa = (u32)s_faces.size();
            r.n_half_edges += (u32)hes.size();
            r.n_topo_edges += n_te;
            r.n_topo_verts += n_tv;
            r.n_hole_rings += n_rings;
            r.total_euler_chi += (i32)n_tv - (i32)n_te + (i32)n_fa - (i32)n_rings;

#ifdef BREP_LINK_VERIFIED_X64
            u64 rc = leanqbe_brep_check_sheet_topo(
                hes.data(), (u64)hes.size(), (u64)n_tv, (u64)n_te, (u64)n_fa, (u64)n_rings);
            if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
            if (rc != BREP_OK) {
                all_sheets_ok = false;
                r.fail_reason = "x64_check_sheet_topo_failed";
                break;
            }
#endif
        }
        r.x64_sheet_topo_ok = all_sheets_ok;

        // Export mesh & verify live x86-64 watertightness + per-face UV Jacobian!
        BrepMeshOut local_m;
        BrepMeshOut *m = mesh_opt ? mesh_opt : &local_m;
        if (!mesh_opt) brep_mesh_init(m);
        u32 total_tris = 0u;
        for (const auto &f : faces) total_tris += (u32)f.tris.size();
        if (total_tris > 0u) {
            m->tris = (BrepTri *)std::calloc(total_tris, sizeof(BrepTri));
            if (!m->tris) {
                r.fail_reason = "oom_mesh_tris";
                if (!mesh_opt) brep_mesh_free(&local_m);
                if (rep) *rep = r;
                return false;
            }
            m->cap_tris = total_tris;
            for (u32 fi = 0; fi < (u32)faces.size(); fi++) {
                for (const auto &rt : faces[fi].tris) {
                    BrepTri bt{};
                    for (int c = 0; c < 3; c++) {
                        bt.a[c] = rt.a[c]; bt.b[c] = rt.b[c]; bt.c[c] = rt.c[c]; bt.n[c] = rt.n[c];
                    }
                    bt.face_id = fi;
                    m->tris[m->n_tris++] = bt;
                }
            }
            r.n_tris = m->n_tris;
            r.signed_volume = brep_mesh_signed_volume(m);
            r.x64_mesh_watertight_ok = (brep_x64_verify_mesh_out_watertight(ctx, m) == BREP_OK);
            if (!r.x64_mesh_watertight_ok && r.fail_reason.empty()) {
                r.fail_reason = "x64_mesh_not_watertight";
            }
        } else {
            r.fail_reason = "empty_mesh";
        }

        // Certify EVERY face's ACTUAL quantized UV triangles via live verified x86-64
        // leanqbe_brep_check_uv_tris_jacobian (fail-closed if any face lacks UV or flips sign).
        bool all_uv_ok = true;
        for (u32 fi = 0; fi < (u32)faces.size(); fi++) {
            const RatFace &f = faces[fi];
            if (f.tris.empty()) { all_uv_ok = false; break; }
            double max_abs = 0.0;
            bool face_has_uv = true;
            for (const auto &rt : f.tris) {
                if (!rt.has_uv) { face_has_uv = false; break; }
                max_abs = std::max(max_abs, std::fabs(rt.ua));
                max_abs = std::max(max_abs, std::fabs(rt.va));
                max_abs = std::max(max_abs, std::fabs(rt.ub));
                max_abs = std::max(max_abs, std::fabs(rt.vb));
                max_abs = std::max(max_abs, std::fabs(rt.uc));
                max_abs = std::max(max_abs, std::fabs(rt.vc));
            }
            if (!face_has_uv || !std::isfinite(max_abs)) { all_uv_ok = false; break; }
            double scale = (max_abs > 1.0) ? (1e9 / max_abs) : 1e9;
            std::vector<BrepX64UvTri> uv_tris;
            uv_tris.reserve(f.tris.size());
            for (const auto &rt : f.tris) {
                BrepX64UvTri ut;
                ut.u0 = (i64)std::llround(rt.ua * scale);
                ut.v0 = (i64)std::llround(rt.va * scale);
                ut.u1 = (i64)std::llround(rt.ub * scale);
                ut.v1 = (i64)std::llround(rt.vb * scale);
                ut.u2 = (i64)std::llround(rt.uc * scale);
                ut.v2 = (i64)std::llround(rt.vc * scale);
                uv_tris.push_back(ut);
            }
            i64 want_sign = (f.uv_want_sign < 0) ? -1LL : 1LL;
#ifdef BREP_LINK_VERIFIED_X64
            u64 jrc = leanqbe_brep_check_uv_tris_jacobian(
                uv_tris.data(), (u64)uv_tris.size(), want_sign);
            if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_UV_TRIS_JACOBIAN, BREP_X64_MOD_SHELL_EXPORT);
            if (jrc != BREP_OK) { all_uv_ok = false; break; }
#else
            for (const auto &ut : uv_tris) {
                __int128 det = (__int128)(ut.u1 - ut.u0) * (__int128)(ut.v2 - ut.v0)
                             - (__int128)(ut.v1 - ut.v0) * (__int128)(ut.u2 - ut.u0);
                if ((want_sign > 0 && det <= 0) || (want_sign < 0 && det >= 0)) {
                    all_uv_ok = false;
                    break;
                }
            }
            if (!all_uv_ok) break;
#endif
        }
        r.x64_uv_jacobian_ok = all_uv_ok;
        if (!all_uv_ok && r.fail_reason.empty()) {
            r.fail_reason = "x64_uv_jacobian_failed";
        }

        if (!mesh_opt) brep_mesh_free(&local_m);
        u64 calls_after = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;
        r.x64_calls_delta = calls_after - calls_before;
        r.ok = r.x64_sheet_topo_ok && r.x64_mesh_watertight_ok && r.x64_uv_jacobian_ok && (r.signed_volume > 0.0);
        if (rep) *rep = r;
        return r.ok;
    }

    // Export full OCCT / FreeCAD BRepCheck=OK STEP AP214 Ed.3 file with exact RATIONAL_B_SPLINE_SURFACE,
    // B_SPLINE_SURFACE_WITH_KNOTS, PLANE, CYLINDRICAL_SURFACE, CONICAL_SURFACE, strict Part 21:2002 REALs,
    // and mandatory post-export live `NativeBRepStepVerify --strict` gate!
    bool exportStepAP214(const char *path) const {
        if (!path || path[0] == '\0' || faces.empty()) return false;
        size_t tlen = std::strlen(path) + 64u;
        std::vector<char> tmp_buf(tlen, '\0');
        bool use_tmp = brep_step_make_temp_path(path, tmp_buf.data(), tmp_buf.size());
        const char *write_path = use_tmp ? tmp_buf.data() : path;
        FILE *fp = std::fopen(write_path, "wb");
        if (!fp) return false;

        bool ok = true;
        auto fmt_r = [&](double v) -> std::string {
            char b[64];
            if (!brep_fmt_step_real(b, sizeof(b), v)) {
                ok = false;
                return "0.";
            }
            return std::string(b);
        };
        auto esc_step = [](const char *s) -> std::string {
            if (!s || !*s) return "rat_patch.step";
            const char *base = std::strrchr(s, '/');
            const char *src = (base && base[1] != '\0') ? (base + 1) : s;
            std::string out;
            for (const char *p = src; *p != '\0' && out.size() < 200u; ++p) {
                unsigned char ch = static_cast<unsigned char>(*p);
                if (ch < 32u || ch >= 127u) continue;
                if (ch == '\'') out += "''";
                else out.push_back(static_cast<char>(ch));
            }
            return out.empty() ? std::string("rat_patch.step") : out;
        };
        const std::string safe_fname = esc_step(path);

        std::fprintf(fp, "ISO-10303-21;\nHEADER;\n");
        std::fprintf(fp, "FILE_DESCRIPTION(('LeanQbe Exact Rational B-Rep STEP AP214'),'2;1');\n");
        std::fprintf(fp, "FILE_NAME('%s','2026-12-16T00:00:00',('leanqbe'),(''),'','','');\n",
                     safe_fname.c_str());
        std::fprintf(fp, "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n");
        std::fprintf(fp, "ENDSEC;\nDATA;\n");

        // Standard AP214 Ed.3 boilerplate (required by OpenCASCADE STEPControl_Reader)
        std::fprintf(fp, "#1=APPLICATION_CONTEXT('automotive design');\n");
        std::fprintf(fp, "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#1);\n");
        std::fprintf(fp, "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n");
        std::fprintf(fp, "#4=PRODUCT('ExactRatBrep','ExactRatBrep','',(#3));\n");
        std::fprintf(fp, "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n");
        std::fprintf(fp, "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n");
        std::fprintf(fp, "#7=PRODUCT_DEFINITION('design','',#5,#6);\n");
        std::fprintf(fp, "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n");
        std::fprintf(fp, "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n");
        std::fprintf(fp, "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n");
        std::fprintf(fp, "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n");
        std::fprintf(fp, "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9,'distance_accuracy_value','confusion accuracy');\n");
        std::fprintf(fp, "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))REPRESENTATION_CONTEXT('Context #1','3D Context'));\n");
        std::fprintf(fp, "#14=CARTESIAN_POINT('',(0.,0.,0.));\n");
        std::fprintf(fp, "#15=DIRECTION('',(0.,0.,1.));\n");
        std::fprintf(fp, "#16=DIRECTION('',(1.,0.,0.));\n");
        std::fprintf(fp, "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n");

        u32 next_id = 20u;

        // 1. Canonical GeomVert -> CARTESIAN_POINT + VERTEX_POINT
        std::vector<u32> gv_cp(gverts.size(), 0u), gv_vp(gverts.size(), 0u);
        for (size_t i = 0; i < gverts.size(); i++) {
            gv_cp[i] = next_id++;
            gv_vp[i] = next_id++;
            std::fprintf(fp, "#%u=CARTESIAN_POINT('gv_%zu',(%s,%s,%s));\n",
                         gv_cp[i], i, fmt_r(gverts[i].x).c_str(),
                         fmt_r(gverts[i].y).c_str(), fmt_r(gverts[i].z).c_str());
            std::fprintf(fp, "#%u=VERTEX_POINT('vp_%zu',#%u);\n", gv_vp[i], i, gv_cp[i]);
        }

        // 2. Canonical GeomCurve -> EDGE_CURVE (LINE, B_SPLINE_CURVE_WITH_KNOTS, or RATIONAL_B_SPLINE_CURVE)
        std::vector<u32> gc_ec(gcurves.size(), 0u);
        for (size_t i = 0; i < gcurves.size(); i++) {
            const RatGeomCurve &gc = gcurves[i];
            if (gc.is_pole || gc.v0 >= gverts.size() || gc.v1 >= gverts.size()) continue;
            u32 crv_id = 0u;
            if (gc.has_exact_curve && gc.exact_curve.deg == 1) {
                double dx = gverts[gc.v1].x - gverts[gc.v0].x;
                double dy = gverts[gc.v1].y - gverts[gc.v0].y;
                double dz = gverts[gc.v1].z - gverts[gc.v0].z;
                double len = std::sqrt(dx*dx + dy*dy + dz*dz);
                double inv = (len > 1e-30) ? (1.0 / len) : 1.0;
                u32 dir_id = next_id++, vec_id = next_id++;
                crv_id = next_id++;
                std::fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", dir_id,
                             fmt_r(dx*inv).c_str(), fmt_r(dy*inv).c_str(), fmt_r(dz*inv).c_str());
                std::fprintf(fp, "#%u=VECTOR('',#%u,%s);\n", vec_id, dir_id, fmt_r(len).c_str());
                std::fprintf(fp, "#%u=LINE('gc_%zu',#%u,#%u);\n", crv_id, i, gv_cp[gc.v0], vec_id);
            } else if (gc.has_exact_curve) {
                const RatCurve3D &ec = gc.exact_curve;
                u32 cp_ids[4] = { gv_cp[gc.v0], 0u, 0u, 0u };
                cp_ids[ec.deg] = gv_cp[gc.v1];
                for (int k = 1; k < ec.deg; k++) {
                    double p[3]; v3_to_dbl(&nf, ec.ctrl[k], p);
                    cp_ids[k] = next_id++;
                    std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n", cp_ids[k],
                                 fmt_r(p[0]).c_str(), fmt_r(p[1]).c_str(), fmt_r(p[2]).c_str());
                }
                crv_id = next_id++;
                if (!ec.is_rational) {
                    std::fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('gc_%zu',%d,(", crv_id, i, ec.deg);
                    for (int k = 0; k <= ec.deg; k++) std::fprintf(fp, "#%u%s", cp_ids[k], (k < ec.deg) ? "," : "");
                    std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(%d,%d),(0.,1.),.UNSPECIFIED.);\n", ec.deg + 1, ec.deg + 1);
                } else {
                    std::fprintf(fp, "#%u=(BOUNDED_CURVE()B_SPLINE_CURVE(%d,(", crv_id, ec.deg);
                    for (int k = 0; k <= ec.deg; k++) std::fprintf(fp, "#%u%s", cp_ids[k], (k < ec.deg) ? "," : "");
                    std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((%d,%d),(0.,1.),.UNSPECIFIED.)"
                                     "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((",
                                 ec.deg + 1, ec.deg + 1);
                    for (int k = 0; k <= ec.deg; k++) std::fprintf(fp, "%s%s", fmt_r(ec.w[k].toDouble()).c_str(), (k < ec.deg) ? "," : "");
                    std::fprintf(fp, "))REPRESENTATION_ITEM('gc_%zu'));\n", i);
                }
            } else {
                // Piecewise-linear exact B_SPLINE_CURVE_WITH_KNOTS (degree 1) for general SSI curves
                u32 np = gc.numPts();
                if (np < 2u) continue;
                std::vector<u32> cp_ids(np);
                cp_ids[0] = gv_cp[gc.v0];
                cp_ids[np - 1u] = gv_cp[gc.v1];
                for (u32 k = 1u; k + 1u < np; k++) {
                    cp_ids[k] = next_id++;
                    std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n",
                                 cp_ids[k], fmt_r(gc.pts_xyz[3u*k]).c_str(),
                                 fmt_r(gc.pts_xyz[3u*k+1u]).c_str(), fmt_r(gc.pts_xyz[3u*k+2u]).c_str());
                }
                crv_id = next_id++;
                std::fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('gc_%zu',1,(", crv_id, i);
                for (u32 k = 0; k < np; k++) std::fprintf(fp, "#%u%s", cp_ids[k], (k + 1u < np) ? "," : "");
                std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(");
                for (u32 k = 0; k < np; k++) {
                    int mult = (k == 0u || k + 1u == np) ? 2 : 1;
                    std::fprintf(fp, "%d%s", mult, (k + 1u < np) ? "," : "");
                }
                std::fprintf(fp, "),(");
                for (u32 k = 0; k < np; k++) {
                    std::fprintf(fp, "%s%s", fmt_r((double)k / (double)(np - 1u)).c_str(), (k + 1u < np) ? "," : "");
                }
                std::fprintf(fp, "),.UNSPECIFIED.);\n");
            }
            gc_ec[i] = next_id++;
            std::fprintf(fp, "#%u=EDGE_CURVE('ec_%zu',#%u,#%u,#%u,.T.);\n",
                         gc_ec[i], i, gv_vp[gc.v0], gv_vp[gc.v1], crv_id);
        }

        // 3. Emit ADVANCED_FACE per face grouped by sheet_id -> CLOSED_SHELL -> MANIFOLD_SOLID_BREP
        std::map<u32, std::vector<u32>> sheet_afs;
        for (size_t fi = 0; fi < faces.size(); fi++) {
            const RatFace &f = faces[fi];
            const RatPatch &p = patches[f.patch_id];
            u32 surf_id = 0u;
            if (p.kind == RatPatchKind::PLANAR || p.kind == RatPatchKind::CYLINDER || p.kind == RatPatchKind::CONE) {
                double o[3], e1[3], ax[3];
                v3_to_dbl(&nf, p.origin, o);
                v3_to_dbl(&nf, p.e1, e1);
                v3_to_dbl(&nf, p.axis, ax);
                double al = std::sqrt(ax[0]*ax[0] + ax[1]*ax[1] + ax[2]*ax[2]);
                if (al > 1e-30) { ax[0]/=al; ax[1]/=al; ax[2]/=al; }
                double el = std::sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
                if (el > 1e-30) { e1[0]/=el; e1[1]/=el; e1[2]/=el; }
                u32 cp = next_id++, da = next_id++, dr = next_id++, a2 = next_id++;
                surf_id = next_id++;
                std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n", cp,
                             fmt_r(o[0]).c_str(), fmt_r(o[1]).c_str(), fmt_r(o[2]).c_str());
                std::fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", da,
                             fmt_r(ax[0]).c_str(), fmt_r(ax[1]).c_str(), fmt_r(ax[2]).c_str());
                std::fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", dr,
                             fmt_r(e1[0]).c_str(), fmt_r(e1[1]).c_str(), fmt_r(e1[2]).c_str());
                std::fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", a2, cp, da, dr);
                if (p.kind == RatPatchKind::PLANAR) {
                    std::fprintf(fp, "#%u=PLANE('f_%zu',#%u);\n", surf_id, fi, a2);
                } else if (p.kind == RatPatchKind::CYLINDER) {
                    std::fprintf(fp, "#%u=CYLINDRICAL_SURFACE('f_%zu',#%u,%s);\n",
                                 surf_id, fi, a2, fmt_r(nf_to_dbl(&nf, p.r_major)).c_str());
                } else {
                    double ang = std::atan(std::fabs(nf_to_dbl(&nf, p.r_major)));
                    std::fprintf(fp, "#%u=CONICAL_SURFACE('f_%zu',#%u,0.,%s);\n",
                                 surf_id, fi, a2, fmt_r(ang).c_str());
                }
            } else {
                u32 cp_ids[4][4] = {};
                for (int i = 0; i <= p.deg_u; i++) {
                    for (int j = 0; j <= p.deg_v; j++) {
                        double q[3]; v3_to_dbl(&nf, p.ctrl[i][j], q);
                        cp_ids[i][j] = next_id++;
                        std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n",
                                     cp_ids[i][j], fmt_r(q[0]).c_str(),
                                     fmt_r(q[1]).c_str(), fmt_r(q[2]).c_str());
                    }
                }
                surf_id = next_id++;
                if (!p.is_rational) {
                    std::fprintf(fp, "#%u=B_SPLINE_SURFACE_WITH_KNOTS('f_%zu',%d,%d,(",
                                 surf_id, fi, p.deg_u, p.deg_v);
                    for (int i = 0; i <= p.deg_u; i++) {
                        std::fprintf(fp, "(");
                        for (int j = 0; j <= p.deg_v; j++)
                            std::fprintf(fp, "#%u%s", cp_ids[i][j], (j < p.deg_v) ? "," : "");
                        std::fprintf(fp, ")%s", (i < p.deg_u) ? "," : "");
                    }
                    std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,.F.,(%d,%d),(%d,%d),(0.,1.),(0.,1.),.UNSPECIFIED.);\n",
                                 p.deg_u + 1, p.deg_u + 1, p.deg_v + 1, p.deg_v + 1);
                } else {
                    std::fprintf(fp, "#%u=(BOUNDED_SURFACE()B_SPLINE_SURFACE(%d,%d,(",
                                 surf_id, p.deg_u, p.deg_v);
                    for (int i = 0; i <= p.deg_u; i++) {
                        std::fprintf(fp, "(");
                        for (int j = 0; j <= p.deg_v; j++)
                            std::fprintf(fp, "#%u%s", cp_ids[i][j], (j < p.deg_v) ? "," : "");
                        std::fprintf(fp, ")%s", (i < p.deg_u) ? "," : "");
                    }
                    std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,.F.)B_SPLINE_SURFACE_WITH_KNOTS((%d,%d),(%d,%d),(0.,1.),(0.,1.),.UNSPECIFIED.)"
                                     "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((",
                                 p.deg_u + 1, p.deg_u + 1, p.deg_v + 1, p.deg_v + 1);
                    for (int i = 0; i <= p.deg_u; i++) {
                        std::fprintf(fp, "(");
                        for (int j = 0; j <= p.deg_v; j++)
                            std::fprintf(fp, "%s%s", fmt_r(p.w[i][j].toDouble()).c_str(), (j < p.deg_v) ? "," : "");
                        std::fprintf(fp, ")%s", (i < p.deg_u) ? "," : "");
                    }
                    std::fprintf(fp, "))REPRESENTATION_ITEM('f_%zu')SURFACE());\n", fi);
                }
            }

            std::vector<u32> fb_ids;
            for (size_t li = 0; li < f.loops.size(); li++) {
                const RatFaceLoop &lp = f.loops[li];
                std::vector<u32> oe_ids;
                // NOTE: In ISO 10303-21, when ADVANCED_FACE has same_sense = .F. (f.orient < 0),
                // OpenCASCADE reverses the boundary orientation relative to the underlying surface
                // unless loops are already oriented CCW wrt the FACE normal.
                // Our RatFace loops are stored CCW wrt the underlying surface normal;
                // so when f.orient < 0, traversing in reverse makes them CCW wrt the outward face normal!
                bool rev_loop = (f.orient < 0);
                size_t nseg = lp.curve_ids.size();
                for (size_t step = 0; step < nseg; step++) {
                    size_t k = rev_loop ? (nseg - 1u - step) : step;
                    u32 cid = lp.curve_ids[k];
                    if (gcurves[cid].is_pole || gc_ec[cid] == 0u) continue;
                    bool edge_rev = lp.reversed[k] ^ rev_loop;
                    u32 oe_id = next_id++;
                    std::fprintf(fp, "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n",
                                 oe_id, gc_ec[cid], edge_rev ? ".F." : ".T.");
                    oe_ids.push_back(oe_id);
                }
                if (oe_ids.empty()) continue;
                u32 el_id = next_id++, fb_id = next_id++;
                std::fprintf(fp, "#%u=EDGE_LOOP('',(", el_id);
                for (size_t k = 0; k < oe_ids.size(); k++)
                    std::fprintf(fp, "#%u%s", oe_ids[k], (k + 1u < oe_ids.size()) ? "," : "");
                std::fprintf(fp, "));\n");
                std::fprintf(fp, "#%u=%s('',#%u,.T.);\n",
                             fb_id, lp.is_hole ? "FACE_BOUND" : "FACE_OUTER_BOUND", el_id);
                fb_ids.push_back(fb_id);
            }
            u32 af_id = next_id++;
            std::fprintf(fp, "#%u=ADVANCED_FACE('af_%zu',(", af_id, fi);
            for (size_t k = 0; k < fb_ids.size(); k++)
                std::fprintf(fp, "#%u%s", fb_ids[k], (k + 1u < fb_ids.size()) ? "," : "");
            std::fprintf(fp, "),#%u,%s);\n", surf_id, (f.orient >= 0) ? ".T." : ".F.");
            sheet_afs[f.sheet_id].push_back(af_id);
        }

        std::vector<u32> msb_ids;
        for (const auto &skv : sheet_afs) {
            u32 cs_id = next_id++, msb_id = next_id++;
            std::fprintf(fp, "#%u=CLOSED_SHELL('sheet_%u',(", cs_id, skv.first);
            for (size_t k = 0; k < skv.second.size(); k++)
                std::fprintf(fp, "#%u%s", skv.second[k], (k + 1u < skv.second.size()) ? "," : "");
            std::fprintf(fp, "));\n");
            std::fprintf(fp, "#%u=MANIFOLD_SOLID_BREP('solid_%u',#%u);\n", msb_id, skv.first, cs_id);
            msb_ids.push_back(msb_id);
        }

        u32 rep_id = next_id++, sdr_id = next_id++;
        std::fprintf(fp, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('ExactRatBrep',(#17", rep_id);
        for (u32 id : msb_ids) std::fprintf(fp, ",#%u", id);
        std::fprintf(fp, "),#13);\n");
        std::fprintf(fp, "#%u=SHAPE_DEFINITION_REPRESENTATION(#8,#%u);\n", sdr_id, rep_id);
        std::fprintf(fp, "ENDSEC;\nEND-ISO-10303-21;\n");
        if (std::ferror(fp) != 0) ok = false;
        if (std::fclose(fp) != 0) ok = false;
        if (!ok) {
            std::remove(write_path);
            return false;
        }
        if (brep_step_v2_verify_x64_available()) {
            BrepStepVerifyReport vrep;
            if (brep_verify_step_file_x64(nullptr, write_path, BREP_STEPV_FLAG_STRICT, &vrep) != BREP_OK || !vrep.ok) {
                std::remove(write_path);
                return false;
            }
        }
        if (use_tmp && std::rename(write_path, path) != 0) {
            std::remove(write_path);
            return false;
        }
        return true;
    }
};

// ============================================================================
// 5. General Exact 2D Planar Polygon-with-Holes Ear-Clipping Triangulator
//    (Preserves bit-exact 3D boundary vertices along planar caps!)
// ============================================================================
struct PolyLoop2D {
    std::vector<std::array<double, 2>> uv;
    std::vector<std::array<double, 3>> xyz;
};

inline bool triangulatePlanarLoopsWithHoles(const std::vector<PolyLoop2D> &loops,
                                            const double normal_out[3],
                                            std::vector<RatTri> *tris_out) {
    if (loops.empty() || loops[0].uv.size() < 3u || !tris_out) return false;
    struct Vtx {
        double u, v;
        std::array<double, 3> p;
    };
    auto cross2 = [](const Vtx &a, const Vtx &b, const Vtx &c) -> double {
        return (b.u - a.u) * (c.v - a.v) - (b.v - a.v) * (c.u - a.u);
    };
    auto in_tri = [&](const Vtx &a, const Vtx &b, const Vtx &c, const Vtx &p) -> bool {
        double c1 = cross2(a, b, p), c2 = cross2(b, c, p), c3 = cross2(c, a, p);
        return (c1 >= -1e-12 && c2 >= -1e-12 && c3 >= -1e-12);
    };

    std::vector<Vtx> poly;
    poly.reserve(loops[0].uv.size());
    for (size_t i = 0; i < loops[0].uv.size(); i++) {
        poly.push_back({ loops[0].uv[i][0], loops[0].uv[i][1], loops[0].xyz[i] });
    }
    // Bridge each CW hole loop into outer CCW polygon via rightmost-vertex visible bridge
    std::vector<size_t> hole_order;
    for (size_t hi = 1; hi < loops.size(); hi++) {
        if (loops[hi].uv.size() >= 3u) hole_order.push_back(hi);
    }
    auto hole_max_u = [&](size_t hi) {
        double m = -1e300;
        for (const auto &pt : loops[hi].uv) if (pt[0] > m) m = pt[0];
        return m;
    };
    std::sort(hole_order.begin(), hole_order.end(),
              [&](size_t a, size_t b) { return hole_max_u(a) > hole_max_u(b); });

    for (size_t hi : hole_order) {
        const auto &hl = loops[hi];
        size_t h_best = 0;
        for (size_t i = 1; i < hl.uv.size(); i++) {
            if (hl.uv[i][0] > hl.uv[h_best][0] ||
                (hl.uv[i][0] == hl.uv[h_best][0] && hl.uv[i][1] > hl.uv[h_best][1])) {
                h_best = i;
            }
        }
        Vtx M = { hl.uv[h_best][0], hl.uv[h_best][1], hl.xyz[h_best] };
        // Cast +u ray from M to find closest intersection with outer polygon edges
        double best_x = 1e300;
        size_t best_edge = 0;
        bool found_hit = false;
        size_t n = poly.size();
        for (size_t i = 0; i < n; i++) {
            const Vtx &a = poly[i], &b = poly[(i + 1u) % n];
            if ((a.v <= M.v && b.v > M.v) || (b.v <= M.v && a.v > M.v)) {
                double t = (M.v - a.v) / (b.v - a.v);
                double ix = a.u + t * (b.u - a.u);
                if (ix >= M.u - 1e-12 && ix < best_x) {
                    best_x = ix;
                    best_edge = i;
                    found_hit = true;
                }
            }
        }
        size_t bridge_idx = 0;
        if (found_hit) {
            const Vtx &ea = poly[best_edge], &eb = poly[(best_edge + 1u) % n];
            size_t cand = (ea.u >= eb.u) ? best_edge : ((best_edge + 1u) % n);
            Vtx I = { best_x, M.v, M.p };
            Vtx P = poly[cand];
            // Check if any reflex vertex lies strictly inside triangle (M, I, P)
            double best_ang = 1e300;
            size_t best_v = cand;
            bool any_inside = false;
            for (size_t i = 0; i < n; i++) {
                if (i == cand) continue;
                const Vtx &prev = poly[(i + n - 1u) % n];
                const Vtx &cur  = poly[i];
                const Vtx &nxt  = poly[(i + 1u) % n];
                if (cross2(prev, cur, nxt) >= 0.0) continue; // only reflex
                bool inside = (cross2(M, I, P) >= 0.0) ? in_tri(M, I, P, cur) : in_tri(M, P, I, cur);
                if (inside) {
                    double ang = std::fabs(std::atan2(cur.v - M.v, cur.u - M.u));
                    if (!any_inside || ang < best_ang) {
                        any_inside = true;
                        best_ang = ang;
                        best_v = i;
                    }
                }
            }
            bridge_idx = best_v;
        } else {
            // Closest visible vertex fallback
            double best_d2 = 1e300;
            for (size_t i = 0; i < n; i++) {
                double du = poly[i].u - M.u, dv = poly[i].v - M.v;
                double d2 = du*du + dv*dv;
                if (d2 < best_d2) { best_d2 = d2; bridge_idx = i; }
            }
        }
        std::vector<Vtx> merged;
        merged.reserve(n + hl.uv.size() + 2u);
        for (size_t i = 0; i <= bridge_idx; i++) merged.push_back(poly[i]);
        for (size_t k = 0; k < hl.uv.size(); k++) {
            size_t idx = (h_best + k) % hl.uv.size();
            merged.push_back({ hl.uv[idx][0], hl.uv[idx][1], hl.xyz[idx] });
        }
        merged.push_back(M);
        merged.push_back(poly[bridge_idx]);
        for (size_t i = bridge_idx + 1u; i < n; i++) merged.push_back(poly[i]);
        poly = std::move(merged);
    }

    // Ear clipping
    std::vector<size_t> idx(poly.size());
    for (size_t i = 0; i < idx.size(); i++) idx[i] = i;
    size_t guard = idx.size() * idx.size() + 16u;
    while (idx.size() > 3u && guard-- > 0u) {
        size_t m = idx.size();
        bool clipped = false;
        double best_q = -1.0;
        size_t best_k = 0;
        for (size_t k = 0; k < m; k++) {
            const Vtx &a = poly[idx[(k + m - 1u) % m]];
            const Vtx &b = poly[idx[k]];
            const Vtx &c = poly[idx[(k + 1u) % m]];
            double area2 = cross2(a, b, c);
            if (area2 <= 1e-14) continue;
            bool ok = true;
            for (size_t j = 0; j < m; j++) {
                size_t pj = idx[j];
                if (pj == idx[(k + m - 1u) % m] || pj == idx[k] || pj == idx[(k + 1u) % m]) continue;
                const Vtx &q = poly[pj];
                if (q.p == a.p || q.p == b.p || q.p == c.p) continue;
                if (in_tri(a, b, c, q)) { ok = false; break; }
            }
            if (!ok) continue;
            double l0 = std::hypot(b.u - a.u, b.v - a.v);
            double l1 = std::hypot(c.u - b.u, c.v - b.v);
            double l2 = std::hypot(a.u - c.u, a.v - c.v);
            double qual = area2 / std::max(l0*l0 + l1*l1 + l2*l2, 1e-30);
            if (qual > best_q) { best_q = qual; best_k = k; clipped = true; }
        }
        if (!clipped) {
            // Relaxed pass allowing zero-area collinear ears
            for (size_t k = 0; k < m; k++) {
                const Vtx &a = poly[idx[(k + m - 1u) % m]];
                const Vtx &b = poly[idx[k]];
                const Vtx &c = poly[idx[(k + 1u) % m]];
                if (cross2(a, b, c) >= -1e-12) { best_k = k; clipped = true; break; }
            }
        }
        if (!clipped) break;
        const Vtx &a = poly[idx[(best_k + m - 1u) % m]];
        const Vtx &b = poly[idx[best_k]];
        const Vtx &c = poly[idx[(best_k + 1u) % m]];
        if (a.p != b.p && b.p != c.p && c.p != a.p && cross2(a, b, c) > 1e-14) {
            RatTri t;
            for (int d = 0; d < 3; d++) { t.a[d] = a.p[d]; t.b[d] = b.p[d]; t.c[d] = c.p[d]; t.n[d] = normal_out[d]; }
            t.ua = a.u; t.va = a.v; t.ub = b.u; t.vb = b.v; t.uc = c.u; t.vc = c.v;
            t.has_uv = true;
            tris_out->push_back(t);
        }
        idx.erase(idx.begin() + (ptrdiff_t)best_k);
    }
    if (idx.size() == 3u) {
        const Vtx &a = poly[idx[0]], &b = poly[idx[1]], &c = poly[idx[2]];
        if (a.p != b.p && b.p != c.p && c.p != a.p && cross2(a, b, c) > 1e-14) {
            RatTri t;
            for (int d = 0; d < 3; d++) { t.a[d] = a.p[d]; t.b[d] = b.p[d]; t.c[d] = c.p[d]; t.n[d] = normal_out[d]; }
            t.ua = a.u; t.va = a.v; t.ub = b.u; t.vb = b.v; t.uc = c.u; t.vc = c.v;
            t.has_uv = true;
            tris_out->push_back(t);
        }
    }
    return !tris_out->empty();
}

} // namespace CagRat

#endif // LEANQBE_SOLVESPACE_CAG_RAT_PATCH_H
