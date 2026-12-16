/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Shared clean-room C++20 helpers for both the standalone Dune 3D benchmark
 * adapter (`adapters/dune3d/solid_model_verified.cpp`) and the live Dune 3D
 * document adapter (`adapters/dune3d/verified_brep/`):
 *   1. Arbitrary `BrepNumField` helpers (forward-compatible with
 *      `BREP_NF_QUAD_D`, `BREP_NF_BIQUAD`, and Gate 1 `BREP_NF_PRIMITIVE`
 *      up to deg 16 — NEVER directly indexing `BrepNfElem::c[i]`).
 *   2. ISO 10303-214 AP214 STEP root product-structure wrapper around
 *      `brep_export_step`.
 *   3. `TopoName`-stabilized deterministic `m_edges` identity (TNP R02)
 *      exercising live verified x86-64 `brep_x64_toponame_*` entrypoints.
 */
#pragma once

#include <algorithm>
#include <clocale>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <locale>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#if !defined(_WIN32)
#include <locale.h>
#if defined(__APPLE__)
#include <xlocale.h>
#endif
#endif

extern "C" {
#include "brep_exact_core.h"
}

namespace dune3d::brep_common {

/* ============================================================================
 * 0. Thread-Safe POSIX/Win32 C-Locale LC_NUMERIC Guard
 *    Prevents GTK4 / Glib::init() European locales (e.g. de_DE.utf8) from
 *    emitting comma decimals in C stdio STEP/SVG writers (`snprintf`/`fprintf`).
 * ============================================================================ */

struct ScopedCLocaleNumeric {
#if defined(_WIN32)
    int prev_per_thread = -1;
    std::string prev_loc;
    ScopedCLocaleNumeric()
    {
        prev_per_thread = _configthreadlocale(_ENABLE_PER_THREAD_LOCALE);
        if (const char *cur = std::setlocale(LC_NUMERIC, nullptr))
            prev_loc = cur;
        std::setlocale(LC_NUMERIC, "C");
    }
    ~ScopedCLocaleNumeric()
    {
        if (!prev_loc.empty())
            std::setlocale(LC_NUMERIC, prev_loc.c_str());
        if (prev_per_thread != -1)
            _configthreadlocale(prev_per_thread);
    }
#else
    locale_t c_loc = (locale_t)0;
    locale_t prev_loc = (locale_t)0;
    ScopedCLocaleNumeric()
    {
        c_loc = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
        if (c_loc != (locale_t)0)
            prev_loc = uselocale(c_loc);
    }
    ~ScopedCLocaleNumeric()
    {
        if (c_loc != (locale_t)0) {
            if (prev_loc != (locale_t)0)
                uselocale(prev_loc);
            freelocale(c_loc);
        }
    }
#endif
    ScopedCLocaleNumeric(const ScopedCLocaleNumeric &) = delete;
    ScopedCLocaleNumeric &operator=(const ScopedCLocaleNumeric &) = delete;
    ScopedCLocaleNumeric(ScopedCLocaleNumeric &&) = delete;
    ScopedCLocaleNumeric &operator=(ScopedCLocaleNumeric &&) = delete;
};

/* ============================================================================
 * 1. Arbitrary BrepNumField & Exact Rational/NF Lifecycle Helpers
 *    (Zero direct `BrepNfElem::c[i]` indexing — 100% Gate 1 `c_ext` safe!)
 * ============================================================================ */

inline u32 field_deg(const BrepNumField *nf)
{
    return (nf && nf->deg >= 1u) ? nf->deg : 1u;
}

inline u32 nf_kind_default_deg(BrepNfKind k)
{
    switch (k) {
    case BREP_NF_Q:
        return 1u;
    case BREP_NF_SQRT2:
    case BREP_NF_SQRT3:
    case BREP_NF_QUAD_D:
        return 2u;
    case BREP_NF_SQRT2_SQRT3:
    case BREP_NF_BIQUAD:
        return 4u;
    default:
        return 1u;
    }
}

/* Convert a double CAD coordinate to a clean exact rational (eliminating ~1e-15 solver noise).
 * Initializes `r` via `br_init(r)` — caller must pair with `br_clear(r)`. */
inline void init_coord_rat(BrepBigRat *r, double v)
{
    br_init(r);
    if (std::abs(v) < 1e-12) {
        br_set_i64(r, 0, 1);
        return;
    }
    double rv = std::round(v);
    if (std::abs(v - rv) < 1e-10 && std::abs(rv) < 1e9) {
        br_set_i64(r, (i64)std::llround(rv), 1);
        return;
    }
    double scaled = v * 1000000.0;
    double rscaled = std::round(scaled);
    if (std::abs(scaled - rscaled) < 1e-5 && std::abs(rscaled) < 1e14) {
        br_set_i64(r, (i64)std::llround(rscaled), 1000000);
        return;
    }
    br_set_double_exact(r, v);
}

/* Initialize a fresh BrepNfElem `e` of degree `deg` from a double coordinate.
 * Caller must pair with `nfe_clear(e)`. */
inline void init_coord_nfe(BrepNfElem *e, u32 deg, double v)
{
    BrepBigRat r{};
    init_coord_rat(&r, v);
    nfe_init(e, deg);
    nfe_set_rat(e, deg, &r);
    br_clear(&r);
}

/* Initialize a fresh BrepNfElem `e` of degree `deg` from exact IEEE-754 double bits.
 * Caller must pair with `nfe_clear(e)`. */
inline void init_double_exact_nfe(BrepNfElem *e, u32 deg, double v)
{
    BrepBigRat r{};
    br_init(&r);
    br_set_double_exact(&r, v);
    nfe_init(e, deg);
    nfe_set_rat(e, deg, &r);
    br_clear(&r);
}

/* Deep-copy / embed `src` into `dst_nf` via identity rigid transform.
 * NOTE: `brep_shell_transform_field` initializes `dst` itself; `dst` must NOT be pre-initialized. */
inline u64 lift_shell_to_field(BrepShell *dst, const BrepShell *src, const BrepNumField *dst_nf)
{
    const u32 deg = field_deg(dst_nf);
    BrepNfElem rot[3][3] = {};
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], deg);
            nfe_set_i64(&rot[r][c], deg, (r == c) ? 1 : 0, 1);
        }
    }
    BrepVec3Nf tr{};
    nfe_init(&tr.x, deg);
    nfe_init(&tr.y, deg);
    nfe_init(&tr.z, deg);
    nfe_set_i64(&tr.x, deg, 0, 1);
    nfe_set_i64(&tr.y, deg, 0, 1);
    nfe_set_i64(&tr.z, deg, 0, 1);

    u64 rc = brep_shell_transform_field(dst, src, dst_nf, rot, &tr);

    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
    return rc;
}

/* Identity copy preserving full `src->nf` (including `quad_d`, `quad_d2`, and future `minpoly_bi`).
 * NOTE: `dst` must NOT be pre-initialized. */
inline u64 copy_shell_identity(BrepShell *dst, const BrepShell *src)
{
    return lift_shell_to_field(dst, src, &src->nf);
}

/* ============================================================================
 * 2. Deterministic Provenance Hashing & Face Provenance Tagging
 * ============================================================================ */

inline u64 splitmix64(u64 x)
{
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

inline u64 mix64(u64 a, u64 b)
{
    return splitmix64(a ^ splitmix64(b + 0x9E3779B97F4A7C15ULL));
}

inline u64 fnv1a_64_bytes(const void *data, size_t len, u64 salt = 0ULL)
{
    const auto *p = static_cast<const uint8_t *>(data);
    u64 h = 14695981039346656037ULL ^ splitmix64(salt);
    for (size_t i = 0; i < len; i++) {
        h ^= (u64)p[i];
        h *= 1099511628211ULL;
    }
    h = splitmix64(h);
    return h ? h : 1ULL;
}

inline u32 fold_u32_nonzero(u64 h)
{
    u32 v = (u32)(h ^ (h >> 32));
    return v ? v : 1u;
}

/* Stamp deterministic provenance (`user_tag` & `user_face_entity`) onto primitive shell faces. */
inline void tag_shell_faces(BrepShell &sh, u32 feature_tag, u64 entity_salt = 0ULL, bool force = false)
{
    if (feature_tag == 0u)
        feature_tag = 1u;
    for (u32 fi = 0; fi < sh.n_faces; fi++) {
        BrepFace &f = sh.faces[fi];
        if (force || f.user_tag == 0u)
            f.user_tag = feature_tag;
        if (force || f.user_face_entity == 0ULL) {
            u64 role = ((u64)feature_tag << 32) | (u64)(fi + 1u);
            f.user_face_entity = mix64(role, entity_salt);
            if (f.user_face_entity == 0ULL)
                f.user_face_entity = 1ULL;
        }
    }
}

/* ============================================================================
 * 3. ISO 10303-214 AP214 STEP Root Product-Structure Wrapper
 * ============================================================================ */

inline std::string sanitize_step_string(const char *s)
{
    if (!s || s[0] == '\0')
        return "SolidModelVerified";
    std::string out;
    for (const char *p = s; *p; ++p) {
        if (*p == '\'' || *p == '\\' || *p == '\n' || *p == '\r')
            out.push_back('_');
        else
            out.push_back(*p);
    }
    return out.empty() ? std::string("SolidModelVerified") : out;
}

struct FittedCircle3D {
    double cx, cy, cz;
    double nx, ny, nz;
    double rx, ry, rz;
    double radius;
};

/* Fit an exact 3D circular arc through `gc.pts_xyz[0..n_pts-1]` (oriented start -> mid -> end).
 * Returns true iff all sampled points lie on the circle within 1e-6 and advance monotonically. */
inline bool fit_geom_curve_circle(const BrepGeomCurve &gc, FittedCircle3D &out)
{
    if (gc.is_pole || gc.n_pts < 3u || !gc.pts_xyz)
        return false;
    const u32 n = gc.n_pts;
    const u32 mid = n / 2u;
    const double ax = gc.pts_xyz[0], ay = gc.pts_xyz[1], az = gc.pts_xyz[2];
    const double mx = gc.pts_xyz[3u * mid], my = gc.pts_xyz[3u * mid + 1u], mz = gc.pts_xyz[3u * mid + 2u];
    const double bx = gc.pts_xyz[3u * (n - 1u)], by = gc.pts_xyz[3u * (n - 1u) + 1u],
                 bz = gc.pts_xyz[3u * (n - 1u) + 2u];

    const double ux = mx - ax, uy = my - ay, uz = mz - az;
    const double vx = bx - ax, vy = by - ay, vz = bz - az;
    const double wx = uy * vz - uz * vy;
    const double wy = uz * vx - ux * vz;
    const double wz = ux * vy - uy * vx;
    const double w2 = wx * wx + wy * wy + wz * wz;
    if (w2 < 1e-18)
        return false;

    const double u2 = ux * ux + uy * uy + uz * uz;
    const double v2 = vx * vx + vy * vy + vz * vz;
    const double px = u2 * vx - v2 * ux;
    const double py = u2 * vy - v2 * uy;
    const double pz = u2 * vz - v2 * uz;

    const double dx = (py * wz - pz * wy) / (2.0 * w2);
    const double dy = (pz * wx - px * wz) / (2.0 * w2);
    const double dz = (px * wy - py * wx) / (2.0 * w2);

    const double cx = ax + dx, cy = ay + dy, cz = az + dz;
    const double R = std::sqrt(dx * dx + dy * dy + dz * dz);
    if (R < 1e-9 || !std::isfinite(R))
        return false;

    const double wn = std::sqrt(w2);
    double nx = wx / wn, ny = wy / wn, nz = wz / wn;
    const double rx = (ax - cx) / R, ry = (ay - cy) / R, rz = (az - cz) / R;
    /* Ensure (A - C) x (M - C) aligns with +normal so STEP CIRCLE runs +CCW from start -> mid -> end */
    const double amx = (ay - cy) * (mz - cz) - (az - cz) * (my - cy);
    const double amy = (az - cz) * (mx - cx) - (ax - cx) * (mz - cz);
    const double amz = (ax - cx) * (my - cy) - (ay - cy) * (mx - cx);
    if (amx * nx + amy * ny + amz * nz < 0.0) {
        nx = -nx;
        ny = -ny;
        nz = -nz;
    }

    const double yx = ny * rz - nz * ry;
    const double yy = nz * rx - nx * rz;
    const double yz = nx * ry - ny * rx;

    const double tol = std::max(1e-6, R * 1e-6);
    double prev_ang = -1.0;
    for (u32 k = 0; k < n; k++) {
        const double qx = gc.pts_xyz[3u * k] - cx;
        const double qy = gc.pts_xyz[3u * k + 1u] - cy;
        const double qz = gc.pts_xyz[3u * k + 2u] - cz;
        const double axial = std::abs(qx * nx + qy * ny + qz * nz);
        const double rad = std::sqrt(qx * qx + qy * qy + qz * qz);
        if (axial > tol || std::abs(rad - R) > tol)
            return false;
        double ca = qx * rx + qy * ry + qz * rz;
        double sa = qx * yx + qy * yy + qz * yz;
        double ang = (k == 0u) ? 0.0 : std::atan2(sa, ca);
        if (k > 0u && ang <= 0.0)
            ang += 2.0 * M_PI;
        if (ang <= prev_ang + 1e-9)
            return false;
        prev_ang = ang;
    }
    if (prev_ang >= 2.0 * M_PI - 1e-6)
        return false;

    out = FittedCircle3D{cx, cy, cz, nx, ny, nz, rx, ry, rz, R};
    return true;
}

/* Export `sh` via live verified STEP v2 (`NativeBRepStepExport` v2 + hardened C11
 * ISO 10303-21:2002 AP214 Ed.3 + mandatory live `NativeBRepStepVerify --strict`).
 * Preserves exact GeomVert-ID topology so both `brep_verify_step_watertight == BREP_OK`
 * and external STEP readers (e.g. FreeCAD) round-trip with exact analytical volume! */
inline u64 export_step_ap214(const BrepShell *sh, const char *path, const char *part_name = "SolidModelVerified")
{
    if (!sh || !path)
        return BREP_ERR_DEGENERATE;
    ScopedCLocaleNumeric loc_guard{};
    const std::string pname = sanitize_step_string(part_name);
    return brep_export_step_ap214(sh, path, pname.c_str());
}

inline u64 export_step_ap242(const BrepShell *sh, const char *path, const char *part_name = "SolidModelVerified")
{
    if (!sh || !path)
        return BREP_ERR_DEGENERATE;
    ScopedCLocaleNumeric loc_guard{};
    const std::string pname = sanitize_step_string(part_name);
    return brep_export_step_ap242(sh, path, pname.c_str());
}

/* Verify that a STEP file contains all mandatory ISO 10303-214 AP214 root entities. */
inline bool verify_step_has_ap214_roots(const char *path)
{
    std::ifstream in(path);
    if (!in)
        return false;
    std::ostringstream buf;
    buf << in.rdbuf();
    const std::string text = buf.str();
    static const char *const kRequired[] = {
            "APPLICATION_CONTEXT(",
            "APPLICATION_PROTOCOL_DEFINITION(",
            "PRODUCT_CONTEXT(",
            "PRODUCT(",
            "PRODUCT_DEFINITION_FORMATION(",
            "PRODUCT_DEFINITION(",
            "PRODUCT_DEFINITION_CONTEXT(",
            "PRODUCT_DEFINITION_SHAPE(",
            "GEOMETRIC_REPRESENTATION_CONTEXT(3)",
            "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT(",
            "GLOBAL_UNIT_ASSIGNED_CONTEXT(",
            "REPRESENTATION_CONTEXT(",
            "ADVANCED_BREP_SHAPE_REPRESENTATION(",
            "SHAPE_DEFINITION_REPRESENTATION(",
            "MANIFOLD_SOLID_BREP(",
    };
    for (const char *tok : kRequired) {
        if (text.find(tok) == std::string::npos)
            return false;
    }
    return true;
}

/* ============================================================================
 * 4. TopoName-Stabilized Edge Identity (TNP R02)
 *    Exercises live verified x86-64 `brep_x64_toponame_{cmp,map_check_sorted,bsearch}`.
 * ============================================================================ */

struct FaceProv {
    u32 feat_tag = 0u;
    u64 face_ent = 0ULL;
    u32 surf_kind = 0u;
    u32 orient_bit = 0u;

    bool operator<(const FaceProv &o) const
    {
        if (feat_tag != o.feat_tag)
            return feat_tag < o.feat_tag;
        if (face_ent != o.face_ent)
            return face_ent < o.face_ent;
        if (surf_kind != o.surf_kind)
            return surf_kind < o.surf_kind;
        return orient_bit < o.orient_bit;
    }
    bool operator==(const FaceProv &o) const
    {
        return feat_tag == o.feat_tag && face_ent == o.face_ent && surf_kind == o.surf_kind
               && orient_bit == o.orient_bit;
    }
};

inline FaceProv extract_face_prov(const BrepShell &sh, u32 fi)
{
    FaceProv fp{};
    if (fi >= sh.n_faces)
        return fp;
    const BrepFace &f = sh.faces[fi];
    if (f.surf_id >= sh.n_surfs)
        return fp;
    const BrepSurf &s = sh.surfs[f.surf_id];
    fp.surf_kind = (u32)s.kind;
    fp.orient_bit = ((f.orient * s.orient) >= 0) ? 1u : 0u;

    const u64 patch_bits = ((u64)(s.quad_idx & 0xFF) << 16) | ((u64)(s.hemi & 0xFF) << 8)
                           | (u64)(s.minor_quad & 0xFF);
    if (f.user_tag != 0u || f.user_face_entity != 0ULL) {
        fp.feat_tag = f.user_tag ? f.user_tag : 1u;
        u64 base_ent = f.user_face_entity ? f.user_face_entity : mix64((u64)fp.feat_tag, (u64)(fi + 1u));
        fp.face_ent = (s.kind == BREP_SURF_PLANE) ? base_ent : mix64(base_ent, patch_bits ^ 0x50A7C401ULL);
    }
    else {
        /* Untagged shell fallback: deterministic surf/origin signature */
        fp.feat_tag = 0x70000000u | (f.origin_shell & 0xFFu);
        u64 base_ent = ((u64)s.kind << 32) | (u64)f.origin_face;
        fp.face_ent = mix64(base_ent, patch_bits ^ ((u64)fi << 24));
    }
    return fp;
}

inline u32 toponame_to_stable_edge_key(const BrepX64TopoName &tn)
{
    u64 h = 0x9E3779B97F4A7C15ULL;
    h = mix64(h, ((u64)tn.entity_kind << 32) | (u64)tn.creator_feature);
    h = mix64(h, ((u64)tn.tool_feature << 32) | (u64)tn.surf_kind);
    h = mix64(h, ((u64)tn.origin_face << 32) | (u64)tn.cell_rank);
    h = mix64(h, (u64)tn.orient_bit);
    u32 k = (u32)(h ^ (h >> 32));
    /* Keep in [0x80000000u, 0xFFFFFFFEu]: never collides with sequential edge indices or UINT32_MAX */
    k |= 0x80000000u;
    if (k == UINT32_MAX)
        k = 0x80000001u;
    return k;
}

struct TopoEdgeRecord {
    u32 edge_key = 0u;
    u32 geom_curve_id = 0u;
    BrepX64TopoName name{};
};

struct TopoEdgeTableResult {
    std::vector<TopoEdgeRecord> edges;
    bool sorted_ok = false;
    bool bsearch_ok = false;
};

/* Build a strictly sorted, provenance-backed `BrepX64TopoName` edge table for all
 * non-pole `GeomCurve`s in `sh`, exercising live verified x86-64 `toponame_cmp`,
 * `toponame_map_check_sorted`, and `toponame_bsearch`. */
inline TopoEdgeTableResult build_toponame_edge_table(BrepCtx &ctx, const BrepShell &sh)
{
    TopoEdgeTableResult res{};
    if (sh.n_gcurves == 0u) {
        res.sorted_ok = true;
        res.bsearch_ok = true;
        return res;
    }

    /* Map each GeomCurve -> incident face IDs via HalfEdges */
    std::vector<std::vector<u32>> gc_faces(sh.n_gcurves);
    for (u32 h = 0; h < sh.n_hes; h++) {
        const BrepHalfEdge &he = sh.hes[h];
        if (he.is_pole || he.geom_curve_id >= sh.n_gcurves || he.face_id >= sh.n_faces)
            continue;
        gc_faces[he.geom_curve_id].push_back(he.face_id);
    }

    struct EdgeCand {
        BrepX64TopoName tn{};
        int64_t qx = 0, qy = 0, qz = 0; /* tie-breaker ONLY when two edges share identical face-pair provenance */
        u32 gc = 0u;
    };

    std::vector<EdgeCand> cands;
    cands.reserve(sh.n_gcurves);

    for (u32 gc = 0; gc < sh.n_gcurves; gc++) {
        const BrepGeomCurve &c = sh.gcurves[gc];
        if (c.is_pole || c.n_pts < 2u || !c.pts_xyz)
            continue;

        std::vector<FaceProv> fprovs;
        fprovs.reserve(gc_faces[gc].size());
        for (u32 fi : gc_faces[gc])
            fprovs.push_back(extract_face_prov(sh, fi));
        std::sort(fprovs.begin(), fprovs.end());
        fprovs.erase(std::unique(fprovs.begin(), fprovs.end()), fprovs.end());

        FaceProv fa{}, fb{};
        u64 pair_hash = 1ULL;
        if (fprovs.size() >= 2u) {
            fa = fprovs[0];
            fb = fprovs[1];
            pair_hash = mix64(fa.face_ent, fb.face_ent);
            for (size_t k = 2; k < fprovs.size(); k++)
                pair_hash = mix64(pair_hash, fprovs[k].face_ent);
        }
        else if (fprovs.size() == 1u) {
            fa = fprovs[0];
            fb = fprovs[0];
            pair_hash = mix64(fa.face_ent, 0x5EED1111ULL);
        }
        else {
            pair_hash = mix64(0xE0000000ULL, (u64)gc);
        }

        EdgeCand ec{};
        ec.tn.creator_feature = fa.feat_tag;
        ec.tn.tool_feature = fb.feat_tag;
        ec.tn.surf_kind = (fa.surf_kind & 0xFFFFu) | ((fb.surf_kind & 0xFFFFu) << 16);
        ec.tn.origin_face = fold_u32_nonzero(pair_hash);
        ec.tn.cell_rank = 0u;
        ec.tn.orient_bit = (fa.orient_bit & 1u) | ((fb.orient_bit & 1u) << 1);
        ec.tn.entity_kind = 1u; /* EDGE */
        ec.tn.entity_idx = gc;

        const u32 mid = c.n_pts / 2u;
        const double mx = (c.n_pts == 2u) ? (0.5 * (c.pts_xyz[0] + c.pts_xyz[3])) : c.pts_xyz[3u * mid];
        const double my = (c.n_pts == 2u) ? (0.5 * (c.pts_xyz[1] + c.pts_xyz[4])) : c.pts_xyz[3u * mid + 1u];
        const double mz = (c.n_pts == 2u) ? (0.5 * (c.pts_xyz[2] + c.pts_xyz[5])) : c.pts_xyz[3u * mid + 2u];
        ec.qx = (int64_t)std::llround(mx * 1e5);
        ec.qy = (int64_t)std::llround(my * 1e5);
        ec.qz = (int64_t)std::llround(mz * 1e5);
        ec.gc = gc;
        cands.push_back(ec);
    }

    if (cands.empty()) {
        res.sorted_ok = true;
        res.bsearch_ok = true;
        return res;
    }

    /* Group identical base TopoNames using verified `brep_x64_toponame_cmp`, assigning deterministic `cell_rank` */
    std::sort(cands.begin(), cands.end(), [&](const EdgeCand &a, const EdgeCand &b) {
        u64 cmp = brep_x64_toponame_cmp(&ctx, &a.tn, &b.tn);
        if (cmp != 1ULL)
            return cmp == 0ULL;
        if (a.qx != b.qx)
            return a.qx < b.qx;
        if (a.qy != b.qy)
            return a.qy < b.qy;
        if (a.qz != b.qz)
            return a.qz < b.qz;
        return a.gc < b.gc;
    });

    u32 rank = 0u;
    for (size_t i = 0; i < cands.size(); i++) {
        if (i == 0) {
            rank = 0u;
        }
        else {
            BrepX64TopoName prev_base = cands[i - 1].tn;
            prev_base.cell_rank = 0u;
            BrepX64TopoName cur_base = cands[i].tn;
            cur_base.cell_rank = 0u;
            if (brep_x64_toponame_cmp(&ctx, &prev_base, &cur_base) == 1ULL) {
                rank++;
            }
            else {
                rank = 0u;
            }
        }
        cands[i].tn.cell_rank = rank;
    }

    /* Extract and canonically sort `BrepX64TopoName` array with verified `brep_x64_toponame_cmp` */
    std::vector<BrepX64TopoName> entries;
    entries.reserve(cands.size());
    for (const auto &ec : cands)
        entries.push_back(ec.tn);

    std::sort(entries.begin(), entries.end(), [&](const BrepX64TopoName &a, const BrepX64TopoName &b) {
        return brep_x64_toponame_cmp(&ctx, &a, &b) == 0ULL;
    });

    /* Live verified x86-64 strict-sortedness & global uniqueness certification */
    res.sorted_ok = (brep_x64_toponame_map_check_sorted(&ctx, entries.data(), (u64)entries.size()) == BREP_OK);

    /* Live verified x86-64 O(log n) binary search verification on every entry */
    res.bsearch_ok = res.sorted_ok;
    if (res.sorted_ok) {
        for (size_t i = 0; i < entries.size(); i++) {
            BrepX64TopoName key = entries[i];
            key.entity_idx = 0u;
            u64 idx = brep_x64_toponame_bsearch(&ctx, entries.data(), (u64)entries.size(), &key);
            if (idx != (u64)i) {
                res.bsearch_ok = false;
                break;
            }
        }
    }

    /* Map each canonical TopoName to a deterministic collision-free `unsigned int` edge key */
    std::unordered_set<u32> used_keys;
    used_keys.reserve(entries.size() * 2u + 8u);
    res.edges.reserve(entries.size());

    for (const auto &tn : entries) {
        u32 key = toponame_to_stable_edge_key(tn);
        while (used_keys.count(key) != 0u) {
            key = (key == 0xFFFFFFFEu) ? 0x80000000u : (key + 1u);
        }
        used_keys.insert(key);
        res.edges.push_back(TopoEdgeRecord{key, tn.entity_idx, tn});
    }
    return res;
}

} // namespace dune3d::brep_common
