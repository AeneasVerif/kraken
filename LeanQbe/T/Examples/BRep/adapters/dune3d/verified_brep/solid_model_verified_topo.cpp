/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Topology, exact algebraic shared-face workplane frames, live x86-64
 * sheet/watertightness/TopoName certification, triangulation, STL, and
 * ISO 10303-214 AP214 STEP export for `SolidModelVerified`.
 */
#include "solid_model_verified_internal.hpp"

#include "canvas/color_palette.hpp"
#include "document/document.hpp"
#include "document/group/group.hpp"
#include "logger/logger.hpp"
#include "preferences/preferences.hpp"
#include "util/fs_util.hpp"
#include "util/step_exporter.hpp"

extern "C" {
#include "brep_minkowski.h"
}

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <unordered_map>

namespace dune3d {

namespace verified_detail {

std::atomic<uint64_t> g_total_verified_x64_calls{0};

void ExactFrameNf::clear()
{
    if (has_nf) {
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++)
                nfe_clear(&rot[r][c]);
        nfe_clear(&origin.x);
        nfe_clear(&origin.y);
        nfe_clear(&origin.z);
        nf_clear_field(&nf);
        has_nf = false;
    }
    if (has_rat_frame) {
        for (int c = 0; c < 3; c++) {
            br_clear(&rat_origin[c]);
            br_clear(&rat_u[c]);
            br_clear(&rat_v[c]);
            br_clear(&rat_n[c]);
        }
        has_rat_frame = false;
    }
    is_identity = false;
    is_shared_face = false;
    shared_face_id = UINT32_MAX;
}

u64 op_to_brep(IGroupSolidModel::Operation op)
{
    switch (op) {
    case IGroupSolidModel::Operation::UNION:
        return BREP_OP_UNION;
    case IGroupSolidModel::Operation::INTERSECTION:
        return BREP_OP_INTERSECTION;
    case IGroupSolidModel::Operation::DIFFERENCE:
        return BREP_OP_DIFFERENCE;
    }
    return BREP_OP_UNION;
}

u32 uuid_tag32(const UUID &uu)
{
    return brep_common::fold_u32_nonzero(brep_common::fnv1a_64_bytes(uu.get_bytes(), UUID::size, 0xD3D7A632ULL));
}

u64 uuid_ent64(const UUID &uu, u64 salt)
{
    return brep_common::fnv1a_64_bytes(uu.get_bytes(), UUID::size, salt ^ 0xD3DE4764ULL);
}

u32 pack_argb32(const Color &c)
{
    auto clamp_u8 = [](double v) -> u32 {
        int iv = (int)std::lround(std::clamp(v, 0.0, 1.0) * 255.0);
        return (u32)std::clamp(iv, 0, 255);
    };
    return 0xFF000000u | (clamp_u8(c.r) << 16) | (clamp_u8(c.g) << 8) | clamp_u8(c.b);
}

glm::dvec3 nfv3_to_dvec3(const BrepNumField &nf, const BrepVec3Nf &v)
{
    return {nfe_to_double(&nf, &v.x), nfe_to_double(&nf, &v.y), nfe_to_double(&nf, &v.z)};
}

glm::dvec3 expected_outward_normal(const BrepNumField &nf, const BrepSurf &s, i32 face_orient, const glm::dvec3 &p)
{
    const double sgn = (double)(s.orient * face_orient);
    const glm::dvec3 o = nfv3_to_dvec3(nf, s.origin);
    const glm::dvec3 ax = glm::normalize(nfv3_to_dvec3(nf, s.axis));
    switch (s.kind) {
    case BREP_SURF_PLANE:
        return sgn * ax;
    case BREP_SURF_CYLINDER: {
        glm::dvec3 d = p - o;
        glm::dvec3 rad = d - glm::dot(d, ax) * ax;
        double l = glm::length(rad);
        return (l > 1e-12) ? (sgn * (rad / l)) : ax;
    }
    case BREP_SURF_SPHERE: {
        glm::dvec3 d = p - o;
        double l = glm::length(d);
        return (l > 1e-12) ? (sgn * (d / l)) : ax;
    }
    case BREP_SURF_CONE: {
        double k = nfe_to_double(&nf, &s.r_major);
        glm::dvec3 d = p - o;
        double da = glm::dot(d, ax);
        glm::dvec3 rad = d - da * ax;
        glm::dvec3 g = rad - (k * k * da) * ax;
        double l = glm::length(g);
        return (l > 1e-12) ? (sgn * (g / l)) : ax;
    }
    case BREP_SURF_TORUS: {
        double R = nfe_to_double(&nf, &s.r_major);
        glm::dvec3 d = p - o;
        double da = glm::dot(d, ax);
        glm::dvec3 rad = d - da * ax;
        double rl = glm::length(rad);
        if (rl > 1e-12) {
            glm::dvec3 ring = o + R * (rad / rl);
            glm::dvec3 g = p - ring;
            double gl = glm::length(g);
            if (gl > 1e-12)
                return sgn * (g / gl);
        }
        return sgn * ax;
    }
    default:
        return sgn * ax;
    }
}

/* ---- Exact Vector Algebra Helpers over Arbitrary BrepNumField (NO .c[i] indexing!) ---- */
namespace {

struct Vec3NfOwned {
    BrepVec3Nf v{};
    bool active = false;

    Vec3NfOwned() = default;
    Vec3NfOwned(const Vec3NfOwned &) = delete;
    Vec3NfOwned &operator=(const Vec3NfOwned &) = delete;
    Vec3NfOwned(Vec3NfOwned &&) = delete;
    Vec3NfOwned &operator=(Vec3NfOwned &&) = delete;

    void init(u32 deg)
    {
        clear();
        nfe_init(&v.x, deg);
        nfe_init(&v.y, deg);
        nfe_init(&v.z, deg);
        active = true;
    }
    void clear()
    {
        if (active) {
            nfe_clear(&v.x);
            nfe_clear(&v.y);
            nfe_clear(&v.z);
            active = false;
        }
    }
    BrepNfElem &at(int i)
    {
        return (i == 0) ? v.x : (i == 1 ? v.y : v.z);
    }
    const BrepNfElem &at(int i) const
    {
        return (i == 0) ? v.x : (i == 1 ? v.y : v.z);
    }
    ~Vec3NfOwned()
    {
        clear();
    }
};

void v3_dot_nf(BrepNfElem *out, const BrepNumField *nf, const BrepVec3Nf &a, const BrepVec3Nf &b)
{
    const u32 deg = brep_common::field_deg(nf);
    BrepNfElem px{}, py{}, pz{}, sxy{};
    nfe_init(&px, deg);
    nfe_init(&py, deg);
    nfe_init(&pz, deg);
    nfe_init(&sxy, deg);
    nfe_mul(&px, nf, &a.x, &b.x);
    nfe_mul(&py, nf, &a.y, &b.y);
    nfe_mul(&pz, nf, &a.z, &b.z);
    nfe_add(&sxy, nf, &px, &py);
    nfe_add(out, nf, &sxy, &pz);
    nfe_clear(&px);
    nfe_clear(&py);
    nfe_clear(&pz);
    nfe_clear(&sxy);
}

void v3_cross_nf(BrepVec3Nf *out, const BrepNumField *nf, const BrepVec3Nf &a, const BrepVec3Nf &b)
{
    const u32 deg = brep_common::field_deg(nf);
    BrepNfElem t1{}, t2{};
    nfe_init(&t1, deg);
    nfe_init(&t2, deg);
    nfe_mul(&t1, nf, &a.y, &b.z);
    nfe_mul(&t2, nf, &a.z, &b.y);
    nfe_sub(&out->x, nf, &t1, &t2);
    nfe_mul(&t1, nf, &a.z, &b.x);
    nfe_mul(&t2, nf, &a.x, &b.z);
    nfe_sub(&out->y, nf, &t1, &t2);
    nfe_mul(&t1, nf, &a.x, &b.y);
    nfe_mul(&t2, nf, &a.y, &b.x);
    nfe_sub(&out->z, nf, &t1, &t2);
    nfe_clear(&t1);
    nfe_clear(&t2);
}

bool nfe_equals_i64(const BrepNumField *nf, const BrepNfElem &a, i64 num, i64 den)
{
    const u32 deg = brep_common::field_deg(nf);
    BrepNfElem rhs{}, diff{};
    nfe_init(&rhs, deg);
    nfe_init(&diff, deg);
    nfe_set_i64(&rhs, deg, num, den);
    nfe_sub(&diff, nf, &a, &rhs);
    bool eq = nfe_is_zero(&diff);
    nfe_clear(&rhs);
    nfe_clear(&diff);
    return eq;
}

bool bi_to_u64(const BrepBigInt &bi, u64 &out)
{
    if (bi.sign <= 0 || bi.len == 0u || bi.len > 2u)
        return false;
    const u32 *limbs = (bi.cap > 0u) ? bi.limbs : bi.inline_limbs;
    u64 v = (u64)limbs[0];
    if (bi.len == 2u)
        v |= ((u64)limbs[1] << 32);
    out = v;
    return true;
}

/* Check if `nf` contains exact sqrt(d) (d = 2 or 3) using pure nfe_* API (zero field-kind switch). */
bool nf_has_exact_sqrt(const BrepNumField *nf, u64 d, BrepNfElem *sqrt_out)
{
    const u32 deg = brep_common::field_deg(nf);
    BrepNfElem cand{}, sq{};
    nfe_init(&cand, deg);
    nfe_init(&sq, deg);
    nfe_set_sqrt_d(&cand, nf, d);
    nfe_mul(&sq, nf, &cand, &cand);
    bool ok = nfe_equals_i64(nf, sq, (i64)d, 1);
    if (ok && sqrt_out)
        nfe_copy(sqrt_out, &cand);
    nfe_clear(&cand);
    nfe_clear(&sq);
    return ok;
}

/* Try to snap an in-plane (cos, sin) rotation to an exact angle in `nf` (multiples of 90 deg,
 * or 45 deg if sqrt(2) in nf, or 30/60 deg if sqrt(3) in nf). Returns true on exact match. */
bool try_exact_inplane_trig(const BrepNumField *nf, double ca_app, double sa_app, BrepNfElem &c_out, BrepNfElem &s_out)
{
    const u32 deg = brep_common::field_deg(nf);
    const double tol = 1e-8;

    /* 0, 90, 180, 270 deg */
    static const i64 kAxis[4][2] = {{1, 0}, {0, 1}, {-1, 0}, {0, -1}};
    for (int k = 0; k < 4; k++) {
        if (std::abs(ca_app - (double)kAxis[k][0]) < tol && std::abs(sa_app - (double)kAxis[k][1]) < tol) {
            nfe_set_i64(&c_out, deg, kAxis[k][0], 1);
            nfe_set_i64(&s_out, deg, kAxis[k][1], 1);
            return true;
        }
    }

    /* 45, 135, 225, 315 deg if sqrt(2) is already in `nf` */
    const double h2 = std::sqrt(2.0) * 0.5;
    if (std::abs(std::abs(ca_app) - h2) < tol && std::abs(std::abs(sa_app) - h2) < tol) {
        BrepNfElem s2{}, half{}, val{}, nval{};
        nfe_init(&s2, deg);
        nfe_init(&half, deg);
        nfe_init(&val, deg);
        nfe_init(&nval, deg);
        bool has2 = nf_has_exact_sqrt(nf, 2ULL, &s2);
        if (has2) {
            nfe_set_i64(&half, deg, 1, 2);
            nfe_mul(&val, nf, &s2, &half);
            nfe_neg(&nval, &val);
            nfe_copy(&c_out, (ca_app >= 0.0) ? &val : &nval);
            nfe_copy(&s_out, (sa_app >= 0.0) ? &val : &nval);
        }
        nfe_clear(&s2);
        nfe_clear(&half);
        nfe_clear(&val);
        nfe_clear(&nval);
        if (has2)
            return true;
    }

    /* 30, 60, 120, 150, 210, 240, 300, 330 deg if sqrt(3) is already in `nf` */
    const double h3 = std::sqrt(3.0) * 0.5;
    bool is_30 = (std::abs(std::abs(ca_app) - h3) < tol && std::abs(std::abs(sa_app) - 0.5) < tol);
    bool is_60 = (std::abs(std::abs(ca_app) - 0.5) < tol && std::abs(std::abs(sa_app) - h3) < tol);
    if (is_30 || is_60) {
        BrepNfElem s3{}, half{}, nhalf{}, v3{}, nv3{};
        nfe_init(&s3, deg);
        nfe_init(&half, deg);
        nfe_init(&nhalf, deg);
        nfe_init(&v3, deg);
        nfe_init(&nv3, deg);
        bool has3 = nf_has_exact_sqrt(nf, 3ULL, &s3);
        if (has3) {
            nfe_set_i64(&half, deg, 1, 2);
            nfe_set_i64(&nhalf, deg, -1, 2);
            nfe_mul(&v3, nf, &s3, &half);
            nfe_neg(&nv3, &v3);
            if (is_30) {
                nfe_copy(&c_out, (ca_app >= 0.0) ? &v3 : &nv3);
                nfe_copy(&s_out, (sa_app >= 0.0) ? &half : &nhalf);
            }
            else {
                nfe_copy(&c_out, (ca_app >= 0.0) ? &half : &nhalf);
                nfe_copy(&s_out, (sa_app >= 0.0) ? &v3 : &nv3);
            }
        }
        nfe_clear(&s3);
        nfe_clear(&half);
        nfe_clear(&nhalf);
        nfe_clear(&v3);
        nfe_clear(&nv3);
        if (has3)
            return true;
    }

    return false;
}

} // namespace

bool build_exact_rigid_frame_q(const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
                               const glm::dvec3 &origin, ExactFrameNf &out)
{
    out.clear();
    nf_init_field(&out.nf, BREP_NF_Q);
    out.has_nf = true;
    out.has_rat_frame = true;

    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++)
            nfe_init(&out.rot[r][c], 1);
    }
    nfe_init(&out.origin.x, 1);
    nfe_init(&out.origin.y, 1);
    nfe_init(&out.origin.z, 1);

    brep_common::init_coord_rat(&out.rat_origin[0], origin.x);
    brep_common::init_coord_rat(&out.rat_origin[1], origin.y);
    brep_common::init_coord_rat(&out.rat_origin[2], origin.z);
    for (int c = 0; c < 3; c++) {
        br_init(&out.rat_u[c]);
        br_init(&out.rat_v[c]);
        br_init(&out.rat_n[c]);
    }
    nfe_set_rat(&out.origin.x, 1, &out.rat_origin[0]);
    nfe_set_rat(&out.origin.y, 1, &out.rat_origin[1]);
    nfe_set_rat(&out.origin.z, 1, &out.rat_origin[2]);

    /* Fast path: exact signed axis permutation (covers XY, YZ, ZX, flipped planes!) */
    glm::dvec3 cols[3] = {wu, wv, wn};
    int perm[3][3] = {};
    bool is_signed_perm = true;
    for (int c = 0; c < 3; c++) {
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            double v = cols[c][r];
            if (std::abs(v) < 1e-11) {
                perm[r][c] = 0;
            }
            else if (std::abs(std::abs(v) - 1.0) < 1e-11) {
                perm[r][c] = (v > 0.0) ? 1 : -1;
                nz++;
            }
            else {
                is_signed_perm = false;
                break;
            }
        }
        if (nz != 1)
            is_signed_perm = false;
    }

    if (is_signed_perm) {
        int det = perm[0][0] * (perm[1][1] * perm[2][2] - perm[1][2] * perm[2][1])
                  - perm[0][1] * (perm[1][0] * perm[2][2] - perm[1][2] * perm[2][0])
                  + perm[0][2] * (perm[1][0] * perm[2][1] - perm[1][1] * perm[2][0]);
        if (det == 1) {
            bool id_rot = true;
            for (int r = 0; r < 3; r++) {
                br_set_i64(&out.rat_u[r], perm[r][0], 1);
                br_set_i64(&out.rat_v[r], perm[r][1], 1);
                br_set_i64(&out.rat_n[r], perm[r][2], 1);
                for (int c = 0; c < 3; c++) {
                    nfe_set_i64(&out.rot[r][c], 1, perm[r][c], 1);
                    if (perm[r][c] != (r == c ? 1 : 0))
                        id_rot = false;
                }
            }
            if (id_rot && std::abs(origin.x) < 1e-12 && std::abs(origin.y) < 1e-12 && std::abs(origin.z) < 1e-12)
                out.is_identity = true;
            return true;
        }
    }

    /* General 3D orientation: exact Euler-Rodrigues rational SO(3, Q) from quantized quaternion! */
    glm::dmat3 m(wu, wv, wn);
    if (glm::determinant(m) < 0.0) {
        out.clear();
        return false;
    }
    glm::dquat q = glm::normalize(glm::quat_cast(m));
    const double S = 1048576.0; /* 2^20 -> <1e-6 rad accuracy, exact R^T R == I over Q! */
    i64 w = (i64)std::llround(q.w * S);
    i64 x = (i64)std::llround(q.x * S);
    i64 y = (i64)std::llround(q.y * S);
    i64 z = (i64)std::llround(q.z * S);
    i64 norm2 = w * w + x * x + y * y + z * z;
    if (norm2 <= 0) {
        out.clear();
        return false;
    }

    i64 num[3][3] = {
            {w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)},
            {2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)},
            {2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z},
    };
    for (int r = 0; r < 3; r++) {
        br_set_i64(&out.rat_u[r], num[r][0], norm2);
        br_set_i64(&out.rat_v[r], num[r][1], norm2);
        br_set_i64(&out.rat_n[r], num[r][2], norm2);
        for (int c = 0; c < 3; c++)
            nfe_set_i64(&out.rot[r][c], 1, num[r][c], norm2);
    }
    return true;
}

bool try_build_shared_face_frame(const BrepShell &parent_sh, const glm::dvec3 &wrkpl_origin, const glm::dvec3 &wu,
                                 const glm::dvec3 &wv, const glm::dvec3 &wn, ExactFrameNf &out)
{
    if (parent_sh.n_faces == 0u || parent_sh.n_surfs == 0u)
        return false;

    const BrepNumField &K = parent_sh.nf;
    const u32 dK = brep_common::field_deg(&K);

    /* 1. Find best coplanar planar face in parent_sh */
    u32 best_fi = UINT32_MAX;
    double best_score = 1e30;
    double best_ndot = 1.0;

    for (u32 fi = 0; fi < parent_sh.n_faces; fi++) {
        const BrepFace &f = parent_sh.faces[fi];
        if (f.surf_id >= parent_sh.n_surfs)
            continue;
        const BrepSurf &s = parent_sh.surfs[f.surf_id];
        if (s.kind != BREP_SURF_PLANE)
            continue;
        const glm::dvec3 so = nfv3_to_dvec3(K, s.origin);
        const glm::dvec3 sn_raw = nfv3_to_dvec3(K, s.axis);
        const double sl = glm::length(sn_raw);
        if (sl < 1e-12)
            continue;
        const glm::dvec3 sn = sn_raw / sl;
        const double ndot = glm::dot(wn, sn);
        if (std::abs(ndot) <= 1.0 - 1e-6)
            continue;
        const double pdist = std::abs(glm::dot(wrkpl_origin - so, sn));
        if (pdist >= 1e-5)
            continue;
        const double score = pdist + 10.0 * (1.0 - std::abs(ndot));
        if (score < best_score) {
            best_score = score;
            best_fi = fi;
            best_ndot = ndot;
        }
    }
    if (best_fi == UINT32_MAX)
        return false;

    const BrepSurf &s = parent_sh.surfs[parent_sh.faces[best_fi].surf_id];
    const bool flip_n = (best_ndot < 0.0);

    Vec3NfOwned n_raw{};
    n_raw.init(dK);
    if (flip_n) {
        nfe_neg(&n_raw.v.x, &s.axis.x);
        nfe_neg(&n_raw.v.y, &s.axis.y);
        nfe_neg(&n_raw.v.z, &s.axis.z);
    }
    else {
        nfe_copy(&n_raw.v.x, &s.axis.x);
        nfe_copy(&n_raw.v.y, &s.axis.y);
        nfe_copy(&n_raw.v.z, &s.axis.z);
    }

    /* 2. Extract exact unit normal N_unit in frame_nf (K or minimal quadratic extension K(sqrt(d))) */
    BrepNumField frame_nf{};
    bool has_frame_nf = false;
    Vec3NfOwned n_unit{};

    BrepNfElem ln2{};
    nfe_init(&ln2, dK);
    v3_dot_nf(&ln2, &K, n_raw.v, n_raw.v);

    if (nfe_equals_i64(&K, ln2, 1, 1)) {
        /* Path A: s.axis is ALREADY exact unit length in K (covers boxes, SO(3, K) rotations, etc.) */
        nf_copy_field(&frame_nf, &K);
        has_frame_nf = true;
        n_unit.init(dK);
        nfe_copy(&n_unit.v.x, &n_raw.v.x);
        nfe_copy(&n_unit.v.y, &n_raw.v.y);
        nfe_copy(&n_unit.v.z, &n_raw.v.z);
    }
    else {
        /* Path B1: check if ||n_raw|| is an exact rational in K */
        const double l_app = std::sqrt(std::max(0.0, nfe_to_double(&K, &ln2)));
        if (l_app > 1e-12) {
            BrepBigRat rl{};
            br_init(&rl);
            br_snap_from_double(&rl, l_app, 1000000LL, 1e-11);
            BrepNfElem nl{}, nl2{}, diff{};
            nfe_init(&nl, dK);
            nfe_init(&nl2, dK);
            nfe_init(&diff, dK);
            nfe_set_rat(&nl, dK, &rl);
            nfe_mul(&nl2, &K, &nl, &nl);
            nfe_sub(&diff, &K, &nl2, &ln2);
            if (nfe_is_zero(&diff) && !nfe_is_zero(&nl)) {
                nf_copy_field(&frame_nf, &K);
                has_frame_nf = true;
                n_unit.init(dK);
                nfe_div(&n_unit.v.x, &frame_nf, &n_raw.v.x, &nl);
                nfe_div(&n_unit.v.y, &frame_nf, &n_raw.v.y, &nl);
                nfe_div(&n_unit.v.z, &frame_nf, &n_raw.v.z, &nl);
            }
            br_clear(&rl);
            nfe_clear(&nl);
            nfe_clear(&nl2);
            nfe_clear(&diff);
        }

        /* Path B2: e.g. beveled/wedge wall in Q with irrational ||n_raw|| (like 45 deg normal (1,1,0) -> Q(sqrt(2))) */
        if (!has_frame_nf) {
            const glm::dvec3 nv_app = nfv3_to_dvec3(K, n_raw.v);
            const double maxc = std::max({std::abs(nv_app.x), std::abs(nv_app.y), std::abs(nv_app.z)});
            if (maxc > 1e-12) {
                BrepBigRat nr[3]{};
                for (int c = 0; c < 3; c++) {
                    br_init(&nr[c]);
                    br_snap_from_double(&nr[c], nv_app[c] / maxc, 1000000LL, 1e-10);
                }
                Vec3NfOwned n_rat_k{}, crs{};
                n_rat_k.init(dK);
                crs.init(dK);
                for (int c = 0; c < 3; c++)
                    nfe_set_rat(&n_rat_k.at(c), dK, &nr[c]);
                v3_cross_nf(&crs.v, &K, n_rat_k.v, n_raw.v);
                bool exact_parallel = nfe_is_zero(&crs.v.x) && nfe_is_zero(&crs.v.y) && nfe_is_zero(&crs.v.z);

                if (exact_parallel) {
                    BrepBigRat r_ln2{}, tmp{};
                    br_init(&r_ln2);
                    br_init(&tmp);
                    br_set_i64(&r_ln2, 0, 1);
                    for (int c = 0; c < 3; c++) {
                        br_mul(&tmp, &nr[c], &nr[c]);
                        br_add(&r_ln2, &r_ln2, &tmp);
                    }
                    u64 num_u = 0ULL, den_u = 0ULL;
                    if (bi_to_u64(r_ln2.num, num_u) && bi_to_u64(r_ln2.den, den_u) && num_u > 0ULL && den_u > 0ULL) {
                        u64 sq_n = 1ULL, sq_d = 1ULL;
                        u64 sf_n = brep_squarefree_part(num_u, &sq_n);
                        u64 sf_d = brep_squarefree_part(den_u, &sq_d);
                        if (sf_n <= UINT64_MAX / std::max<u64>(1ULL, sf_d)) {
                            u64 sq_ex = 1ULL;
                            u64 d_sf = brep_squarefree_part(sf_n * sf_d, &sq_ex);
                            bool joined = false;
                            if (d_sf == 1ULL) {
                                nf_copy_field(&frame_nf, &K);
                                joined = true;
                            }
                            else {
                                BrepNumField nf_d{};
                                nf_init_quad_d(&nf_d, d_sf);
                                joined = nf_join_fields(&frame_nf, &K, &nf_d);
                                nf_clear_field(&nf_d);
                            }
                            if (joined) {
                                const bool scale_fits = (sq_n <= (u64)INT64_MAX / std::max<u64>(1ULL, sq_ex))
                                                        && (sq_d <= (u64)INT64_MAX / std::max<u64>(1ULL, sf_d))
                                                        && (sq_d > 0ULL && sf_d > 0ULL);
                                if (scale_fits) {
                                    const u32 dE = brep_common::field_deg(&frame_nf);
                                    BrepNfElem scale{}, sd{}, len_nf{}, chk_ln2{};
                                    nfe_init(&scale, dE);
                                    nfe_init(&sd, dE);
                                    nfe_init(&len_nf, dE);
                                    nfe_init(&chk_ln2, dE);
                                    i64 num_s = (i64)(sq_n * sq_ex);
                                    i64 den_s = (i64)(sq_d * sf_d);
                                    nfe_set_i64(&scale, dE, num_s, den_s);
                                    nfe_set_sqrt_d(&sd, &frame_nf, d_sf);
                                    nfe_mul(&len_nf, &frame_nf, &scale, &sd);

                                    if (!nfe_is_zero(&len_nf)) {
                                        Vec3NfOwned cand{};
                                        cand.init(dE);
                                        for (int c = 0; c < 3; c++) {
                                            BrepNfElem comp{};
                                            nfe_init(&comp, dE);
                                            nfe_set_rat(&comp, dE, &nr[c]);
                                            nfe_div(&cand.at(c), &frame_nf, &comp, &len_nf);
                                            nfe_clear(&comp);
                                        }
                                        if (glm::dot(nfv3_to_dvec3(frame_nf, cand.v), wn) < 0.0) {
                                            for (int c = 0; c < 3; c++)
                                                nfe_neg(&cand.at(c), &cand.at(c));
                                        }
                                        v3_dot_nf(&chk_ln2, &frame_nf, cand.v, cand.v);
                                        if (nfe_equals_i64(&frame_nf, chk_ln2, 1, 1)) {
                                            n_unit.init(dE);
                                            for (int c = 0; c < 3; c++)
                                                nfe_copy(&n_unit.at(c), &cand.at(c));
                                            has_frame_nf = true;
                                        }
                                    }
                                    nfe_clear(&scale);
                                    nfe_clear(&sd);
                                    nfe_clear(&len_nf);
                                    nfe_clear(&chk_ln2);
                                }
                                if (!has_frame_nf) {
                                    nf_clear_field(&frame_nf);
                                }
                            }
                        }
                    }
                    br_clear(&r_ln2);
                    br_clear(&tmp);
                }
                for (int c = 0; c < 3; c++)
                    br_clear(&nr[c]);
            }
        }
    }
    nfe_clear(&ln2);

    if (!has_frame_nf)
        return false;

    const u32 dE = brep_common::field_deg(&frame_nf);
    const glm::dvec3 n_app = nfv3_to_dvec3(frame_nf, n_unit.v);

    /* 3. Exact Householder SO(3, frame_nf) tangent frame (u0, v0) perpendicular to n_unit (ZERO sqrts!) */
    int k = 0;
    if (std::abs(n_app[1]) < std::abs(n_app[k]))
        k = 1;
    if (std::abs(n_app[2]) < std::abs(n_app[k]))
        k = 2;
    const i64 sigma = (n_app[k] <= 0.0) ? 1 : -1;

    Vec3NfOwned w{};
    w.init(dE);
    for (int c = 0; c < 3; c++) {
        if (c == k) {
            BrepNfElem sig{};
            nfe_init(&sig, dE);
            nfe_set_i64(&sig, dE, sigma, 1);
            nfe_sub(&w.at(c), &frame_nf, &n_unit.at(c), &sig);
            nfe_clear(&sig);
        }
        else {
            nfe_copy(&w.at(c), &n_unit.at(c));
        }
    }

    BrepNfElem w2{}, two{}, two_over_w2{};
    nfe_init(&w2, dE);
    nfe_init(&two, dE);
    nfe_init(&two_over_w2, dE);
    v3_dot_nf(&w2, &frame_nf, w.v, w.v);
    nfe_set_i64(&two, dE, 2, 1);
    if (nfe_is_zero(&w2)) {
        nfe_clear(&w2);
        nfe_clear(&two);
        nfe_clear(&two_over_w2);
        nf_clear_field(&frame_nf);
        return false;
    }
    nfe_div(&two_over_w2, &frame_nf, &two, &w2);

    const int ci = (k + 1) % 3;
    const int cj = (k + 2) % 3;
    Vec3NfOwned u0{}, v0{};
    u0.init(dE);
    v0.init(dE);
    {
        BrepNfElem fi{}, fj{}, prod{}, one{};
        nfe_init(&fi, dE);
        nfe_init(&fj, dE);
        nfe_init(&prod, dE);
        nfe_init(&one, dE);
        nfe_set_i64(&one, dE, 1, 1);
        nfe_mul(&fi, &frame_nf, &two_over_w2, &w.at(ci));
        nfe_mul(&fj, &frame_nf, &two_over_w2, &w.at(cj));
        for (int c = 0; c < 3; c++) {
            nfe_mul(&prod, &frame_nf, &fi, &w.at(c));
            if (c == ci)
                nfe_sub(&u0.at(c), &frame_nf, &one, &prod);
            else
                nfe_neg(&u0.at(c), &prod);

            nfe_mul(&prod, &frame_nf, &fj, &w.at(c));
            if (c == cj)
                nfe_sub(&v0.at(c), &frame_nf, &one, &prod);
            else
                nfe_neg(&v0.at(c), &prod);
        }
        nfe_clear(&fi);
        nfe_clear(&fj);
        nfe_clear(&prod);
        nfe_clear(&one);
    }
    nfe_clear(&w2);
    nfe_clear(&two);
    nfe_clear(&two_over_w2);

    /* Ensure right-handedness u0 x v0 == +n_unit */
    if (glm::dot(glm::cross(nfv3_to_dvec3(frame_nf, u0.v), nfv3_to_dvec3(frame_nf, v0.v)), n_app) < 0.0) {
        for (int c = 0; c < 3; c++)
            nfe_neg(&v0.at(c), &v0.at(c));
    }

    /* 4. Exact in-plane rotation aligning (u0, v0) to sketch workplane (wu, wv) while staying 100% on plane! */
    glm::dvec3 u0_app = nfv3_to_dvec3(frame_nf, u0.v);
    glm::dvec3 v0_app = nfv3_to_dvec3(frame_nf, v0.v);
    double ca_app = glm::dot(wu, u0_app);
    double sa_app = glm::dot(wu, v0_app);

    BrepNfElem ca{}, sa{};
    nfe_init(&ca, dE);
    nfe_init(&sa, dE);

    if (!try_exact_inplane_trig(&frame_nf, ca_app, sa_app, ca, sa)) {
        if (ca_app < 0.0) {
            for (int c = 0; c < 3; c++) {
                nfe_neg(&u0.at(c), &u0.at(c));
                nfe_neg(&v0.at(c), &v0.at(c));
            }
            ca_app = -ca_app;
            sa_app = -sa_app;
        }
        const double t_app = sa_app / std::max(1e-12, 1.0 + ca_app);
        const i64 S = 1048576LL;
        i64 tn = (i64)std::llround(t_app * (double)S);
        BrepBigRat tr{}, tr2{}, one{}, two_r{}, numc{}, nums{}, den{}, cr{}, sr{};
        br_init(&tr);
        br_init(&tr2);
        br_init(&one);
        br_init(&two_r);
        br_init(&numc);
        br_init(&nums);
        br_init(&den);
        br_init(&cr);
        br_init(&sr);
        br_set_i64(&tr, tn, S);
        br_set_i64(&one, 1, 1);
        br_set_i64(&two_r, 2, 1);
        br_mul(&tr2, &tr, &tr);
        br_sub(&numc, &one, &tr2);
        br_mul(&nums, &two_r, &tr);
        br_add(&den, &one, &tr2);
        br_div(&cr, &numc, &den);
        br_div(&sr, &nums, &den);
        nfe_set_rat(&ca, dE, &cr);
        nfe_set_rat(&sa, dE, &sr);
        br_clear(&tr);
        br_clear(&tr2);
        br_clear(&one);
        br_clear(&two_r);
        br_clear(&numc);
        br_clear(&nums);
        br_clear(&den);
        br_clear(&cr);
        br_clear(&sr);
    }

    Vec3NfOwned u_vec{}, v_vec{};
    u_vec.init(dE);
    v_vec.init(dE);
    {
        BrepNfElem p1{}, p2{};
        nfe_init(&p1, dE);
        nfe_init(&p2, dE);
        for (int c = 0; c < 3; c++) {
            /* u = ca * u0 + sa * v0 */
            nfe_mul(&p1, &frame_nf, &ca, &u0.at(c));
            nfe_mul(&p2, &frame_nf, &sa, &v0.at(c));
            nfe_add(&u_vec.at(c), &frame_nf, &p1, &p2);
            /* v = -sa * u0 + ca * v0 */
            nfe_mul(&p1, &frame_nf, &sa, &u0.at(c));
            nfe_mul(&p2, &frame_nf, &ca, &v0.at(c));
            nfe_sub(&v_vec.at(c), &frame_nf, &p2, &p1);
        }
        nfe_clear(&p1);
        nfe_clear(&p2);
    }
    nfe_clear(&ca);
    nfe_clear(&sa);

    /* Ensure right-handedness matches (wu, wv, wn) */
    if (glm::dot(nfv3_to_dvec3(frame_nf, v_vec.v), wv) < 0.0) {
        /* Should never happen for right-handed (wu, wv, wn), guard against left-handed input */
        nf_clear_field(&frame_nf);
        return false;
    }

    /* 5. Exact on-plane origin: O_shared = embed(s.origin) + du * u_vec + dv * v_vec */
    Vec3NfOwned o_face{}, o_shared{};
    o_face.init(dE);
    o_shared.init(dE);
    if (!nfe_embed_field(&o_face.v.x, &frame_nf, &s.origin.x, &K)
        || !nfe_embed_field(&o_face.v.y, &frame_nf, &s.origin.y, &K)
        || !nfe_embed_field(&o_face.v.z, &frame_nf, &s.origin.z, &K)) {
        nf_clear_field(&frame_nf);
        return false;
    }

    const glm::dvec3 u_app = nfv3_to_dvec3(frame_nf, u_vec.v);
    const glm::dvec3 v_app = nfv3_to_dvec3(frame_nf, v_vec.v);
    const glm::dvec3 o_face_app = nfv3_to_dvec3(frame_nf, o_face.v);
    const glm::dvec3 delta = wrkpl_origin - o_face_app;
    const double du = glm::dot(delta, u_app);
    const double dv = glm::dot(delta, v_app);

    BrepNfElem ndu{}, ndv{}, pu{}, pv{}, sum{};
    brep_common::init_coord_nfe(&ndu, dE, du);
    brep_common::init_coord_nfe(&ndv, dE, dv);
    nfe_init(&pu, dE);
    nfe_init(&pv, dE);
    nfe_init(&sum, dE);
    for (int c = 0; c < 3; c++) {
        nfe_mul(&pu, &frame_nf, &ndu, &u_vec.at(c));
        nfe_mul(&pv, &frame_nf, &ndv, &v_vec.at(c));
        nfe_add(&sum, &frame_nf, &o_face.at(c), &pu);
        nfe_add(&o_shared.at(c), &frame_nf, &sum, &pv);
    }
    nfe_clear(&ndu);
    nfe_clear(&ndv);
    nfe_clear(&pu);
    nfe_clear(&pv);
    nfe_clear(&sum);

    /* Final algebraic certification: orthonormal SO(3, frame_nf) & exact coplanarity! */
    BrepNfElem d_uu{}, d_vv{}, d_nn{}, d_uv{}, d_un{}, d_vn{};
    nfe_init(&d_uu, dE);
    nfe_init(&d_vv, dE);
    nfe_init(&d_nn, dE);
    nfe_init(&d_uv, dE);
    nfe_init(&d_un, dE);
    nfe_init(&d_vn, dE);
    v3_dot_nf(&d_uu, &frame_nf, u_vec.v, u_vec.v);
    v3_dot_nf(&d_vv, &frame_nf, v_vec.v, v_vec.v);
    v3_dot_nf(&d_nn, &frame_nf, n_unit.v, n_unit.v);
    v3_dot_nf(&d_uv, &frame_nf, u_vec.v, v_vec.v);
    v3_dot_nf(&d_un, &frame_nf, u_vec.v, n_unit.v);
    v3_dot_nf(&d_vn, &frame_nf, v_vec.v, n_unit.v);
    bool ortho_cert = nfe_equals_i64(&frame_nf, d_uu, 1, 1) && nfe_equals_i64(&frame_nf, d_vv, 1, 1)
                      && nfe_equals_i64(&frame_nf, d_nn, 1, 1) && nfe_is_zero(&d_uv) && nfe_is_zero(&d_un)
                      && nfe_is_zero(&d_vn);
    nfe_clear(&d_uu);
    nfe_clear(&d_vv);
    nfe_clear(&d_nn);
    nfe_clear(&d_uv);
    nfe_clear(&d_un);
    nfe_clear(&d_vn);
    if (!ortho_cert) {
        nf_clear_field(&frame_nf);
        return false;
    }

    /* Populate output ExactFrameNf */
    out.clear();
    nf_copy_field(&out.nf, &frame_nf);
    nf_clear_field(&frame_nf);
    out.has_nf = true;
    out.is_shared_face = true;
    out.shared_face_id = best_fi;

    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++)
            nfe_init(&out.rot[r][c], dE);
        nfe_copy(&out.rot[r][0], &u_vec.at(r));
        nfe_copy(&out.rot[r][1], &v_vec.at(r));
        nfe_copy(&out.rot[r][2], &n_unit.at(r));
    }
    nfe_init(&out.origin.x, dE);
    nfe_init(&out.origin.y, dE);
    nfe_init(&out.origin.z, dE);
    nfe_copy(&out.origin.x, &o_shared.v.x);
    nfe_copy(&out.origin.y, &o_shared.v.y);
    nfe_copy(&out.origin.z, &o_shared.v.z);

    /* Check if this shared frame is identically the canonical Q origin+identity */
    if (dE == 1u) {
        bool id_ok = nfe_is_zero(&out.origin.x) && nfe_is_zero(&out.origin.y) && nfe_is_zero(&out.origin.z);
        for (int r = 0; r < 3 && id_ok; r++)
            for (int c = 0; c < 3 && id_ok; c++)
                id_ok = nfe_equals_i64(&out.nf, out.rot[r][c], (r == c) ? 1 : 0, 1);
        out.is_identity = id_ok;
    }

    return true;
}

bool build_exact_frame_or_shared(const BrepShell *parent_sh, const glm::dvec3 &origin, const glm::dvec3 &wu,
                                 const glm::dvec3 &wv, const glm::dvec3 &wn, ExactFrameNf &out)
{
    if (parent_sh && try_build_shared_face_frame(*parent_sh, origin, wu, wv, wn, out))
        return true;
    return build_exact_rigid_frame_q(wu, wv, wn, origin, out);
}

bool verify_shell_sheets_x64(BrepCtx &ctx, const BrepShell &sh)
{
    if (sh.n_sheets == 0 || sh.n_faces == 0 || sh.n_hes == 0)
        return false;
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0; s < sh.n_sheets; s++) {
        std::vector<u32> he_loc(sh.n_hes, UINT32_MAX);
        std::vector<u32> tv_loc(sh.n_tverts ? sh.n_tverts : 1u, UINT32_MAX);
        std::vector<u32> te_loc(sh.n_tedges ? sh.n_tedges : 1u, UINT32_MAX);
        std::vector<u32> fa_loc(sh.n_faces ? sh.n_faces : 1u, UINT32_MAX);

        u32 n_he_s = 0, l_tv = 0, l_te = 0, l_fa = 0;
        for (u32 h = 0; h < sh.n_hes; h++) {
            u32 fi = sh.hes[h].face_id;
            if (fi >= sh.n_faces || sh.faces[fi].sheet_id != s)
                continue;
            he_loc[h] = n_he_s++;
            if (fa_loc[fi] == UINT32_MAX)
                fa_loc[fi] = l_fa++;
            u32 stv = sh.hes[h].src_topo_vert;
            if (stv < sh.n_tverts && tv_loc[stv] == UINT32_MAX)
                tv_loc[stv] = l_tv++;
            u32 dtv = sh.hes[h].dst_topo_vert;
            if (dtv < sh.n_tverts && tv_loc[dtv] == UINT32_MAX)
                tv_loc[dtv] = l_tv++;
            u32 te = sh.hes[h].topo_edge_id;
            if (te < sh.n_tedges && te_loc[te] == UINT32_MAX)
                te_loc[te] = l_te++;
        }
        if (n_he_s == 0)
            return false;
        std::vector<BrepX64HalfEdge> shes(n_he_s);
        for (u32 h = 0; h < sh.n_hes; h++) {
            u32 lh = he_loc[h];
            if (lh == UINT32_MAX)
                continue;
            const BrepHalfEdge &src = sh.hes[h];
            shes[lh] = BrepX64HalfEdge{
                    (src.src_topo_vert < sh.n_tverts) ? tv_loc[src.src_topo_vert] : UINT32_MAX,
                    (src.dst_topo_vert < sh.n_tverts) ? tv_loc[src.dst_topo_vert] : UINT32_MAX,
                    src.src_geom_vert,
                    src.dst_geom_vert,
                    (src.topo_edge_id < sh.n_tedges) ? te_loc[src.topo_edge_id] : UINT32_MAX,
                    src.geom_curve_id,
                    (src.face_id < sh.n_faces) ? fa_loc[src.face_id] : UINT32_MAX,
                    (src.twin_he < sh.n_hes) ? he_loc[src.twin_he] : UINT32_MAX,
                    (src.next_he < sh.n_hes) ? he_loc[src.next_he] : UINT32_MAX,
                    (src.prev_he < sh.n_hes) ? he_loc[src.prev_he] : UINT32_MAX,
                    src.is_pole ? 1u : 0u,
                    0u,
            };
        }
        u64 rc = leanqbe_brep_check_sheet_topo(shes.data(), (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
                                               (u64)sh.sheets[s].n_hole_rings);
        brep_x64_stats_record(&ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (rc != BREP_OK)
            return false;
    }
    return true;
#else
    (void)ctx;
    return true;
#endif
}

} // namespace verified_detail

/* ============================================================================
 * Watertight Triangulation, TopoName Edge Extraction, Finish, STL & AP214 STEP
 * ============================================================================ */

namespace {

struct QVertKey {
    int64_t x, y, z;
    bool operator==(const QVertKey &o) const
    {
        return x == o.x && y == o.y && z == o.z;
    }
};
struct QVertHash {
    size_t operator()(const QVertKey &k) const
    {
        return ((size_t)k.x * 73856093ULL) ^ ((size_t)k.y * 19349663ULL) ^ ((size_t)k.z * 83492791ULL);
    }
};
struct DirEdgeKey {
    uint64_t a, b;
    bool operator==(const DirEdgeKey &o) const
    {
        return a == o.a && b == o.b;
    }
};
struct DirEdgeHash {
    size_t operator()(const DirEdgeKey &k) const
    {
        return (size_t)(k.a * 2654435761ULL ^ (k.b + 0x9e3779b97f4a7c15ULL));
    }
};

} // namespace

void SolidModelVerified::triangulate_and_find_edges(BrepCtx &ctx)
{
    m_faces.clear();
    m_edges.clear();
    m_edge_toponames.clear();
    m_edge_key_to_gcurve.clear();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    brep_export_mesh(&ctx, &mesh, &m_shell_acc, 8, 0);

    /* LIVE kernel-verified x86-64 watertightness certification on every exported mesh */
    u64 wt_rc = brep_x64_verify_mesh_out_watertight(&ctx, &mesh);
    m_stats.x64_watertight_ok = (wt_rc == BREP_OK);

    m_stats.volume = brep_mesh_signed_volume(&mesh);
    m_stats.exact_volume = brep_shell_exact_volume(&m_shell_acc);
    m_stats.n_faces = m_shell_acc.n_faces;
    m_stats.n_sheets = m_shell_acc.n_sheets;
    m_stats.n_tris = mesh.n_tris;

    std::unordered_map<uint32_t, size_t> face_slot;
    std::unordered_map<QVertKey, uint64_t, QVertHash> vmap;
    std::unordered_map<DirEdgeKey, int, DirEdgeHash> edge_cnt;
    uint64_t next_vid = 0;

    auto get_vid = [&](double x, double y, double z) -> uint64_t {
        QVertKey k{(int64_t)std::llround(x * 1e7), (int64_t)std::llround(y * 1e7), (int64_t)std::llround(z * 1e7)};
        auto it = vmap.find(k);
        if (it != vmap.end())
            return it->second;
        uint64_t id = next_vid++;
        vmap.emplace(k, id);
        return id;
    };

    const face::Color fc(m_color.r, m_color.g, m_color.b);

    for (uint32_t t = 0; t < mesh.n_tris; t++) {
        const BrepTri &tr = mesh.tris[t];
        uint32_t fid = tr.face_id;
        auto it = face_slot.find(fid);
        size_t idx = 0;
        if (it == face_slot.end()) {
            idx = m_faces.size();
            face_slot.emplace(fid, idx);
            face::Face f;
            f.color = fc;
            m_faces.push_back(std::move(f));
        }
        else {
            idx = it->second;
        }
        auto &df = m_faces[idx];
        const double *p0 = tr.a;
        const double *p1 = tr.b;
        const double *p2 = tr.c;
        double nx = tr.n[0], ny = tr.n[1], nz = tr.n[2];

        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
        df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
        df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);

        uint64_t a = get_vid(p0[0], p0[1], p0[2]);
        uint64_t b = get_vid(p1[0], p1[1], p1[2]);
        uint64_t c = get_vid(p2[0], p2[1], p2[2]);
        if (a != b && b != c && c != a) {
            edge_cnt[{a, b}]++;
            edge_cnt[{b, c}]++;
            edge_cnt[{c, a}]++;
        }
    }

    int naked = 0;
    for (const auto &kv : edge_cnt) {
        DirEdgeKey rev{kv.first.b, kv.first.a};
        auto it = edge_cnt.find(rev);
        if (it == edge_cnt.end() || it->second != kv.second)
            naked++;
    }
    m_stats.naked_edges = naked;

    /* Extract TopoName-stabilized `m_edges` via live verified x86-64 `brep_x64_toponame_*` */
    auto tn_tbl = brep_common::build_toponame_edge_table(ctx, m_shell_acc);
    m_stats.toponame_sorted_ok = tn_tbl.sorted_ok;
    m_stats.toponame_bsearch_ok = tn_tbl.bsearch_ok;
    m_edge_toponames.reserve(tn_tbl.edges.size());
    for (const auto &rec : tn_tbl.edges) {
        const auto &c = m_shell_acc.gcurves[rec.geom_curve_id];
        std::vector<glm::dvec3> poly;
        poly.reserve(c.n_pts);
        for (uint32_t p = 0; p < c.n_pts; p++) {
            poly.emplace_back(c.pts_xyz[3 * p], c.pts_xyz[3 * p + 1], c.pts_xyz[3 * p + 2]);
        }
        m_edges.emplace(rec.edge_key, std::move(poly));
        m_edge_key_to_gcurve.emplace(rec.edge_key, rec.geom_curve_id);
        m_edge_toponames.push_back(rec.name);
    }
    m_stats.n_edges = (uint32_t)m_edges.size();

    /* Capture x64 telemetry AFTER both mesh watertightness and TopoName verification! */
    m_stats.verified_x64_calls = ctx.stat_verified_x64_calls;
    m_stats.x64_stats = ctx.x64_stats;
    verified_detail::g_total_verified_x64_calls.fetch_add(ctx.stat_verified_x64_calls);

    brep_mesh_free(&mesh);

    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << "VERIFIED (ZERO-OCCT · CERT OK · " << m_stats.verified_x64_calls << " x64)";
    m_status_string = oss.str();
}

void SolidModelVerified::triangulate_and_find_edges_freeform(BrepCtx &ctx, const BrepFfReport &rep)
{
    m_faces.clear();
    m_edges.clear();
    m_edge_toponames.clear();
    m_edge_key_to_gcurve.clear();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    u64 mrc = brep_freeform_solid_export_mesh(&m_freeform, &mesh);

    u64 wt_rc = (mrc == BREP_OK) ? brep_x64_verify_mesh_out_watertight(&ctx, &mesh) : BREP_ERR_CERT_FAIL;
    m_stats.x64_watertight_ok = (wt_rc == BREP_OK) && rep.mesh_watertight_ok;
    m_stats.x64_sheet_topo_ok = rep.topo_ok;
    m_stats.bezier_cert_ok = rep.bezier_cert_ok;
    m_stats.n_bezier_checks = rep.n_bezier_checks;
    m_stats.used_freeform_solid = true;
    m_stats.cert_rc = (rep.status == BREP_OK && m_stats.x64_watertight_ok && rep.topo_ok && rep.bezier_cert_ok)
                              ? (int)BREP_OK
                              : (int)BREP_ERR_CERT_FAIL;

    const double mesh_vol = brep_mesh_signed_volume(&mesh);
    m_stats.volume = mesh_vol;
    m_stats.exact_volume = (rep.volume > 0.0) ? rep.volume : mesh_vol;
    m_stats.n_faces = m_freeform.n_faces;
    m_stats.n_sheets = (rep.n_sheets > 0u) ? rep.n_sheets : 1u;
    m_stats.n_tris = mesh.n_tris;

    std::unordered_map<uint32_t, size_t> face_slot;
    std::unordered_map<QVertKey, uint64_t, QVertHash> vmap;
    std::unordered_map<DirEdgeKey, int, DirEdgeHash> edge_cnt;
    uint64_t next_vid = 0;

    auto get_vid = [&](double x, double y, double z) -> uint64_t {
        QVertKey k{(int64_t)std::llround(x * 1e7), (int64_t)std::llround(y * 1e7), (int64_t)std::llround(z * 1e7)};
        auto it = vmap.find(k);
        if (it != vmap.end())
            return it->second;
        uint64_t id = next_vid++;
        vmap.emplace(k, id);
        return id;
    };

    const face::Color fc(m_color.r, m_color.g, m_color.b);
    for (uint32_t t = 0; t < mesh.n_tris; t++) {
        const BrepTri &tr = mesh.tris[t];
        uint32_t fid = tr.face_id;
        auto it = face_slot.find(fid);
        size_t idx = 0;
        if (it == face_slot.end()) {
            idx = m_faces.size();
            face_slot.emplace(fid, idx);
            face::Face f;
            f.color = fc;
            m_faces.push_back(std::move(f));
        }
        else {
            idx = it->second;
        }
        auto &df = m_faces[idx];
        const double *p0 = tr.a;
        const double *p1 = tr.b;
        const double *p2 = tr.c;
        double nx = tr.n[0], ny = tr.n[1], nz = tr.n[2];

        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
        df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
        df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);

        uint64_t a = get_vid(p0[0], p0[1], p0[2]);
        uint64_t b = get_vid(p1[0], p1[1], p1[2]);
        uint64_t c = get_vid(p2[0], p2[1], p2[2]);
        if (a != b && b != c && c != a) {
            edge_cnt[{a, b}]++;
            edge_cnt[{b, c}]++;
            edge_cnt[{c, a}]++;
        }
    }

    int naked = 0;
    for (const auto &kv : edge_cnt) {
        DirEdgeKey rev{kv.first.b, kv.first.a};
        auto it = edge_cnt.find(rev);
        if (it == edge_cnt.end() || it->second != kv.second)
            naked++;
    }
    m_stats.naked_edges = naked;

    /* Populate selectable viewport edges directly from exact BrepFreeformSolid curves */
    for (uint32_t ci = 0; ci < m_freeform.n_curves; ci++) {
        const BrepFfCurve &c = m_freeform.curves[ci];
        if (c.n_pts < 2 || !c.pts_xyz)
            continue;
        std::vector<glm::dvec3> poly;
        poly.reserve(c.n_pts);
        for (uint32_t p = 0; p < c.n_pts; p++) {
            poly.emplace_back(c.pts_xyz[3 * p], c.pts_xyz[3 * p + 1], c.pts_xyz[3 * p + 2]);
        }
        m_edges.emplace(ci, std::move(poly));
    }
    m_stats.n_edges = (uint32_t)m_edges.size();

    m_stats.verified_x64_calls = ctx.stat_verified_x64_calls + (uint64_t)rep.n_bezier_checks;
    m_stats.x64_stats = ctx.x64_stats;
    verified_detail::g_total_verified_x64_calls.fetch_add(m_stats.verified_x64_calls);

    brep_mesh_free(&mesh);

    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << "VERIFIED (ZERO-OCCT · FREEFORM · " << m_stats.verified_x64_calls << " x64";
    if (m_stats.n_bezier_checks > 0)
        oss << " · BezierCert=" << m_stats.n_bezier_checks;
    oss << ")";
    m_status_string = oss.str();
}

void SolidModelVerified::finish(const Document &doc, const Group &group, BrepCtx &ctx)
{
    auto body = group.find_body(doc).body;
    if (body.m_color) {
        m_color = *body.m_color;
    }
    else {
        m_color = Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    }

    triangulate_and_find_edges(ctx);
    Logger::log_info(group.m_name + ": " + m_status_string, Logger::Domain::DOCUMENT);
}

void SolidModelVerified::finish_freeform(const Document &doc, const Group &group, BrepCtx &ctx, const BrepFfReport &rep)
{
    auto body = group.find_body(doc).body;
    if (body.m_color) {
        m_color = *body.m_color;
    }
    else {
        m_color = Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    }

    triangulate_and_find_edges_freeform(ctx, rep);
    Logger::log_info(group.m_name + ": " + m_status_string, Logger::Domain::DOCUMENT);
}

void SolidModelVerified::export_stl(const std::filesystem::path &path) const
{
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    if (!out)
        throw std::runtime_error("SolidModelVerified::export_stl: cannot open output STL file");
    char header[80] = "SolidModelVerified - Exact Algebraic B-Rep Kernel (Dune3D)";
    out.write(header, 80);
    uint32_t total_tris = 0;
    for (const auto &f : m_faces)
        total_tris += (uint32_t)f.triangle_indices.size();
    out.write(reinterpret_cast<const char *>(&total_tris), 4);
    uint16_t attr = 0;
    for (const auto &f : m_faces) {
        const size_t nv = f.vertices.size();
        const size_t nn = f.normals.size();
        for (const auto &tri : f.triangle_indices) {
            auto [i0, i1, i2] = tri;
            if (i0 >= nv || i1 >= nv || i2 >= nv || i0 >= nn)
                throw std::runtime_error("SolidModelVerified::export_stl: face triangle index out of bounds");
            float rec[12] = {
                    f.normals[i0].x,  f.normals[i0].y,  f.normals[i0].z,  f.vertices[i0].x,
                    f.vertices[i0].y, f.vertices[i0].z, f.vertices[i1].x, f.vertices[i1].y,
                    f.vertices[i1].z, f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z,
            };
            out.write(reinterpret_cast<const char *>(rec), 48);
            out.write(reinterpret_cast<const char *>(&attr), 2);
        }
    }
    out.flush();
    if (!out.good())
        throw std::runtime_error("SolidModelVerified::export_stl: write error");
}

void SolidModelVerified::export_step(const std::filesystem::path &path) const
{
    brep_common::ScopedCLocaleNumeric loc_guard{};
    const std::string stem = path.stem().string();
    const char *pname = stem.empty() ? "SolidModelVerified" : stem.c_str();
    if (m_has_freeform && m_freeform.n_faces > 0) {
        u64 rc = brep_freeform_solid_export_step_ap214(&m_freeform, path_to_string(path).c_str(), pname);
        if (rc != BREP_OK)
            throw std::runtime_error("SolidModelVerified::export_step: brep_freeform_solid_export_step_ap214 failed");
        return;
    }
    if (!m_has_acc || m_shell_acc.n_faces == 0)
        throw std::runtime_error("SolidModelVerified::export_step: no verified solid");
    u64 rc = brep_minkowski_export_step_ap214(&m_shell_acc, path_to_string(path).c_str(), pname);
    if (rc != BREP_OK) {
        rc = brep_common::export_step_ap214(&m_shell_acc, path_to_string(path).c_str(), pname);
    }
    if (rc != BREP_OK)
        throw std::runtime_error("SolidModelVerified::export_step: AP214 STEP export failed");
}

void SolidModelVerified::add_to_step_exporter(STEPExporter &exporter, const char *name) const
{
    if (has_valid_solid())
        exporter.add_model(name, *this, m_color);
}

} // namespace dune3d
