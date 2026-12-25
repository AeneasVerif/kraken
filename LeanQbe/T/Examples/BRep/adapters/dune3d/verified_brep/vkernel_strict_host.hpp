/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V1b/V5c Thin Strict Verified-Only Host Adapter (`vkernel_strict_host.hpp`):
 * Drives ONLY kernel-verified SysV x86-64 machine-code objects (ZERO OCCT,
 * ZERO unverified C11 B-Rep producer code): arena growth on BREP_ERR_CAPACITY,
 * exact ABI descriptor packing, UI-only earclip marshaling, verified 2D HLR,
 * verified analytic box fillets/rounding, verified cyclotomic Q(cos 2pi/n)
 * polar frames, & atomic STEP/SVG/DXF I/O.
 */
#pragma once

#define BREP_LINK_VERIFIED_X64_PROFILE_PROD       1
#define BREP_LINK_VERIFIED_X64_XFORM_PROD         1
#define BREP_LINK_VERIFIED_X64_MINKP              1
#define BREP_LINK_VERIFIED_X64_BSP3D              1
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL    1
#define BREP_LINK_VERIFIED_X64_VKERNEL_POLY       1
#define BREP_LINK_VERIFIED_X64_VKERNEL_ALG        1
#define BREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI 1
#define BREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD   1
#define BREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL     1
#define BREP_LINK_VERIFIED_VKAB_X64               1
#define BREP_LINK_VERIFIED_VKCAD3D_X64            1
#define BREP_LINK_VERIFIED_X64_VKERNEL_HLR        1
#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET     1
#define BREP_LINK_VERIFIED_X64_STEP_V2            1
#define BREP_LINK_VERIFIED_STEP_V3_X64            1

#include "brep_vkernel_poly_proto.h"
#include "brep_vkernel_alg_proto.h"
#include "brep_vkernel_hlr_proto.h"
#include "brep_vkernel_fillet_proto.h"
#include "brep_vkernel_analytic_bool_proto.h"
#include "brep_vkernel_cad3d_proto.h"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <locale>
#include <sstream>
#include <string>
#include <vector>
#if !defined(_WIN32)
#include <unistd.h>
#endif
#ifdef __cplusplus
extern "C" {
#endif
typedef struct { uint32_t v_from, v_to, twin, next, prev, face_id, curve_id, flags; } StrictDcel2DHe;
typedef struct { uint32_t face_id, rep_he, cycle_len, orient, enclosed_face, flags, he_offset, comp_id; } StrictDcel2DCycle;
typedef struct { uint64_t n_verts, n_he, n_faces, n_cycles, n_components, pad0, pad1, pad2; } StrictDcel2DEuler;
static_assert(sizeof(StrictDcel2DHe) == 32 && sizeof(StrictDcel2DCycle) == 32 && sizeof(StrictDcel2DEuler) == 64, "DCEL2D ABI");
extern uint64_t leanqbe_brep_dcel2d_check_twins(const StrictDcel2DHe *, uint64_t, uint64_t, uint64_t);
extern uint64_t leanqbe_brep_dcel2d_check_cycles(const StrictDcel2DHe *, uint64_t, const StrictDcel2DCycle *, uint64_t, uint64_t, uint64_t);
extern uint64_t leanqbe_brep_dcel2d_check_euler_components(const StrictDcel2DEuler *, const StrictDcel2DCycle *, uint64_t);
#ifdef __cplusplus
}
#endif
namespace dune3d::vkstrict {

inline std::atomic<uint64_t> g_strict_x64_calls{0};
inline std::atomic<uint64_t> g_tmp_seq{0};
inline void count_x64(uint64_t n = 1ULL) { g_strict_x64_calls.fetch_add(n, std::memory_order_relaxed); }
inline uint64_t total_x64_calls() { return g_strict_x64_calls.load(std::memory_order_relaxed); }
inline void reset_x64_calls() { g_strict_x64_calls.store(0ULL, std::memory_order_relaxed); }
inline bool fail(std::string &err, const std::string &msg) { err = msg; return false; }
inline uint64_t uabs_i64(int64_t x) { return (x < 0) ? (0ULL - (uint64_t)x) : (uint64_t)x; }
inline uint64_t gcd_u64(uint64_t a, uint64_t b) { count_x64(); return leanqbe_brep_vk_gcd_u64(a, b); }
inline uint64_t lcm_u64_capped(uint64_t a, uint64_t b, uint64_t cap) {
    if (!a || !b) return 0ULL;
    uint64_t q = a / gcd_u64(a, b);
    return (q > cap / b) ? 0ULL : (q * b);
}
inline void gcd_reduce4(int64_t &a, int64_t &b, int64_t &c, int64_t &d) {
    uint64_t g = gcd_u64(gcd_u64(uabs_i64(a), uabs_i64(b)), gcd_u64(uabs_i64(c), uabs_i64(d)));
    if (g > 1ULL) { a /= (int64_t)g; b /= (int64_t)g; c /= (int64_t)g; d /= (int64_t)g; }
}
inline bool checked_round_i64(double v, int64_t sd, int64_t bound, int64_t &out, std::string &err) {
    if (!std::isfinite(v) || sd < 1 || bound < 0) return fail(err, "non-finite value or invalid scale");
    double sv = v * (double)sd;
    if (!std::isfinite(sv) || std::abs(sv) > (double)bound) return fail(err, "scaled coordinate exceeds exact integer bound");
    int64_t rv = (int64_t)std::llround(sv);
    if (uabs_i64(rv) > (uint64_t)bound) return fail(err, "rounded coordinate exceeds exact integer bound");
    out = rv;
    return true;
}
inline std::filesystem::path make_unique_tmp_path(const std::filesystem::path &base) {
    uint64_t seq = g_tmp_seq.fetch_add(1ULL, std::memory_order_relaxed);
    uint64_t pid = 0ULL;
#if !defined(_WIN32)
    pid = (uint64_t)::getpid();
#endif
    std::filesystem::path tmp = base;
    tmp += ".strict_tmp." + std::to_string(pid) + "." + std::to_string(seq);
    return tmp;
}

struct StrictShell {
    VkPolyShellHdr hdr{};
    std::vector<VkPolyVert> verts; std::vector<VkPolySurf> surfs;
    std::vector<VkPolyFace> faces; std::vector<VkPolyLoop> loops; std::vector<VkPolyHe> hes;
    void reserve_caps(size_t nv, size_t ns, size_t nf, size_t nl, size_t nh) {
        verts.assign(std::max<size_t>(nv, 16), {}); surfs.assign(std::max<size_t>(ns, 16), {});
        faces.assign(std::max<size_t>(nf, 16), {}); loops.assign(std::max<size_t>(nl, 16), {});
        hes.assign(std::max<size_t>(nh, 64), {});   hdr = {};
    }
    VkPolyShellBufs bufs() { return {verts.data(), verts.size(), surfs.data(), surfs.size(), faces.data(), faces.size(), loops.data(), loops.size(), hes.data(), hes.size()}; }
    VkPolyShellBufs const_bufs() const { return const_cast<StrictShell *>(this)->bufs(); }
    void shrink_to_hdr() { verts.resize((size_t)hdr.n_verts); surfs.resize((size_t)hdr.n_surfs); faces.resize((size_t)hdr.n_faces); loops.resize((size_t)hdr.n_loops); hes.resize((size_t)hdr.n_hes); }
    bool valid() const { return hdr.n_faces > 0 && hdr.n_verts > 0 && hdr.n_hes > 0; }
};
inline bool check_shell_wf(const StrictShell &sh) {
    if (!sh.valid()) return false;
    VkPolyShellBufs b = sh.const_bufs(); count_x64();
    return leanqbe_brep_vk_check_shell_wf(&sh.hdr, &b) == BREP_OK;
}
inline uint64_t dominant_proj_for_normal(int64_t pa, int64_t pb, int64_t pc) {
    uint64_t aa = uabs_i64(pa), ab = uabs_i64(pb), ac = uabs_i64(pc);
    if (ac >= aa && ac >= ab) return (pc > 0) ? 0ULL : 1ULL;
    if (ab >= aa && ab > ac)  return (pb > 0) ? 2ULL : 3ULL;
    return (pa > 0) ? 4ULL : 5ULL;
}
inline void proj_uv_i64(const VkPolyVert &v, uint64_t proj, int64_t &u, int64_t &vv) {
    const int64_t c[3] = {v.x, v.y, v.z};
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2}, kV[6] = {1, 0, 0, 2, 2, 1};
    u = c[kU[proj % 6]]; vv = c[kV[proj % 6]];
}
inline void vert_to_double(const StrictShell &sh, uint64_t vi, double &x, double &y, double &z) {
    const VkPolyVert &v = sh.verts[vi]; const double den = (double)v.w * (double)sh.hdr.scale_den;
    x = (double)v.x / den; y = (double)v.y / den; z = (double)v.z / den;
}

inline int64_t choose_scale_den(const std::vector<double> &vals, std::string &err) {
    double max_abs = 0.0;
    for (double v : vals) {
        if (!std::isfinite(v)) { err = "non-finite coordinate"; return 0; }
        max_abs = std::max(max_abs, std::abs(v));
    }
    if (max_abs > (double)VKPOLY_COORD_BOUND) { err = "coordinate exceeds 2^18 exact integer bound"; return 0; }
    constexpr int64_t kCands[] = {1, 10, 100, 1000};
    for (int64_t sd : kCands) {
        if (max_abs * (double)sd > 131072.0) continue;
        bool exact = true;
        for (double v : vals) if (std::abs(v * sd - std::round(v * sd)) > 1e-6) { exact = false; break; }
        if (exact) return sd;
    }
    for (int i = 3; i >= 0; i--) if (max_abs * (double)kCands[i] <= 131072.0) return kCands[i];
    return 1;
}

inline bool validate_loop_dcel2d(uint64_t n_pts) {
    if (n_pts < 3ULL || n_pts > 4096ULL) return false;
    const uint32_t n = (uint32_t)n_pts;
    std::vector<StrictDcel2DHe> hes(2u * n);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nxt = (i + 1u) % n, prv = (i + n - 1u) % n;
        hes[i] = {i, nxt, n + i, nxt, prv, 1u, i, 5u};
        hes[n + i] = {nxt, i, i, n + prv, n + nxt, 0u, i, 1u};
    }
    StrictDcel2DCycle cycs[2] = {{1u, 0u, n, 1u, 1u, 0u, 0u, 0u}, {0u, n, n, 0u, 0u, 2u, n, 0u}};
    StrictDcel2DEuler eu{n_pts, 2ULL * n_pts, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL};
    count_x64(3ULL);
    return leanqbe_brep_dcel2d_check_twins(hes.data(), 2ULL * n_pts, n_pts, 2ULL) == BREP_OK
        && leanqbe_brep_dcel2d_check_cycles(hes.data(), 2ULL * n_pts, cycs, 2ULL, 2ULL, 1ULL) == BREP_OK
        && leanqbe_brep_dcel2d_check_euler_components(&eu, cycs, 2ULL) == BREP_OK;
}

inline bool earclip_face_2d(const std::vector<VkPolyPt2> &pts, const std::vector<VkPolyLoop2> &loops,
                            std::vector<VkPolyTri2> &out_tris, int64_t &out_area2) {
    if (pts.size() < 3 || loops.empty()) return false;
    size_t rcap = pts.size() + 2 * loops.size() + 16, hcap = loops.size() + 8, tcap = rcap + 16;
    for (int a = 0; a < 6; a++) {
        std::vector<uint64_t> ring(rcap), ho(hcap), hr(hcap);
        out_tris.resize(tcap);
        VkPolyEarOut eo{ring.data(), rcap, ho.data(), hr.data(), hcap, out_tris.data(), tcap, 0ULL, 0LL, 0ULL};
        count_x64();
        uint64_t rc = leanqbe_brep_vk_bridge_and_earclip_face(pts.data(), pts.size(), loops.data(), loops.size(), &eo);
        if (rc == BREP_OK) { out_tris.resize((size_t)eo.n_tris); out_area2 = eo.total_area2; return true; }
        if (rc != BREP_ERR_CAPACITY) return false;
        rcap *= 2; hcap *= 2; tcap *= 2;
    }
    return false;
}

inline double shell_signed_volume(const StrictShell &sh) {
    if (!sh.valid()) return 0.0;
    bool all_w1 = true;
    for (uint64_t i = 0; i < sh.hdr.n_verts && all_w1; i++)
        all_w1 = (sh.verts[i].w == 1LL && uabs_i64(sh.verts[i].x) <= VKPOLY_COORD_BOUND
               && uabs_i64(sh.verts[i].y) <= VKPOLY_COORD_BOUND && uabs_i64(sh.verts[i].z) <= VKPOLY_COORD_BOUND);
    if (all_w1) {
        VkPolyShellBufs b = sh.const_bufs(); VkPolyI128 v6{}; count_x64();
        if (leanqbe_brep_vk_shell_signed_vol6(&sh.hdr, &b, &v6) == BREP_OK) {
            long double sd = (long double)sh.hdr.scale_den;
            return (double)(((long double)v6.hi * 18446744073709551616.0L + (long double)v6.lo) / (6.0L * sd * sd * sd));
        }
    }
    double v6 = 0.0;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        uint64_t flp = sh.faces[f].first_loop; double ax, ay, az;
        vert_to_double(sh, sh.hes[sh.loops[flp].first_he].v0, ax, ay, az);
        for (uint64_t lk = 0; lk < sh.faces[f].n_loops; lk++) {
            const VkPolyLoop &lp = sh.loops[flp + lk]; uint64_t cur = lp.first_he;
            for (uint64_t hk = 0; hk < lp.n_hes; hk++, cur = sh.hes[cur].next) {
                double ux, uy, uz, vx, vy, vz;
                vert_to_double(sh, sh.hes[cur].v0, ux, uy, uz); vert_to_double(sh, sh.hes[cur].v1, vx, vy, vz);
                v6 += ax * (uy * vz - uz * vy) - ay * (ux * vz - uz * vx) + az * (ux * vy - uy * vx);
            }
        }
    }
    return v6 / 6.0;
}

/* 1. Verified Extrude: NativeBRepProfileProd -> VKernelPoly.from_profile_prod -> check_shell_wf. */
inline bool produce_extrude(const std::vector<BrepProfLoop> &loops, const std::vector<BrepProfSeg> &segs,
                            int64_t z0, int64_t z1, int64_t scale_den, uint64_t bot_tag, uint64_t top_tag,
                            StrictShell &out, std::string &err) {
    if (loops.empty() || segs.size() < 3 || scale_den < 1) return fail(err, "invalid extrude inputs");
    const uint64_t m = segs.size();
    BrepProfInput inp{loops.data(), loops.size(), segs.data(), m};
    BrepProfExtrudeParams ext{z0, z1, bot_tag, top_tag};
    size_t vcap = (size_t)(2 * m + 16), scap = (size_t)(m + 16), hcap = (size_t)(6 * m + 32);
    std::vector<BrepProfVert3> pv; std::vector<BrepProfSurf> ps;
    std::vector<BrepProfFace>  pf; std::vector<BrepProfHe>   ph;
    BrepProfCounts pc{}; uint64_t rc = BREP_ERR_CAPACITY;
    for (int a = 0; a < 6; a++, vcap *= 2, scap *= 2, hcap *= 2) {
        pv.resize(vcap); ps.resize(scap); pf.resize(scap); ph.resize(hcap);
        BrepProfOutBufs pb{pv.data(), vcap, ps.data(), scap, pf.data(), scap, ph.data(), hcap};
        count_x64(); rc = leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc);
        if (rc == BREP_OK) break;
        if (rc != BREP_ERR_CAPACITY) return fail(err, "ProfileProd extrude failed (rc=" + std::to_string(rc) + ")");
    }
    count_x64();
    if (rc != BREP_OK || leanqbe_brep_prof_check_shell_watertight(ph.data(), pc.n_hes, pc.n_verts, pc.n_faces) != BREP_OK)
        return fail(err, "ProfileProd extrude watertight check failed");
    BrepProfOutBufs pb{pv.data(), pv.size(), ps.data(), ps.size(), pf.data(), pf.size(), ph.data(), ph.size()};
    size_t nv = (size_t)pc.n_verts + 16, ns = (size_t)pc.n_surfs + 16, nl = (size_t)(2 * loops.size() + m + 16), nh = (size_t)pc.n_hes + 32;
    for (int a = 0; a < 6; a++, nv *= 2, ns *= 2, nl *= 2, nh *= 2) {
        out.reserve_caps(nv, ns, ns, nl, nh); VkPolyShellBufs ob = out.bufs();
        count_x64(); rc = leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &ob, &out.hdr);
        if (rc == BREP_OK) { out.hdr.scale_den = scale_den; out.shrink_to_hdr(); return check_shell_wf(out) ? true : fail(err, "check_shell_wf failed"); }
        if (rc != BREP_ERR_CAPACITY) return fail(err, "from_profile_prod failed (rc=" + std::to_string(rc) + ")");
    }
    return fail(err, "from_profile_prod capacity exhausted");
}

/* Exact plane synthesis for flat revolved faces: validates ALL loops + orients outward via full outer loop signed area (reflex-corner safe!). */
inline bool compute_exact_face_plane(const std::vector<VkPolyVert> &verts,
                                     const std::vector<uint64_t> &fvs_outer,
                                     const std::vector<uint64_t> &fvs_all,
                                     int64_t &pa, int64_t &pb, int64_t &pc, int64_t &pd) {
    if (fvs_outer.size() < 3) return false;
    for (uint64_t vi : fvs_all) {
        if (vi >= verts.size()) return false;
        const VkPolyVert &v = verts[vi];
        if (v.w < 1LL || v.w > (int64_t)VKPOLY_HOM_BOUND || uabs_i64(v.x) > VKPOLY_HOM_BOUND
            || uabs_i64(v.y) > VKPOLY_HOM_BOUND || uabs_i64(v.z) > VKPOLY_HOM_BOUND) return false;
    }
    auto abs128 = [](__int128 x) { return x < 0 ? (unsigned __int128)(-(x + 1)) + 1 : (unsigned __int128)x; };
    auto gcd128 = [](unsigned __int128 a, unsigned __int128 b) { while (b) { auto r = a % b; a = b; b = r; } return a; };
    const VkPolyVert &v0 = verts[fvs_outer[0]];
    bool found = false;
    for (size_t i = 1; i + 1 < fvs_outer.size() && !found; i++) {
        const VkPolyVert &v1 = verts[fvs_outer[i]], &v2 = verts[fvs_outer[i + 1]];
        __int128 e1x = (__int128)v1.x * v0.w - (__int128)v0.x * v1.w, e1y = (__int128)v1.y * v0.w - (__int128)v0.y * v1.w, e1z = (__int128)v1.z * v0.w - (__int128)v0.z * v1.w;
        __int128 e2x = (__int128)v2.x * v0.w - (__int128)v0.x * v2.w, e2y = (__int128)v2.y * v0.w - (__int128)v0.y * v2.w, e2z = (__int128)v2.z * v0.w - (__int128)v0.z * v2.w;
        __int128 nx = e1y * e2z - e1z * e2y, ny = e1z * e2x - e1x * e2z, nz = e1x * e2y - e1y * e2x;
        if (!nx && !ny && !nz) continue;
        __int128 a = nx * v0.w, b = ny * v0.w, c = nz * v0.w, d = -(nx * v0.x + ny * v0.y + nz * v0.z);
        auto g = gcd128(gcd128(abs128(a), abs128(b)), gcd128(abs128(c), abs128(d)));
        if (g > 1) { a /= (__int128)g; b /= (__int128)g; c /= (__int128)g; d /= (__int128)g; }
        if (abs128(a) > VKPOLY_COORD_BOUND || abs128(b) > VKPOLY_COORD_BOUND || abs128(c) > VKPOLY_COORD_BOUND || abs128(d) > VKPOLY_PLANE_D_BOUND) return false;
        pa = (int64_t)a; pb = (int64_t)b; pc = (int64_t)c; pd = (int64_t)d;
        found = true;
    }
    if (!found) return false;
    for (uint64_t vi : fvs_all)
        if ((__int128)pa * verts[vi].x + (__int128)pb * verts[vi].y + (__int128)pc * verts[vi].z + (__int128)pd * verts[vi].w != 0) return false;

    /* Orient outward using exact full-loop signed area on right-handed dominant projection (immune to reflex first corner!). */
    uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
    uint64_t w_lcm = 1ULL;
    for (uint64_t vi : fvs_outer) {
        w_lcm = lcm_u64_capped(w_lcm, (uint64_t)verts[vi].w, VKPOLY_HOM_BOUND);
        if (!w_lcm) return false;
    }
    __int128 area2 = 0;
    const size_t n = fvs_outer.size();
    for (size_t i = 0; i < n; i++) {
        const VkPolyVert &va = verts[fvs_outer[i]], &vb = verts[fvs_outer[(i + 1) % n]];
        int64_t ua = 0, s_a = 0, ub = 0, s_b = 0;
        proj_uv_i64(va, proj, ua, s_a); proj_uv_i64(vb, proj, ub, s_b);
        __int128 ma = (__int128)(w_lcm / (uint64_t)va.w), mb = (__int128)(w_lcm / (uint64_t)vb.w);
        area2 += ((__int128)ua * ma) * ((__int128)s_b * mb) - ((__int128)ub * mb) * ((__int128)s_a * ma);
    }
    if (area2 == 0) return false;
    if (area2 < 0) { pa = -pa; pb = -pb; pc = -pc; pd = -pd; }
    return true;
}

/* 2. Verified Revolve/Lathe: NativeBRepProfileProd -> planar-faceted VkPolyShell -> check_shell_wf. */
inline bool produce_revolve_planar(const std::vector<BrepProfLoop> &loops, const std::vector<BrepProfSeg> &segs,
                                   const BrepProfRevolveParams &rev, int64_t scale_den, StrictShell &out, std::string &err) {
    if (loops.empty() || segs.size() < 3 || scale_den < 1) return fail(err, "invalid revolve inputs");
    for (const auto &s : segs) if (s.kind != BREP_PPROD_SEG_LINE) return fail(err, "curved revolve requires Stage V3/V4");
    BrepProfInput inp{loops.data(), loops.size(), segs.data(), segs.size()};
    BrepProfCounts meas{}, pc{}; count_x64();
    if (leanqbe_brep_prof_revolve_measure(&inp, &rev, &meas) != BREP_OK) return fail(err, "revolve_measure failed");
    std::vector<BrepProfVert3> pv(meas.n_verts + 8); std::vector<BrepProfSurf> ps(meas.n_surfs + 8);
    std::vector<BrepProfFace>  pf(meas.n_faces + 8); std::vector<BrepProfHe>   ph(meas.n_hes + 16);
    BrepProfOutBufs pb{pv.data(), pv.size(), ps.data(), ps.size(), pf.data(), pf.size(), ph.data(), ph.size()};
    count_x64(2ULL);
    if (leanqbe_brep_prof_produce_revolve(&inp, &rev, &pb, &pc) != BREP_OK
        || leanqbe_brep_prof_check_shell_watertight(ph.data(), pc.n_hes, pc.n_verts, pc.n_faces) != BREP_OK)
        return fail(err, "ProfileProd produce_revolve failed");
    if (!rev.full_360 && pc.n_faces < 2ULL) return fail(err, "partial revolve missing cap faces");
    const uint64_t nl_tot = (rev.full_360 ? 0ULL : 2ULL * loops.size()) + (pc.n_faces - (rev.full_360 ? 0ULL : 2ULL));
    out.reserve_caps((size_t)pc.n_verts, (size_t)pc.n_faces, (size_t)pc.n_faces, (size_t)nl_tot, (size_t)pc.n_hes);
    for (uint64_t i = 0; i < pc.n_verts; i++) {
        int64_t x = pv[i].x, y = pv[i].y, z = pv[i].z, w = pv[i].w;
        if (w < 1LL) return fail(err, "non-positive revolved vertex weight");
        gcd_reduce4(x, y, z, w); out.verts[i] = {x, y, z, w};
    }
    std::vector<uint64_t> old2new(pc.n_hes, UINT64_MAX), new2old; new2old.reserve((size_t)pc.n_hes);
    uint64_t lp_cur = 0;
    for (uint64_t f = 0; f < pc.n_faces; f++) {
        out.faces[f] = {f, lp_cur, pf[f].n_loops, pf[f].origin_tag};
        std::vector<uint64_t> fvs_outer, fvs_all;
        for (uint64_t li = 0; li < pf[f].n_loops; li++) {
            if (lp_cur >= out.loops.size()) return fail(err, "revolve loop buffer capacity exceeded");
            uint64_t st_he = UINT64_MAX;
            for (uint64_t h = 0; h < pc.n_hes; h++) if (ph[h].face == f && ph[h].loop == li) { st_he = h; break; }
            if (st_he == UINT64_MAX) return fail(err, "revolve face missing loop HE");
            uint64_t he0 = new2old.size(), cur = st_he, cnt = 0;
            do {
                if (old2new[cur] != UINT64_MAX || cnt > pc.n_hes) return fail(err, "revolve non-simple loop");
                old2new[cur] = new2old.size(); new2old.push_back(cur);
                if (li == 0) fvs_outer.push_back(ph[cur].v0);
                fvs_all.push_back(ph[cur].v0);
                cur = ph[cur].next; cnt++;
            } while (cur != st_he);
            out.loops[lp_cur++] = {f, he0, cnt, (li > 0 && !rev.full_360 && f < 2) ? loops[li].is_hole : 0ULL};
        }
        int64_t pa = 0, pb_p = 0, pc_p = 0, pd = 0;
        if (!compute_exact_face_plane(out.verts, fvs_outer, fvs_all, pa, pb_p, pc_p, pd))
            return fail(err, "revolve face plane synthesis/incidence failed");
        out.surfs[f] = {VKPOLY_SURF_PLANE, pa, pb_p, pc_p, pd, 1LL, 0ULL, pf[f].origin_tag};
    }
    if (new2old.size() != (size_t)pc.n_hes || lp_cur != nl_tot) return fail(err, "revolve packing mismatch");
    for (uint64_t nh = 0; nh < pc.n_hes; nh++) {
        const BrepProfHe &oh = ph[new2old[nh]];
        out.hes[nh] = {oh.v0, oh.v1, old2new[oh.twin], old2new[oh.next], old2new[oh.prev], out.faces[oh.face].first_loop + oh.loop};
    }
    out.hdr = {pc.n_verts, pc.n_faces, pc.n_faces, lp_cur, pc.n_hes, scale_den, 1ULL, 0ULL};
    out.shrink_to_hdr();
    return check_shell_wf(out) ? true : fail(err, "revolve shell failed check_shell_wf");
}

inline int64_t compute_w1_scale_den(const StrictShell &sh) {
    uint64_t lcm_w = 1ULL;
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        lcm_w = lcm_u64_capped(lcm_w, (uint64_t)sh.verts[i].w, VKPOLY_COORD_BOUND);
        if (!lcm_w) return 0;
    }
    uint64_t sd = lcm_w * (uint64_t)sh.hdr.scale_den;
    return (sd > VKPOLY_COORD_BOUND) ? 0 : (int64_t)sd;
}

inline bool rescale_shell_to_w1(const StrictShell &in, int64_t target_sd, StrictShell &out, std::string &err) {
    if (!in.valid() || target_sd < 1 || target_sd > (int64_t)VKPOLY_COORD_BOUND || (target_sd % in.hdr.scale_den) != 0)
        return fail(err, "invalid scale_den for grid normalization");
    out = in; const int64_t k_sd = target_sd / in.hdr.scale_den;
    for (uint64_t i = 0; i < out.hdr.n_verts; i++) {
        int64_t w = out.verts[i].w; if ((k_sd % w) != 0) return fail(err, "vertex weight does not divide grid");
        int64_t m = k_sd / w;
        __int128 nx = (__int128)out.verts[i].x * m, ny = (__int128)out.verts[i].y * m, nz = (__int128)out.verts[i].z * m;
        if (nx < -(int64_t)VKPOLY_COORD_BOUND || nx > (int64_t)VKPOLY_COORD_BOUND || ny < -(int64_t)VKPOLY_COORD_BOUND
            || ny > (int64_t)VKPOLY_COORD_BOUND || nz < -(int64_t)VKPOLY_COORD_BOUND || nz > (int64_t)VKPOLY_COORD_BOUND)
            return fail(err, "rescaled vertex exceeds 2^18 bound");
        out.verts[i] = {(int64_t)nx, (int64_t)ny, (int64_t)nz, 1LL};
    }
    for (uint64_t s = 0; s < out.hdr.n_surfs; s++) {
        if (out.surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = (__int128)out.surfs[s].p3 * k_sd;
        if (pd < -(int64_t)VKPOLY_PLANE_D_BOUND || pd > (int64_t)VKPOLY_PLANE_D_BOUND) return fail(err, "plane offset exceeds 2^38");
        int64_t a = out.surfs[s].p0, b = out.surfs[s].p1, c = out.surfs[s].p2, d = (int64_t)pd;
        gcd_reduce4(a, b, c, d);
        out.surfs[s].p0 = a; out.surfs[s].p1 = b; out.surfs[s].p2 = c; out.surfs[s].p3 = d;
    }
    out.hdr.scale_den = target_sd;
    return check_shell_wf(out) ? true : fail(err, "rescaled shell failed check_shell_wf");
}

/* Harmonize scale_den on a shell (preserving homogeneous w >= 1 when needed for multi-shell merge). */
inline bool rescale_shell_sd_hom(const StrictShell &in, int64_t target_sd, StrictShell &out, std::string &err) {
    if (in.hdr.scale_den == target_sd) { out = in; return true; }
    if (!in.valid() || target_sd < 1 || target_sd > (int64_t)VKPOLY_COORD_BOUND || (target_sd % in.hdr.scale_den) != 0)
        return fail(err, "invalid scale_den for multi-shell merge");
    out = in; const int64_t k_sd = target_sd / in.hdr.scale_den;
    for (uint64_t i = 0; i < out.hdr.n_verts; i++) {
        uint64_t g = gcd_u64((uint64_t)k_sd, (uint64_t)out.verts[i].w);
        int64_t mul = k_sd / (int64_t)g, nw = out.verts[i].w / (int64_t)g;
        __int128 nx = (__int128)out.verts[i].x * mul, ny = (__int128)out.verts[i].y * mul, nz = (__int128)out.verts[i].z * mul;
        if (nx < -(int64_t)VKPOLY_HOM_BOUND || nx > (int64_t)VKPOLY_HOM_BOUND || ny < -(int64_t)VKPOLY_HOM_BOUND
            || ny > (int64_t)VKPOLY_HOM_BOUND || nz < -(int64_t)VKPOLY_HOM_BOUND || nz > (int64_t)VKPOLY_HOM_BOUND)
            return fail(err, "merged homogeneous vertex exceeds 2^30 bound");
        out.verts[i] = {(int64_t)nx, (int64_t)ny, (int64_t)nz, nw};
    }
    for (uint64_t s = 0; s < out.hdr.n_surfs; s++) {
        if (out.surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = (__int128)out.surfs[s].p3 * k_sd;
        if (pd < -(int64_t)VKPOLY_PLANE_D_BOUND || pd > (int64_t)VKPOLY_PLANE_D_BOUND) return fail(err, "merged plane offset exceeds 2^38");
        int64_t a = out.surfs[s].p0, b = out.surfs[s].p1, c = out.surfs[s].p2, d = (int64_t)pd;
        gcd_reduce4(a, b, c, d);
        out.surfs[s].p0 = a; out.surfs[s].p1 = b; out.surfs[s].p2 = c; out.surfs[s].p3 = d;
    }
    out.hdr.scale_den = target_sd;
    return check_shell_wf(out) ? true : fail(err, "merged shell failed check_shell_wf");
}

/* 3. Shared Verified XformProd Runner (rigid xform, det=-1 mirror, linear & polar arrays). */
template <typename ProducerFn>
inline bool run_xform_op(const StrictShell &src_in, uint64_t n_copies, ProducerFn &&prod, StrictShell &out, std::string &err) {
    if (n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES) return fail(err, "xform copy count outside [1, 4096]");
    int64_t sd = compute_w1_scale_den(src_in); StrictShell src;
    if (!sd || !rescale_shell_to_w1(src_in, sd, src, err)) return false;
    std::vector<BrepXformVert>  xvi(src.hdr.n_verts), xvo(src.hdr.n_verts * n_copies);
    std::vector<BrepXformPlane> xpi(src.hdr.n_faces), xpo(src.hdr.n_faces * n_copies);
    std::vector<BrepXformHe>    xhi(src.hdr.n_hes),   xho(src.hdr.n_hes * n_copies);
    VkPolyXformPackBufs xpb{xvi.data(), xvi.size(), xpi.data(), xpi.size(), xhi.data(), xhi.size()};
    VkPolyShellBufs sb = src.const_bufs(); BrepXformShellIn xin{}; count_x64();
    if (leanqbe_brep_vk_to_xform_in(&src.hdr, &sb, &xpb, &xin) != BREP_OK) return fail(err, "to_xform_in failed");
    BrepXformShellOut xout{xvo.data(), xvo.size(), 0ULL, xpo.data(), xpo.size(), 0ULL, xho.data(), xho.size(), 0ULL, 0ULL, 0LL, 0ULL};
    count_x64();
    if (prod(&xin, &xout, sd) != BREP_OK) return fail(err, "XformProd producer failed");
    out.reserve_caps((size_t)xout.n_verts, (size_t)xout.n_faces, (size_t)xout.n_faces, (size_t)(src.hdr.n_loops * n_copies), (size_t)xout.n_he);
    VkPolyShellBufs ob = out.bufs(); count_x64();
    if (leanqbe_brep_vk_from_xform_out(&xout, &src.hdr, &sb, &ob, &out.hdr) != BREP_OK) return fail(err, "from_xform_out failed");
    out.shrink_to_hdr();
    return check_shell_wf(out) ? true : fail(err, "xform output failed check_shell_wf");
}

inline bool apply_xform_mat(const StrictShell &src, const BrepXformMat3 &mat, StrictShell &out, std::string &err) {
    int64_t ds = 0; count_x64();
    if (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) != BREP_OK) return fail(err, "non-orthogonal matrix");
    return run_xform_op(src, 1ULL, [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t) { return leanqbe_brep_xform_produce_shell(in, &mat, 0ULL, xo); }, out, err);
}
inline bool produce_linear_array(const StrictShell &src, int64_t dx, int64_t dy, int64_t dz, uint64_t n_copies, StrictShell &out, std::string &err) {
    return run_xform_op(src, n_copies, [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t sd) -> uint64_t {
        int64_t m = sd / src.hdr.scale_den;
        __int128 sx = (__int128)dx * m, sy = (__int128)dy * m, sz = (__int128)dz * m;
        if (sx < -BREP_XFORM_COORD_BOUND || sx > BREP_XFORM_COORD_BOUND || sy < -BREP_XFORM_COORD_BOUND
            || sy > BREP_XFORM_COORD_BOUND || sz < -BREP_XFORM_COORD_BOUND || sz > BREP_XFORM_COORD_BOUND)
            return BREP_ERR_CERT_FAIL;
        return leanqbe_brep_xform_produce_linear_array(in, (int64_t)sx, (int64_t)sy, (int64_t)sz, n_copies, xo);
    }, out, err);
}
inline bool produce_polar_array(const StrictShell &src, const std::vector<BrepXformMat3> &mats, StrictShell &out, std::string &err) {
    if (mats.empty()) return fail(err, "empty polar matrices");
    return run_xform_op(src, mats.size(), [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t) { return leanqbe_brep_xform_produce_polar_array(in, mats.data(), mats.size(), xo); }, out, err);
}

/* 4. Verified Chamfer & Minkowski Offset (MinkowskiProd -> VKernelPoly.materialize_hspaces). */
inline bool materialize_hspaces_raw(const std::vector<BrepMinkPlane> &planes, int64_t sd, StrictShell &out,
                                    uint64_t &out_rc, std::string &err) {
    size_t vcap = 256, fcap = planes.size() + 16, hcap = 1024, fvcap = 256;
    out_rc = BREP_ERR_CAPACITY;
    for (int a = 0; a < 4; a++, vcap *= 2, fcap *= 2, hcap *= 2, fvcap *= 2) {
        out.reserve_caps(vcap, fcap, fcap, fcap, hcap);
        std::vector<uint64_t> fv(fvcap), aux(fvcap);
        VkPolyMatWork mw{fv.data(), fvcap, aux.data(), fvcap, {}, {}};
        VkPolyShellBufs ob = out.bufs(); count_x64();
        out_rc = leanqbe_brep_vk_materialize_hspaces(planes.data(), planes.size(), &mw, &ob, &out.hdr);
        if (out_rc == BREP_OK) {
            out.hdr.scale_den = sd; out.shrink_to_hdr();
            return check_shell_wf(out) ? true : fail(err, "materialized shell failed check_shell_wf");
        }
        if (out_rc != BREP_ERR_CAPACITY) return fail(err, "materialize_hspaces failed (rc=" + std::to_string(out_rc) + ")");
    }
    return false;
}

inline bool materialize_hspaces(const std::vector<BrepMinkPlane> &planes, int64_t sd, StrictShell &out, std::string &err) {
    if (planes.size() < 4 || planes.size() > VKPOLY_MAX_HSPACES) return fail(err, "half-space count outside [4,64]");
    uint64_t rc = BREP_ERR_CAPACITY;
    if (materialize_hspaces_raw(planes, sd, out, rc, err)) return true;
    if (rc != BREP_ERR_CAPACITY) return false;
    /* Note: `brep_vk_reduce_cramer_vert` also returns `BREP_ERR_CAPACITY` when a reduced 3x3
     * Cramer numerator `|x_num|/g` exceeds `VKPOLY_HOM_BOUND (2^30)` on high-grid rotated planes.
     * Downscale the grid denominator by exact divisors of `sd`, STRICTLY rejecting any candidate
     * whose physical plane shift `|d_old/sd - d_new/nsd| / |n|` exceeds 5e-4 mm! */
    static constexpr int64_t kDivs[] = {2, 4, 5, 8, 10, 16, 20, 25, 40, 50, 80, 100, 200, 400, 500, 1000};
    for (int64_t div : kDivs) {
        if (div > sd || (sd % div) != 0) continue;
        int64_t nsd = sd / div;
        std::vector<BrepMinkPlane> scaled = planes;
        double max_shift = 0.0;
        for (size_t pi = 0; pi < planes.size(); pi++) {
            const auto &orig = planes[pi];
            double nlen = std::sqrt((double)orig.a*orig.a + (double)orig.b*orig.b + (double)orig.c*orig.c);
            int64_t nd = (int64_t)std::llround((double)orig.d / (double)div);
            if (nlen > 1e-12) {
                double shift = std::abs((double)orig.d / (double)sd - (double)nd / (double)nsd) / nlen;
                if (shift > max_shift) max_shift = shift;
            }
            scaled[pi].d = nd;
            gcd_reduce4(scaled[pi].a, scaled[pi].b, scaled[pi].c, scaled[pi].d);
        }
        if (max_shift > 5e-4) continue;
        std::string ign;
        if (materialize_hspaces_raw(scaled, nsd, out, rc, ign)) return true;
    }
    return fail(err, "materialize_hspaces capacity exhausted");
}

inline bool shell_extract_convex_hspaces(const StrictShell &sh, std::vector<BrepMinkPlane> &out_pl, std::string &err) {
    if (!sh.valid() || sh.hdr.n_shells != 1ULL) return fail(err, "chamfer/offset requires single convex shell");
    out_pl.clear();
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        const VkPolySurf &sf = sh.surfs[sh.faces[f].surf_id];
        if (sf.kind != VKPOLY_SURF_PLANE) return fail(err, "non-planar face unsupported in chamfer");
        int64_t a = sf.p0, b = sf.p1, c = sf.p2, d = sf.p3;
        if (sf.orient < 0LL) { a = -a; b = -b; c = -c; d = -d; }
        gcd_reduce4(a, b, c, d);
        if (uabs_i64(a) > VKPOLY_HSPACE_N_BOUND || uabs_i64(b) > VKPOLY_HSPACE_N_BOUND
            || uabs_i64(c) > VKPOLY_HSPACE_N_BOUND || uabs_i64(d) > VKPOLY_HSPACE_D_BOUND)
            return fail(err, "face plane exceeds half-space bound");
        for (uint64_t v = 0; v < sh.hdr.n_verts; v++)
            if ((__int128)a * sh.verts[v].x + (__int128)b * sh.verts[v].y + (__int128)c * sh.verts[v].z + (__int128)d * sh.verts[v].w > 0)
                return fail(err, "non-convex solid chamfer requires Stage V5b verified local ops");
        out_pl.push_back({a, b, c, d});
    }
    return true;
}

struct ChamferEdgeSpec { uint64_t face1, face2; int64_t s1, s2, setback; };

inline bool produce_chamfer_convex(const StrictShell &src, const std::vector<ChamferEdgeSpec> &edges, StrictShell &out, std::string &err) {
    std::vector<BrepMinkPlane> base, ch_pl, all_pl;
    if (edges.empty() || !shell_extract_convex_hspaces(src, base, err)) return false;
    for (const auto &e : edges) {
        if (e.face1 >= base.size() || e.face2 >= base.size() || e.face1 == e.face2) return fail(err, "invalid chamfer faces");
        BrepMinkPlane cp{}; count_x64();
        if (leanqbe_brep_minkp_make_edge_chamfer_plane(&base[e.face1], &base[e.face2], e.s1, e.s2, e.setback, &cp) != BREP_OK)
            return fail(err, "make_edge_chamfer_plane failed");
        ch_pl.push_back(cp);
    }
    std::vector<BrepBsp3DNode> nodes(base.size() + ch_pl.size() + 4);
    BrepBsp3DBuf bsp{nodes.data(), nodes.size(), 0ULL, 0ULL};
    count_x64(2ULL);
    if (leanqbe_brep_minkp_produce_chamfer_bsp(base.data(), base.size(), ch_pl.data(), ch_pl.size(), &bsp) != BREP_OK
        || leanqbe_brep_bsp3d_check_tree_wf(bsp.nodes, bsp.count) != BREP_OK) return fail(err, "chamfer BSP failed");
    for (uint64_t i = 0; i < base.size() + ch_pl.size(); i++) all_pl.push_back({bsp.nodes[i].a, bsp.nodes[i].b, bsp.nodes[i].c, bsp.nodes[i].d});
    return materialize_hspaces(all_pl, src.hdr.scale_den, out, err);
}

inline bool produce_erode_convex(const StrictShell &src, int64_t r_grid, uint64_t metric, uint64_t mask, StrictShell &out, std::string &err) {
    std::vector<BrepMinkPlane> base, er_pl;
    if (!shell_extract_convex_hspaces(src, base, err)) return false;
    std::vector<BrepBsp3DNode> nodes(base.size() + 4); BrepBsp3DBuf bsp{nodes.data(), nodes.size(), 0ULL, 0ULL};
    count_x64();
    if (leanqbe_brep_minkp_produce_erode_bsp(base.data(), base.size(), r_grid, metric, mask, &bsp) != BREP_OK)
        return fail(err, "produce_erode_bsp failed");
    for (uint64_t i = 0; i < base.size(); i++) er_pl.push_back({bsp.nodes[i].a, bsp.nodes[i].b, bsp.nodes[i].c, bsp.nodes[i].d});
    return materialize_hspaces(er_pl, src.hdr.scale_den, out, err);
}

/* 5. Verified Total Polyhedral Boolean (shell_to_bsp -> PolyBoolTotal -> pbt_polys_to_shell). */
inline bool shell_to_bsp(const StrictShell &sh, std::vector<BrepBsp3DNode> &out_nodes, std::string &err) {
    size_t ncap = std::max<size_t>((size_t)sh.hdr.n_faces * 8 + 64, 128), pcap = std::max<size_t>((size_t)sh.hdr.n_faces * 32 + 256, 2048);
    size_t scap = std::max<size_t>((size_t)sh.hdr.n_faces * 4 + 64, 256), ecap = std::max<size_t>((size_t)sh.hdr.n_verts * 2 + 256, 512);
    VkPolyShellBufs sb = sh.const_bufs();
    for (int a = 0; a < 6; a++, ncap *= 2, pcap *= 2, scap *= 2, ecap *= 2) {
        out_nodes.resize(ncap);
        std::vector<uint64_t> pool(pcap), sn(scap), ss(scap), sl(scap), ev(ecap), er(ecap * 2), eho(64), ehr(64);
        std::vector<VkPolyPt2> ep(ecap); std::vector<VkPolyLoop2> el(64); std::vector<VkPolyTri2> et(ecap * 2);
        VkPolyEarOut eo{er.data(), er.size(), eho.data(), ehr.data(), 64ULL, et.data(), et.size(), 0ULL, 0LL, 0ULL};
        VkPolyBspWork w{pool.data(), pcap, sn.data(), ss.data(), sl.data(), scap, ep.data(), el.data(), ev.data(), &eo, ecap, 64ULL, {}, {}};
        BrepBsp3DBuf buf{out_nodes.data(), ncap, 0ULL, 0ULL}; count_x64();
        uint64_t rc = leanqbe_brep_vk_shell_to_bsp(&sh.hdr, &sb, &w, &buf);
        if (rc == BREP_OK) {
            out_nodes.resize((size_t)buf.count); count_x64(2ULL);
            return (leanqbe_brep_bsp3d_check_tree_wf(out_nodes.data(), out_nodes.size()) == BREP_OK
                 && leanqbe_brep_vk_bsp_eval_inf(out_nodes.data(), out_nodes.size()) == 0ULL) ? true : fail(err, "Bsp3D post-check failed");
        }
        if (rc != BREP_ERR_CAPACITY) return fail(err, "shell_to_bsp failed (rc=" + std::to_string(rc) + ")");
    }
    return fail(err, "shell_to_bsp capacity exhausted");
}

/* Wave G5: Verified `VkPolyShell + Bsp3D -> BrepPbtArena` promotion via live x86-64
 * `leanqbe_brep_vkcad3d_promote_poly_to_pbt` (replaces unverified C++ limb/BSP/face packing!).
 * Multi-loop holed faces are first decomposed via verified `earclip_face_2d` into single-loop
 * triangular faces so EVERY polyhedral face satisfies the `first_loop` precondition. */
inline bool promote_shell_to_pbt(const StrictShell &sh, const std::vector<BrepBsp3DNode> &bsp, uint64_t solid_id,
                                 BrepPbtCtx &ctx, std::vector<BrepPbtHomPlane> &planes,
                                 std::vector<BrepPbtBspNode> &pbt_nodes, std::vector<BrepPbtPoly> &pbt_polys) {
    if (!sh.valid() || bsp.empty() || bsp.size() > BREP_VKCAD3D_MAX_POLY || solid_id > 1ULL) return false;
    static_assert(sizeof(BrepVkcad3dPolyVert) == sizeof(VkPolyVert), "PolyVert ABI");
    static_assert(sizeof(BrepVkcad3dPolySurf) == sizeof(VkPolySurf), "PolySurf ABI");
    static_assert(sizeof(BrepVkcad3dPolyFace) == sizeof(VkPolyFace), "PolyFace ABI");
    static_assert(sizeof(BrepVkcad3dPolyLoop) == sizeof(VkPolyLoop), "PolyLoop ABI");
    static_assert(sizeof(BrepVkcad3dPolyHe) == sizeof(VkPolyHe), "PolyHe ABI");
    static_assert(sizeof(BrepVkcad3dBspNode) == sizeof(BrepBsp3DNode), "BspNode ABI");
    static_assert(sizeof(BrepVkcad3dPbtHomPt) == sizeof(BrepPbtHomPt), "PbtHomPt ABI");
    static_assert(sizeof(BrepVkcad3dPbtPlane) == sizeof(BrepPbtHomPlane), "PbtPlane ABI");
    static_assert(sizeof(BrepVkcad3dPbtBspNode) == sizeof(BrepPbtBspNode), "PbtBspNode ABI");
    static_assert(sizeof(BrepVkcad3dPbtPoly) == sizeof(BrepPbtPoly), "PbtPoly ABI");

    std::vector<BrepVkcad3dPolyVert> c_verts((size_t)sh.hdr.n_verts);
    std::vector<BrepVkcad3dPolySurf> c_surfs((size_t)sh.hdr.n_surfs);
    std::vector<BrepVkcad3dBspNode>  c_bsp(bsp.size());
    std::memcpy(c_verts.data(), sh.verts.data(), c_verts.size() * sizeof(BrepVkcad3dPolyVert));
    std::memcpy(c_surfs.data(), sh.surfs.data(), c_surfs.size() * sizeof(BrepVkcad3dPolySurf));
    std::memcpy(c_bsp.data(), bsp.data(), c_bsp.size() * sizeof(BrepVkcad3dBspNode));

    bool all_single_loop = true;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        if (sh.faces[f].n_loops != 1ULL) { all_single_loop = false; break; }
    }

    std::vector<BrepVkcad3dPolyFace> c_faces;
    std::vector<BrepVkcad3dPolyLoop> c_loops;
    std::vector<BrepVkcad3dPolyHe>   c_hes;
    std::vector<uint64_t>            orig_face_ids;
    if (all_single_loop) {
        c_faces.resize((size_t)sh.hdr.n_faces);
        c_loops.resize((size_t)sh.hdr.n_loops);
        c_hes.resize((size_t)sh.hdr.n_hes);
        std::memcpy(c_faces.data(), sh.faces.data(), c_faces.size() * sizeof(BrepVkcad3dPolyFace));
        std::memcpy(c_loops.data(), sh.loops.data(), c_loops.size() * sizeof(BrepVkcad3dPolyLoop));
        std::memcpy(c_hes.data(), sh.hes.data(), c_hes.size() * sizeof(BrepVkcad3dPolyHe));
    } else {
        for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
            const VkPolyFace &fc = sh.faces[f];
            if (fc.n_loops == 1ULL) {
                const VkPolyLoop &lp = sh.loops[fc.first_loop];
                uint64_t nf = c_faces.size(), nl = c_loops.size(), fhe = c_hes.size();
                uint64_t cur = lp.first_he;
                for (uint64_t k = 0; k < lp.n_hes; k++, cur = sh.hes[cur].next) {
                    uint64_t v0 = sh.hes[cur].v0, v1 = sh.hes[cur].v1;
                    uint64_t nxt = fhe + ((k + 1ULL < lp.n_hes) ? (k + 1ULL) : 0ULL);
                    uint64_t prv = fhe + ((k == 0ULL) ? (lp.n_hes - 1ULL) : (k - 1ULL));
                    c_hes.push_back({v0, v1, 0ULL, nxt, prv, nl});
                }
                c_loops.push_back({nf, fhe, lp.n_hes, 0ULL});
                c_faces.push_back({fc.surf_id, nl, 1ULL, fc.topo_tag});
                orig_face_ids.push_back(f);
            } else {
                const VkPolySurf &sf = sh.surfs[fc.surf_id];
                int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2;
                if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
                uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
                std::vector<VkPolyPt2> pts2;
                std::vector<VkPolyLoop2> lps2;
                std::vector<uint64_t> vmap;
                for (uint64_t lk = 0; lk < fc.n_loops; lk++) {
                    const VkPolyLoop &lp = sh.loops[fc.first_loop + lk];
                    lps2.push_back({pts2.size(), lp.n_hes});
                    uint64_t cur = lp.first_he;
                    for (uint64_t k = 0; k < lp.n_hes; k++, cur = sh.hes[cur].next) {
                        int64_t u = 0, vv = 0;
                        proj_uv_i64(sh.verts[sh.hes[cur].v0], proj, u, vv);
                        pts2.push_back({u, vv});
                        vmap.push_back(sh.hes[cur].v0);
                    }
                }
                std::vector<VkPolyTri2> tris;
                int64_t a2 = 0;
                if (!earclip_face_2d(pts2, lps2, tris, a2)) return false;
                for (const auto &t : tris) {
                    uint64_t nf = c_faces.size(), nl = c_loops.size(), fhe = c_hes.size();
                    uint64_t v0 = vmap[(size_t)t.i0], v1 = vmap[(size_t)t.i1], v2 = vmap[(size_t)t.i2];
                    c_hes.push_back({v0, v1, 0ULL, fhe + 1ULL, fhe + 2ULL, nl});
                    c_hes.push_back({v1, v2, 0ULL, fhe + 2ULL, fhe + 0ULL, nl});
                    c_hes.push_back({v2, v0, 0ULL, fhe + 0ULL, fhe + 1ULL, nl});
                    c_loops.push_back({nf, fhe, 3ULL, 0ULL});
                    c_faces.push_back({fc.surf_id, nl, 1ULL, fc.topo_tag});
                    orig_face_ids.push_back(f);
                }
            }
        }
    }
    if (c_faces.empty() || c_faces.size() > BREP_VKCAD3D_MAX_POLY) return false;

    BrepVkcad3dPolyHdr chdr{c_verts.size(), c_surfs.size(), c_faces.size(),
                            c_loops.size(), c_hes.size(), sh.hdr.scale_den, sh.hdr.n_shells, sh.hdr.flags};
    BrepVkcad3dPolyBufs cbufs{c_verts.data(), c_verts.size(), c_surfs.data(), c_surfs.size(),
                              c_faces.data(), c_faces.size(), c_loops.data(), c_loops.size(),
                              c_hes.data(), c_hes.size()};
    BrepVkcad3dPromoteIn inp{&chdr, &cbufs, c_bsp.data(), c_bsp.size(), solid_id, 0ULL};

    const uint64_t init_vlen = ctx.v_len;
    const uint64_t init_plen = planes.size();
    const uint64_t pl_cap = init_plen + c_bsp.size() + c_faces.size() + 16ULL;
    std::vector<BrepVkcad3dPbtHomPt>   c_pverts((size_t)ctx.v_cap);
    if (init_vlen > 0ULL) std::memcpy(c_pverts.data(), ctx.verts, (size_t)init_vlen * sizeof(BrepVkcad3dPbtHomPt));
    std::vector<BrepVkcad3dPbtPlane>   c_planes((size_t)pl_cap);
    if (init_plen > 0ULL) std::memcpy(c_planes.data(), planes.data(), (size_t)init_plen * sizeof(BrepVkcad3dPbtPlane));
    std::vector<BrepVkcad3dPbtBspNode> c_pnodes(c_bsp.size());
    std::vector<BrepVkcad3dPbtPoly>    c_ppolys(c_faces.size());

    BrepVkcad3dPbtNum ar_tmp{}, eval_dummy{};
    BrepVkcad3dPbtPoly poly_dummy{};
    BrepVkcad3dPbtArena car{ctx.arena->limbs, ctx.arena->len, ctx.arena->cap, &ar_tmp};
    BrepVkcad3dPbtCtx cpctx{&car, c_pverts.data(), init_vlen, ctx.v_cap, &eval_dummy, 1ULL, &poly_dummy, 0ULL};
    BrepVkcad3dPromoteOut out{&cpctx, c_planes.data(), pl_cap, init_plen,
                              c_pnodes.data(), c_pnodes.size(), c_ppolys.data(), c_ppolys.size(), 0ULL, 0ULL};

    count_x64();
    if (leanqbe_brep_vkcad3d_promote_poly_to_pbt(&inp, &out) != BREP_VKCAD3D_OK) return false;

    ctx.arena->len = car.len;
    if (cpctx.v_len > init_vlen) {
        std::memcpy(ctx.verts + init_vlen, c_pverts.data() + init_vlen,
                    (size_t)(cpctx.v_len - init_vlen) * sizeof(BrepPbtHomPt));
    }
    ctx.v_len = cpctx.v_len;
    planes.resize((size_t)out.n_planes);
    if (out.n_planes > 0ULL) std::memcpy(planes.data(), c_planes.data(), (size_t)out.n_planes * sizeof(BrepPbtHomPlane));
    pbt_nodes.resize(c_pnodes.size());
    std::memcpy(pbt_nodes.data(), c_pnodes.data(), c_pnodes.size() * sizeof(BrepPbtBspNode));
    pbt_polys.resize((size_t)out.n_polys);
    if (out.n_polys > 0ULL) std::memcpy(pbt_polys.data(), c_ppolys.data(), (size_t)out.n_polys * sizeof(BrepPbtPoly));
    if (!all_single_loop) {
        for (size_t i = 0; i < pbt_polys.size() && i < orig_face_ids.size(); i++)
            pbt_polys[i].face_id = orig_face_ids[i];
    }
    return true;
}

inline bool extract_shell_component(const StrictShell &src, uint64_t comp_id, StrictShell &out, std::string &err) {
    if (src.hdr.n_shells <= 1ULL) { out = src; return true; }
    std::vector<uint64_t> vm(src.hdr.n_verts, UINT64_MAX), hm(src.hdr.n_hes, UINT64_MAX);
    out = {};
    for (uint64_t f = 0; f < src.hdr.n_faces; f++) {
        if (src.surfs[src.faces[f].surf_id].tag0 != comp_id) continue;
        uint64_t nf = out.faces.size(), flp = out.loops.size();
        VkPolySurf sf = src.surfs[src.faces[f].surf_id]; sf.tag0 = 0ULL; out.surfs.push_back(sf);
        for (uint64_t lk = 0; lk < src.faces[f].n_loops; lk++) {
            const VkPolyLoop &slp = src.loops[src.faces[f].first_loop + lk];
            uint64_t lid = out.loops.size(), fhe = out.hes.size(), cur = slp.first_he;
            for (uint64_t hk = 0; hk < slp.n_hes; hk++, cur = src.hes[cur].next) {
                hm[cur] = out.hes.size();
                uint64_t v0 = src.hes[cur].v0, v1 = src.hes[cur].v1;
                if (vm[v0] == UINT64_MAX) { vm[v0] = out.verts.size(); out.verts.push_back(src.verts[v0]); }
                if (vm[v1] == UINT64_MAX) { vm[v1] = out.verts.size(); out.verts.push_back(src.verts[v1]); }
                out.hes.push_back({vm[v0], vm[v1], src.hes[cur].twin, src.hes[cur].next, src.hes[cur].prev, lid});
            }
            out.loops.push_back({nf, fhe, slp.n_hes, slp.is_hole});
        }
        out.faces.push_back({nf, flp, src.faces[f].n_loops, src.faces[f].topo_tag});
    }
    for (auto &he : out.hes) {
        if (hm[he.twin] == UINT64_MAX || hm[he.next] == UINT64_MAX || hm[he.prev] == UINT64_MAX) return fail(err, "broken component HE");
        he.twin = hm[he.twin]; he.next = hm[he.next]; he.prev = hm[he.prev];
    }
    out.hdr = {out.verts.size(), out.surfs.size(), out.faces.size(), out.loops.size(), out.hes.size(), src.hdr.scale_den, 1ULL, 0ULL};
    return check_shell_wf(out) ? true : fail(err, "component failed check_shell_wf");
}

inline bool split_shell_components(const StrictShell &sh, std::vector<StrictShell> &out, std::string &err) {
    if (sh.hdr.n_shells <= 1ULL) { out.push_back(sh); return true; }
    for (uint64_t c = 0; c < sh.hdr.n_shells; c++) {
        StrictShell comp;
        if (!extract_shell_component(sh, c, comp, err)) return false;
        out.push_back(std::move(comp));
    }
    return true;
}

/* Exact rational __int128 AABB disjointness test (valid across arbitrary w >= 1 & differing scale_den!). */
inline bool shells_aabb_disjoint(const StrictShell &a, const StrictShell &b) {
    struct Rat { int64_t num; int64_t den; };
    auto r_lt = [](Rat x, Rat y) { return (__int128)x.num * y.den < (__int128)y.num * x.den; };
    auto get_box = [&](const StrictShell &sh, Rat lo[3], Rat hi[3]) {
        for (int k = 0; k < 3; k++) {
            const int64_t v0[3] = {sh.verts[0].x, sh.verts[0].y, sh.verts[0].z};
            int64_t d0 = sh.verts[0].w * sh.hdr.scale_den;
            lo[k] = hi[k] = {v0[k], d0};
        }
        for (size_t i = 1; i < sh.verts.size(); i++) {
            const int64_t vc[3] = {sh.verts[i].x, sh.verts[i].y, sh.verts[i].z};
            int64_t di = sh.verts[i].w * sh.hdr.scale_den;
            for (int k = 0; k < 3; k++) {
                Rat r{vc[k], di};
                if (r_lt(r, lo[k])) lo[k] = r;
                if (r_lt(hi[k], r)) hi[k] = r;
            }
        }
    };
    Rat alo[3], ahi[3], blo[3], bhi[3];
    get_box(a, alo, ahi); get_box(b, blo, bhi);
    for (int k = 0; k < 3; k++) if (r_lt(ahi[k], blo[k]) || r_lt(bhi[k], alo[k])) return true;
    return false;
}

inline bool merge_disjoint_shells(const StrictShell &a_in, const StrictShell &b_in, StrictShell &out, std::string &err) {
    uint64_t tsd = lcm_u64_capped((uint64_t)a_in.hdr.scale_den, (uint64_t)b_in.hdr.scale_den, VKPOLY_COORD_BOUND);
    if (!tsd) return fail(err, "disjoint merge scale_den LCM exceeds 2^18");
    StrictShell a, b;
    if (!rescale_shell_sd_hom(a_in, (int64_t)tsd, a, err) || !rescale_shell_sd_hom(b_in, (int64_t)tsd, b, err)) return false;
    out = a;
    if (out.hdr.n_shells == 1ULL) for (auto &s : out.surfs) s.tag0 = 0ULL;
    const uint64_t vo = a.hdr.n_verts, so = a.hdr.n_surfs, fo = a.hdr.n_faces, lo = a.hdr.n_loops, ho = a.hdr.n_hes, sho = a.hdr.n_shells;
    out.verts.insert(out.verts.end(), b.verts.begin(), b.verts.end());
    for (auto s : b.surfs) { s.tag0 = (b.hdr.n_shells == 1ULL ? 0ULL : s.tag0) + sho; out.surfs.push_back(s); }
    for (auto f : b.faces) { f.surf_id += so; f.first_loop += lo; out.faces.push_back(f); }
    for (auto l : b.loops) { l.face_id += fo; l.first_he += ho; out.loops.push_back(l); }
    for (auto h : b.hes) { h.v0 += vo; h.v1 += vo; h.twin += ho; h.next += ho; h.prev += ho; h.loop_id += lo; out.hes.push_back(h); }
    out.hdr = {out.verts.size(), out.surfs.size(), out.faces.size(), out.loops.size(), out.hes.size(), (int64_t)tsd, sho + b.hdr.n_shells, 1ULL};
    return check_shell_wf(out) ? true : fail(err, "merged disjoint shell failed check_shell_wf");
}

enum class BoolStatus { Ok, Empty, Error };

/* Exact algebraic GCD reduction of a shell's grid denominator `scale_den` when all vertex
 * numerators `(x, y, z)` share a common factor `g | scale_den` (exact identity: `(g*x)/(w*(g*sd)) = x/(w*sd)`). */
inline void reduce_shell_scale_den(StrictShell &sh) {
    if (!sh.valid() || sh.hdr.scale_den <= 1LL) return;
    uint64_t gv = (uint64_t)sh.hdr.scale_den;
    for (uint64_t i = 0; i < sh.hdr.n_verts && gv > 1ULL; i++) {
        gv = gcd_u64(gv, uabs_i64(sh.verts[i].x));
        gv = gcd_u64(gv, uabs_i64(sh.verts[i].y));
        gv = gcd_u64(gv, uabs_i64(sh.verts[i].z));
    }
    if (gv <= 1ULL) return;
    /* Check if dividing every planar `p3` by `gv` (scaling `(p0,p1,p2)` by `m = gv / gcd(gv, |p3|)` if needed)
     * stays strictly within `VKPOLY_COORD_BOUND` and preserves `check_shell_wf`. */
    uint64_t g_all = gv;
    for (uint64_t s = 0; s < sh.hdr.n_surfs && g_all > 1ULL; s++) {
        if (sh.surfs[s].kind == VKPOLY_SURF_PLANE) g_all = gcd_u64(g_all, uabs_i64(sh.surfs[s].p3));
    }
    uint64_t g_use = g_all;
    if (gv > g_all) {
        bool ok_gv = true;
        for (uint64_t s = 0; s < sh.hdr.n_surfs && ok_gv; s++) {
            if (sh.surfs[s].kind != VKPOLY_SURF_PLANE) continue;
            uint64_t gd = gcd_u64(gv, uabs_i64(sh.surfs[s].p3));
            uint64_t m = gv / gd;
            if (uabs_i64(sh.surfs[s].p0) > VKPOLY_COORD_BOUND / m
                || uabs_i64(sh.surfs[s].p1) > VKPOLY_COORD_BOUND / m
                || uabs_i64(sh.surfs[s].p2) > VKPOLY_COORD_BOUND / m)
                ok_gv = false;
        }
        if (ok_gv) g_use = gv;
    }
    if (g_use <= 1ULL) return;
    StrictShell cand = sh;
    for (uint64_t i = 0; i < cand.hdr.n_verts; i++) {
        cand.verts[i].x /= (int64_t)g_use;
        cand.verts[i].y /= (int64_t)g_use;
        cand.verts[i].z /= (int64_t)g_use;
    }
    for (uint64_t s = 0; s < cand.hdr.n_surfs; s++) {
        if (cand.surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        uint64_t gd = gcd_u64(g_use, uabs_i64(cand.surfs[s].p3));
        int64_t m = (int64_t)(g_use / gd);
        int64_t a = cand.surfs[s].p0 * m, b = cand.surfs[s].p1 * m, c = cand.surfs[s].p2 * m;
        int64_t d = cand.surfs[s].p3 / (int64_t)gd;
        gcd_reduce4(a, b, c, d);
        cand.surfs[s].p0 = a; cand.surfs[s].p1 = b; cand.surfs[s].p2 = c; cand.surfs[s].p3 = d;
    }
    cand.hdr.scale_den /= (int64_t)g_use;
    if (check_shell_wf(cand)) sh = std::move(cand);
}

/* Reverse orientation of a single closed shell (converts an inward cavity shell to a positive-volume solid). */
inline bool flip_shell_orientation(const StrictShell &in, StrictShell &out, std::string &err) {
    if (!in.valid()) return fail(err, "cannot flip invalid shell");
    out = in;
    for (auto &he : out.hes) {
        std::swap(he.v0, he.v1);
        std::swap(he.next, he.prev);
    }
    for (auto &sf : out.surfs) {
        if (sf.kind == VKPOLY_SURF_PLANE) {
            sf.p0 = -sf.p0; sf.p1 = -sf.p1; sf.p2 = -sf.p2; sf.p3 = -sf.p3;
        }
    }
    return check_shell_wf(out) ? true : fail(err, "flipped shell failed check_shell_wf");
}

inline bool harmonize_pair_w1(const StrictShell &a_in, const StrictShell &b_in, StrictShell &shA, StrictShell &shB, std::string &err) {
    StrictShell ar = a_in, br = b_in;
    reduce_shell_scale_den(ar);
    reduce_shell_scale_den(br);
    auto try_pair = [&](const StrictShell &sa, const StrictShell &sb, std::string &perr) -> bool {
        int64_t sdA = compute_w1_scale_den(sa), sdB = compute_w1_scale_den(sb);
        uint64_t csd = (sdA && sdB) ? lcm_u64_capped((uint64_t)sdA, (uint64_t)sdB, VKPOLY_COORD_BOUND) : 0ULL;
        if (!csd) return fail(perr, "Boolean operand grid LCM exceeds 2^18");
        return rescale_shell_to_w1(sa, (int64_t)csd, shA, perr) && rescale_shell_to_w1(sb, (int64_t)csd, shB, perr);
    };
    std::string perr;
    if (try_pair(ar, br, perr)) return true;
    /* Fallback for high-denominator rotated convex half-space shells (e.g. w=5465 at sd=4000):
     * downscale the convex shell's grid denominator by exact divisors of its `scale_den` while
     * preserving exact plane normals AND strictly enforcing physical plane shift <= 1e-3 mm! */
    auto try_coarsen_convex = [&](const StrictShell &src, const StrictShell &other, bool src_is_a) -> bool {
        if (src.hdr.n_shells != 1ULL || src.hdr.scale_den <= 1LL) return false;
        std::vector<BrepMinkPlane> hsp;
        std::string ign;
        if (!shell_extract_convex_hspaces(src, hsp, ign)) return false;
        static constexpr int64_t kCands[] = {200, 100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1};
        for (int64_t nsd : kCands) {
            if (nsd >= src.hdr.scale_den || (src.hdr.scale_den % nsd) != 0) continue;
            int64_t div = src.hdr.scale_den / nsd;
            std::vector<BrepMinkPlane> sc = hsp;
            double max_shift = 0.0;
            for (size_t pi = 0; pi < hsp.size(); pi++) {
                const auto &orig = hsp[pi];
                double nlen = std::sqrt((double)orig.a*orig.a + (double)orig.b*orig.b + (double)orig.c*orig.c);
                int64_t nd = (int64_t)std::llround((double)orig.d / (double)div);
                if (nlen > 1e-12) {
                    double shift = std::abs((double)orig.d / (double)src.hdr.scale_den - (double)nd / (double)nsd) / nlen;
                    if (shift > max_shift) max_shift = shift;
                }
                sc[pi].d = nd;
                gcd_reduce4(sc[pi].a, sc[pi].b, sc[pi].c, sc[pi].d);
            }
            if (max_shift > 1e-3) continue;
            StrictShell remat;
            std::string ign2;
            if (!materialize_hspaces(sc, nsd, remat, ign2)) continue;
            reduce_shell_scale_den(remat);
            std::string ign3;
            if (src_is_a ? try_pair(remat, other, ign3) : try_pair(other, remat, ign3)) return true;
        }
        return false;
    };
    if (try_coarsen_convex(br, ar, false) || try_coarsen_convex(ar, br, true)) return true;
    return fail(err, perr);
}

inline BoolStatus boolean_op_single_grid(const StrictShell &shA, const StrictShell &shB, uint64_t op, StrictShell &out, std::string &err) {
    if (shells_aabb_disjoint(shA, shB)) {
        if (op == BREP_BSP3D_OP_UNION) return merge_disjoint_shells(shA, shB, out, err) ? BoolStatus::Ok : BoolStatus::Error;
        if (op == BREP_BSP3D_OP_DIFF)  { out = shA; return BoolStatus::Ok; }
        err = "Boolean intersection is empty"; return BoolStatus::Empty;
    }
    const uint64_t csd = (uint64_t)shA.hdr.scale_den;
    std::vector<BrepBsp3DNode> bspA, bspB;
    if (!shell_to_bsp(shA, bspA, err) || !shell_to_bsp(shB, bspB, err)) return BoolStatus::Error;

    size_t lcap = 262144, vcap = 4096, ecap = 512, wcap = 1024, ocap = 1024;
    for (int att = 0; att < 6; att++, lcap *= 2, vcap *= 2, ecap *= 2, wcap *= 2, ocap *= 2) {
        std::vector<uint64_t> limbs(lcap); std::vector<BrepPbtHomPt> verts(vcap);
        std::vector<BrepPbtNum> ebuf(ecap); std::vector<BrepPbtWorkItem> work(wcap);
        std::vector<BrepPbtPoly> opolys(ocap), facesA, facesB;
        std::vector<BrepPbtHomPlane> all_pl; std::vector<BrepPbtBspNode> pbtA, pbtB;
        BrepPbtPoly ptmp[3]{}; BrepPbtNum ntmp[8]{};
        BrepPbtArena arena{limbs.data(), 0ULL, lcap, ntmp};
        BrepPbtCtx ctx{&arena, verts.data(), 0ULL, vcap, ebuf.data(), ecap, ptmp, 0ULL};
        if (!promote_shell_to_pbt(shA, bspA, 0ULL, ctx, all_pl, pbtA, facesA)
            || !promote_shell_to_pbt(shB, bspB, 1ULL, ctx, all_pl, pbtB, facesB)) continue;
        count_x64(2ULL);
        if (leanqbe_brep_pbt_check_bsp_wf(pbtA.data(), pbtA.size(), all_pl.data(), all_pl.size()) != BREP_OK
            || leanqbe_brep_pbt_check_bsp_wf(pbtB.data(), pbtB.size(), all_pl.data(), all_pl.size()) != BREP_OK)
            { err = "PolyBoolTotal check_bsp_wf failed"; return BoolStatus::Error; }
        BrepPbtBspView viewA{pbtA.data(), pbtA.size(), all_pl.data(), all_pl.size(), work.data(), wcap};
        BrepPbtBspView viewB{pbtB.data(), pbtB.size(), all_pl.data(), all_pl.size(), work.data(), wcap};
        BrepPbtPolyBuf obuf{opolys.data(), ocap, 0ULL, 0ULL};
        uint64_t frc = BREP_OK;
        for (const auto &fa : facesA) { count_x64(); frc = leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewB, &fa, op, &obuf); if (frc != BREP_OK) break; }
        if (frc == BREP_OK) for (const auto &fb : facesB) { count_x64(); frc = leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewA, &fb, op, &obuf); if (frc != BREP_OK) break; }
        if (frc == BREP_ERR_CAPACITY) continue;
        if (frc != BREP_OK) { err = "PolyBoolTotal filter failed (rc=" + std::to_string(frc) + ")"; return BoolStatus::Error; }
        if (!obuf.count) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }

        VkPolyPbtIn pin{arena.limbs, arena.len, ctx.verts, ctx.v_len, all_pl.data(), all_pl.size(), obuf.polys, obuf.count};
        size_t sv = std::max<size_t>((size_t)ctx.v_len + 64, 512), sf = std::max<size_t>((size_t)obuf.count + 32, 256);
        size_t shc = std::max<size_t>((size_t)obuf.count * 8 + 128, 2048), fvc = 512;
        uint64_t prc = BREP_ERR_CAPACITY;
        for (int pa = 0; pa < 6; pa++, sv *= 2, sf *= 2, shc *= 2, fvc *= 2) {
            out.reserve_caps(sv, sf, sf, sf, shc);
            std::vector<uint64_t> fv(fvc), aux(fvc);
            VkPolyMatWork mw{fv.data(), fvc, aux.data(), fvc, {}, {}}; VkPolyShellBufs sb = out.bufs();
            count_x64(); prc = leanqbe_brep_vk_pbt_polys_to_shell(&pin, &mw, &sb, &out.hdr);
            if (prc == BREP_OK) break;
            if (prc != BREP_ERR_CAPACITY) { err = "pbt_polys_to_shell failed (rc=" + std::to_string(prc) + ")"; return BoolStatus::Error; }
        }
        if (prc != BREP_OK) { err = "pbt_polys_to_shell capacity exhausted"; return BoolStatus::Error; }
        out.hdr.scale_den = (int64_t)csd; out.shrink_to_hdr();
        std::vector<BrepPbtCellHe> ches(out.hdr.n_hes);
        for (uint64_t h = 0; h < out.hdr.n_hes; h++)
            ches[h] = {out.loops[out.hes[h].loop_id].face_id, out.hes[h].v0, out.hes[h].v1, out.hes[h].twin, out.hes[h].next, out.hes[h].prev, 0ULL, 0ULL};
        std::vector<uint64_t> fsh(out.hdr.n_faces, 0ULL), q(out.hdr.n_faces + 8, 0ULL); uint64_t nsh = 0ULL;
        count_x64();
        if (leanqbe_brep_pbt_extract_cellular_shells(ches.data(), ches.size(), out.hdr.n_faces, fsh.data(), q.data(), &nsh) != BREP_OK || nsh == 0ULL)
            { err = "PolyBoolTotal extract_cellular_shells failed"; return BoolStatus::Error; }
        out.hdr.n_shells = nsh; out.hdr.flags = (nsh > 1ULL) ? 1ULL : 0ULL;
        if (nsh > 1ULL) for (uint64_t f = 0; f < out.hdr.n_faces; f++) out.surfs[out.faces[f].surf_id].tag0 = fsh[f];
        if (!check_shell_wf(out)) { err = "Boolean output failed check_shell_wf"; return BoolStatus::Error; }
        return BoolStatus::Ok;
    }
    err = "PolyBoolTotal arena exhausted"; return BoolStatus::Error;
}

/* Exact rational __int128 strict AABB containment test (`inner` AABB strictly inside `outer` AABB). */
inline bool shell_aabb_contains_strict(const StrictShell &outer, const StrictShell &inner) {
    if (!outer.valid() || !inner.valid()) return false;
    struct Rat { int64_t num; int64_t den; };
    auto r_lt = [](Rat x, Rat y) { return (__int128)x.num * y.den < (__int128)y.num * x.den; };
    auto get_box = [&](const StrictShell &sh, Rat lo[3], Rat hi[3]) {
        for (int k = 0; k < 3; k++) {
            const int64_t v0[3] = {sh.verts[0].x, sh.verts[0].y, sh.verts[0].z};
            int64_t d0 = sh.verts[0].w * sh.hdr.scale_den;
            lo[k] = hi[k] = {v0[k], d0};
        }
        for (size_t i = 1; i < sh.verts.size(); i++) {
            const int64_t vc[3] = {sh.verts[i].x, sh.verts[i].y, sh.verts[i].z};
            int64_t di = sh.verts[i].w * sh.hdr.scale_den;
            for (int k = 0; k < 3; k++) {
                Rat r{vc[k], di};
                if (r_lt(r, lo[k])) lo[k] = r;
                if (r_lt(hi[k], r)) hi[k] = r;
            }
        }
    };
    Rat olo[3], ohi[3], ilo[3], ihi[3];
    get_box(outer, olo, ohi); get_box(inner, ilo, ihi);
    for (int k = 0; k < 3; k++) if (!r_lt(olo[k], ilo[k]) || !r_lt(ihi[k], ohi[k])) return false;
    return true;
}

inline BoolStatus boolean_op_status(const StrictShell &a_in, const StrictShell &b_in, uint64_t op, StrictShell &out, std::string &err) {
    if (!a_in.valid() || !b_in.valid()) { err = "invalid Boolean operand"; return BoolStatus::Error; }
    if (op == BREP_BSP3D_OP_UNION && shells_aabb_disjoint(a_in, b_in))
        return merge_disjoint_shells(a_in, b_in, out, err) ? BoolStatus::Ok : BoolStatus::Error;
    if (a_in.hdr.n_shells == 1ULL && b_in.hdr.n_shells == 1ULL) {
        StrictShell shA, shB;
        if (!harmonize_pair_w1(a_in, b_in, shA, shB, err)) return BoolStatus::Error;
        return boolean_op_single_grid(shA, shB, op, out, err);
    }
    std::vector<StrictShell> compsA, compsB;
    if (!split_shell_components(a_in, compsA, err) || !split_shell_components(b_in, compsB, err))
        return BoolStatus::Error;

    /* Classify positive outer shells vs negative interior cavity shells (`shell_signed_volume < 0`).
     * [P1-4a] A valid interior cavity shell MUST be strictly contained (`v subset int(p)` via exact
     * AABB containment AND verified empty `v \ p`!) inside a positive outer shell of the same solid;
     * any unenclosed or protruding negative-volume shell is corrupted/inverted and fails closed! */
    std::vector<StrictShell> posA, negA, posB, negB;
    auto check_strict_inside = [&](const StrictShell &outer, const StrictShell &inner, bool &out_in) -> bool {
        out_in = false;
        if (!shell_aabb_contains_strict(outer, inner)) return true;
        if (shell_signed_volume(outer) <= shell_signed_volume(inner) + 1e-9) return true;
        StrictShell hI, hO, diff_io; std::string derr;
        if (!harmonize_pair_w1(inner, outer, hI, hO, derr)) { err = derr; return false; }
        BoolStatus st = boolean_op_single_grid(hI, hO, BREP_BSP3D_OP_DIFF, diff_io, derr);
        if (st == BoolStatus::Error) { err = derr; return false; }
        if (st == BoolStatus::Empty) out_in = true;
        return true;
    };
    auto split_pos_neg = [&](std::vector<StrictShell> &comps, std::vector<StrictShell> &pos,
                             std::vector<StrictShell> &neg) -> bool {
        for (auto &c : comps) {
            if (shell_signed_volume(c) < 0.0) {
                StrictShell fl;
                if (!flip_shell_orientation(c, fl, err)) return false;
                neg.push_back(std::move(fl));
            } else pos.push_back(std::move(c));
        }
        for (const auto &v : neg) {
            bool enclosed = false;
            for (const auto &p : pos) {
                bool is_in = false;
                if (!check_strict_inside(p, v, is_in)) return false;
                if (is_in) { enclosed = true; break; }
            }
            if (!enclosed) return fail(err, "unenclosed or protruding negative-volume shell rejected fail-closed");
        }
        return true;
    };
    if (!split_pos_neg(compsA, posA, negA) || !split_pos_neg(compsB, posB, negB)) return BoolStatus::Error;

    auto merge_list = [&](const std::vector<StrictShell> &lst, StrictShell &dst) -> bool {
        if (lst.empty()) return false;
        dst = lst[0];
        for (size_t i = 1; i < lst.size(); i++) {
            StrictShell nxt;
            if (!merge_disjoint_shells(dst, lst[i], nxt, err)) return false;
            dst = std::move(nxt);
        }
        return true;
    };

    if (!negA.empty() || !negB.empty()) {
        /* [P1-4b / P1-5] Exact hierarchical cavity + island set-algebraic decomposition with
         * strict BoolStatus error propagation (ZERO silent swallowing of non-empty errors!). */
        if (posA.empty() || posB.empty()) { err = "Boolean operand has no positive outer shell"; return BoolStatus::Error; }
        if (!negA.empty() && negB.empty()) {
            /* Partition posA into top-level outer shells and nested island shells inside negA! */
            std::vector<StrictShell> topA, islA;
            for (auto &p : posA) {
                bool in_void = false;
                for (const auto &v : negA) {
                    bool is_in = false;
                    if (!check_strict_inside(v, p, is_in)) return BoolStatus::Error;
                    if (is_in) { in_void = true; break; }
                }
                if (in_void) islA.push_back(std::move(p));
                else         topA.push_back(std::move(p));
            }
            if (topA.empty()) { err = "cavity solid has no top-level outer shell"; return BoolStatus::Error; }
            /* [P2-1] Fail closed on depth >= 3 nested cavity-in-island (v subset int(isl)). */
            for (const auto &v : negA) {
                for (const auto &isl : islA) {
                    bool v_in_isl = false;
                    if (!check_strict_inside(isl, v, v_in_isl)) return BoolStatus::Error;
                    if (v_in_isl) {
                        err = "depth >= 3 nested cavity-in-island unsupported";
                        return BoolStatus::Error;
                    }
                }
            }
            StrictShell pA, pB;
            if (!merge_list(topA, pA) || !merge_list(posB, pB)) { err = "failed merging positive shells"; return BoolStatus::Error; }

            /* Positive-only union of single-shell solids into mutually disjoint positive components. */
            auto union_positive_shells = [&](const std::vector<StrictShell> &in_s,
                                             std::vector<StrictShell> &out_s) -> bool {
                out_s.clear();
                for (const auto &sc : in_s) {
                    StrictShell cur = sc;
                    std::vector<StrictShell> next_o;
                    for (auto &ex : out_s) {
                        if (shells_aabb_disjoint(ex, cur)) { next_o.push_back(std::move(ex)); continue; }
                        StrictShell hA, hB, mg; std::string uerr;
                        if (!harmonize_pair_w1(ex, cur, hA, hB, uerr)) { err = uerr; return false; }
                        BoolStatus ust = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_UNION, mg, uerr);
                        if (ust != BoolStatus::Ok) { err = uerr; return false; }
                        if (mg.hdr.n_shells == 1ULL) cur = std::move(mg);
                        else {
                            std::vector<StrictShell> ps;
                            if (!split_shell_components(mg, ps, err)) return false;
                            for (const auto &pc : ps)
                                if (shell_signed_volume(pc) < 0.0)
                                    return fail(err, "void union produced nested cavity (unsupported)");
                            next_o.push_back(std::move(ex));
                        }
                    }
                    next_o.push_back(std::move(cur));
                    out_s = std::move(next_o);
                }
                return true;
            };

            /* [R3 P0-1] Non-recursive evaluator for (topA \ negA) op pB: NEVER calls boolean_op_status
             * on a cavity-bearing shell (all subtractions run via single-grid positive-only DIFF!). */
            auto eval_shell_minus_voids = [&](StrictShell &res_main, bool &has_main) -> BoolStatus {
                has_main = false;
                if (op == BREP_BSP3D_OP_UNION && islA.empty() && posB.size() == 1ULL) {
                    for (const auto &v : negA) {
                        bool b_in_v = false;
                        if (!check_strict_inside(v, pB, b_in_v)) return BoolStatus::Error;
                        if (b_in_v) {
                            if (!merge_disjoint_shells(a_in, b_in, res_main, err)) return BoolStatus::Error;
                            has_main = true;
                            return BoolStatus::Ok;
                        }
                    }
                }
                std::vector<StrictShell> P_list, V_raw, V_list;
                if (op == BREP_BSP3D_OP_DIFF) {
                    P_list = topA;
                    V_raw = negA;
                    for (const auto &bp : posB) V_raw.push_back(bp);
                } else if (op == BREP_BSP3D_OP_INTER) {
                    StrictShell ip;
                    BoolStatus st = boolean_op_status(pA, pB, BREP_BSP3D_OP_INTER, ip, err);
                    if (st != BoolStatus::Ok) return st;
                    std::vector<StrictShell> comps;
                    if (!split_shell_components(ip, comps, err)) return BoolStatus::Error;
                    for (auto &pc : comps) {
                        if (shell_signed_volume(pc) < 0.0) { err = "unexpected cavity in positive INTER"; return BoolStatus::Error; }
                        P_list.push_back(std::move(pc));
                    }
                    V_raw = negA;
                } else {
                    StrictShell up;
                    BoolStatus st = boolean_op_status(pA, pB, BREP_BSP3D_OP_UNION, up, err);
                    if (st != BoolStatus::Ok) return st;
                    std::vector<StrictShell> comps;
                    if (!split_shell_components(up, comps, err)) return BoolStatus::Error;
                    for (auto &pc : comps) {
                        if (shell_signed_volume(pc) < 0.0) {
                            StrictShell fl;
                            if (!flip_shell_orientation(pc, fl, err)) return BoolStatus::Error;
                            V_raw.push_back(std::move(fl));
                        } else P_list.push_back(std::move(pc));
                    }
                    for (const auto &v : negA) {
                        StrictShell v_rem; std::string verr;
                        BoolStatus vst = boolean_op_status(v, pB, BREP_BSP3D_OP_DIFF, v_rem, verr);
                        if (vst == BoolStatus::Error) { err = verr; return BoolStatus::Error; }
                        if (vst == BoolStatus::Ok) {
                            std::vector<StrictShell> vcs;
                            if (!split_shell_components(v_rem, vcs, err)) return BoolStatus::Error;
                            for (auto &vc : vcs) {
                                if (shell_signed_volume(vc) < 0.0) {
                                    err = "UNION placed new island inside multi-island cavity (unsupported)";
                                    return BoolStatus::Error;
                                }
                                V_raw.push_back(std::move(vc));
                            }
                        }
                    }
                }
                if (!union_positive_shells(V_raw, V_list)) return BoolStatus::Error;

                std::vector<StrictShell> final_shells;
                for (const auto &P_init : P_list) {
                    std::vector<StrictShell> cur_pos = {P_init};
                    std::vector<StrictShell> interior_voids, boundary_cuts;
                    for (const auto &v : V_list) {
                        if (shells_aabb_disjoint(P_init, v)) continue;
                        bool v_in_p = false;
                        if (!check_strict_inside(P_init, v, v_in_p)) return BoolStatus::Error;
                        if (v_in_p) interior_voids.push_back(v);
                        else        boundary_cuts.push_back(v);
                    }
                    for (const auto &bc : boundary_cuts) {
                        std::vector<StrictShell> next_pos;
                        for (const auto &cp : cur_pos) {
                            if (shells_aabb_disjoint(cp, bc)) { next_pos.push_back(cp); continue; }
                            StrictShell hA, hB, diff_res; std::string derr;
                            if (!harmonize_pair_w1(cp, bc, hA, hB, derr)) { err = derr; return BoolStatus::Error; }
                            BoolStatus dst = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, diff_res, derr);
                            if (dst == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                            if (dst == BoolStatus::Ok) {
                                std::vector<StrictShell> pieces;
                                if (!split_shell_components(diff_res, pieces, err)) return BoolStatus::Error;
                                for (auto &pc : pieces) {
                                    if (shell_signed_volume(pc) < 0.0) {
                                        StrictShell fl;
                                        if (!flip_shell_orientation(pc, fl, err)) return BoolStatus::Error;
                                        interior_voids.push_back(std::move(fl));
                                    } else next_pos.push_back(std::move(pc));
                                }
                            }
                        }
                        cur_pos = std::move(next_pos);
                        if (cur_pos.empty()) break;
                    }
                    std::vector<StrictShell> final_voids;
                    for (const auto &iv : interior_voids) {
                        std::vector<StrictShell> next_pos;
                        for (const auto &cp : cur_pos) {
                            if (shells_aabb_disjoint(cp, iv)) { next_pos.push_back(cp); continue; }
                            bool iv_in_cp = false;
                            if (!check_strict_inside(cp, iv, iv_in_cp)) return BoolStatus::Error;
                            if (iv_in_cp) {
                                StrictShell fl;
                                if (!flip_shell_orientation(iv, fl, err)) return BoolStatus::Error;
                                final_voids.push_back(std::move(fl));
                                next_pos.push_back(cp);
                            } else {
                                StrictShell hA, hB, diff_res; std::string derr;
                                if (!harmonize_pair_w1(cp, iv, hA, hB, derr)) { err = derr; return BoolStatus::Error; }
                                BoolStatus dst = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, diff_res, derr);
                                if (dst == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                                if (dst == BoolStatus::Ok) {
                                    std::vector<StrictShell> pieces;
                                    if (!split_shell_components(diff_res, pieces, err)) return BoolStatus::Error;
                                    for (auto &pc : pieces) {
                                        if (shell_signed_volume(pc) < 0.0) final_voids.push_back(std::move(pc));
                                        else next_pos.push_back(std::move(pc));
                                    }
                                }
                            }
                        }
                        cur_pos = std::move(next_pos);
                        if (cur_pos.empty()) break;
                    }
                    for (auto &cp : cur_pos) final_shells.push_back(std::move(cp));
                    for (auto &fv : final_voids) final_shells.push_back(std::move(fv));
                }
                if (final_shells.empty()) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
                if (!merge_list(final_shells, res_main)) return BoolStatus::Error;
                has_main = true;
                return BoolStatus::Ok;
            };

            StrictShell main_res; bool has_main = false;
            BoolStatus mst = eval_shell_minus_voids(main_res, has_main);
            if (mst == BoolStatus::Error) return BoolStatus::Error;

            if (islA.empty()) {
                if (!has_main) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
                out = std::move(main_res);
                return BoolStatus::Ok;
            }
            /* Preserve islands inside cavities cleanly: A = (topA \ negA) ⊔ islA! */
            if (op == BREP_BSP3D_OP_UNION) {
                /* Fail closed if pB overlaps an existing cavity island (complex nested merge). */
                for (const auto &isl : islA) {
                    if (!shells_aabb_disjoint(isl, pB)) {
                        err = "UNION overlapping an interior cavity island unsupported";
                        return BoolStatus::Error;
                    }
                }
                StrictShell acc = std::move(main_res);
                for (const auto &isl : islA) {
                    StrictShell nxt;
                    if (!merge_disjoint_shells(acc, isl, nxt, err)) return BoolStatus::Error;
                    acc = std::move(nxt);
                }
                out = std::move(acc);
                return BoolStatus::Ok;
            }
            /* DIFF / INTER: evaluate each island independently and merge disjoint results! */
            std::vector<StrictShell> parts;
            if (has_main) parts.push_back(std::move(main_res));
            for (const auto &isl : islA) {
                StrictShell ires; std::string ierr;
                BoolStatus ist = boolean_op_status(isl, pB, op, ires, ierr);
                if (ist == BoolStatus::Error) { err = ierr; return BoolStatus::Error; }
                if (ist == BoolStatus::Ok) parts.push_back(std::move(ires));
            }
            if (parts.empty()) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
            StrictShell acc = std::move(parts[0]);
            for (size_t i = 1; i < parts.size(); i++) {
                StrictShell nxt;
                if (!merge_disjoint_shells(acc, parts[i], nxt, err)) return BoolStatus::Error;
                acc = std::move(nxt);
            }
            out = std::move(acc);
            return BoolStatus::Ok;
        }
        if (negA.empty() && !negB.empty()) {
            if (op == BREP_BSP3D_OP_UNION || op == BREP_BSP3D_OP_INTER)
                return boolean_op_status(b_in, a_in, op, out, err);
            /* Reject nested islands inside B on A \ B cleanly (fail-closed) or partition topB/islB. */
            for (const auto &p : posB) {
                for (const auto &v : negB) {
                    bool is_in = false;
                    if (!check_strict_inside(v, p, is_in)) return BoolStatus::Error;
                    if (is_in) { err = "DIFF with cavity-island tool unsupported"; return BoolStatus::Error; }
                }
            }
            /* A \ (P_B \ V_B) = (A \ P_B) ∪ (A ∩ V_B) with strict BoolStatus error propagation! */
            StrictShell pA, pB;
            if (!merge_list(posA, pA) || !merge_list(posB, pB)) { err = "failed merging positive shells"; return BoolStatus::Error; }
            std::vector<StrictShell> parts;
            StrictShell d_ap; std::string derr;
            BoolStatus dst = boolean_op_status(pA, pB, BREP_BSP3D_OP_DIFF, d_ap, derr);
            if (dst == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
            if (dst == BoolStatus::Ok) parts.push_back(std::move(d_ap));
            for (const auto &v : negB) {
                StrictShell i_av; std::string ierr;
                BoolStatus ist = boolean_op_status(pA, v, BREP_BSP3D_OP_INTER, i_av, ierr);
                if (ist == BoolStatus::Error) { err = ierr; return BoolStatus::Error; }
                if (ist == BoolStatus::Ok) parts.push_back(std::move(i_av));
            }
            if (parts.empty()) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
            /* Since every v in negB is strictly inside P_B, (A \ P_B) and (A ∩ v) are strictly disjoint! */
            if (!merge_list(parts, out)) return BoolStatus::Error;
            return BoolStatus::Ok;
        }
        err = "Boolean between two multi-cavity shells unsupported";
        return BoolStatus::Error;
    }

    std::vector<StrictShell> result;
    if (op == BREP_BSP3D_OP_UNION) {
        result = std::move(posA);
        for (auto &bc : posB) {
            StrictShell cur = std::move(bc);
            std::vector<StrictShell> next_r;
            for (auto &ac : result) {
                if (shells_aabb_disjoint(ac, cur)) { next_r.push_back(std::move(ac)); continue; }
                StrictShell hA, hB, merged;
                if (!harmonize_pair_w1(ac, cur, hA, hB, err)) return BoolStatus::Error;
                if (boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_UNION, merged, err) != BoolStatus::Ok) return BoolStatus::Error;
                if (merged.hdr.n_shells == 1ULL) cur = std::move(merged);
                else {
                    std::vector<StrictShell> ps;
                    if (!split_shell_components(merged, ps, err)) return BoolStatus::Error;
                    for (const auto &pc : ps)
                        if (shell_signed_volume(pc) < 0.0) {
                            err = "multi-shell UNION produced nested cavity (unsupported)";
                            return BoolStatus::Error;
                        }
                    next_r.push_back(std::move(ac));
                }
            }
            next_r.push_back(std::move(cur));
            result = std::move(next_r);
        }
    } else if (op == BREP_BSP3D_OP_DIFF) {
        result = std::move(posA);
        for (const auto &bc : posB) {
            std::vector<StrictShell> next_r;
            for (auto &ac : result) {
                if (shells_aabb_disjoint(ac, bc)) { next_r.push_back(std::move(ac)); continue; }
                StrictShell hA, hB, nxt; std::string derr;
                if (!harmonize_pair_w1(ac, bc, hA, hB, err)) return BoolStatus::Error;
                BoolStatus st = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, nxt, derr);
                if (st == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                if (st == BoolStatus::Ok && !split_shell_components(nxt, next_r, err)) return BoolStatus::Error;
            }
            result = std::move(next_r);
        }
    } else {
        for (const auto &ac : posA)
            for (const auto &bc : posB) {
                if (shells_aabb_disjoint(ac, bc)) continue;
                StrictShell hA, hB, nxt; std::string derr;
                if (!harmonize_pair_w1(ac, bc, hA, hB, err)) return BoolStatus::Error;
                BoolStatus st = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_INTER, nxt, derr);
                if (st == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                if (st == BoolStatus::Ok && !split_shell_components(nxt, result, err)) return BoolStatus::Error;
            }
    }
    if (result.empty()) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
    out = std::move(result[0]);
    for (size_t i = 1; i < result.size(); i++) {
        StrictShell nxt;
        if (!merge_disjoint_shells(out, result[i], nxt, err)) return BoolStatus::Error;
        out = std::move(nxt);
    }
    return BoolStatus::Ok;
}

inline bool boolean_op(const StrictShell &a_in, const StrictShell &b_in, uint64_t op, StrictShell &out, std::string &err) {
    return boolean_op_status(a_in, b_in, op, out, err) == BoolStatus::Ok;
}

/* 6. Verified STEP v2 Export + StepVerify --strict + Atomic File I/O. */
inline bool export_step_bytes(const StrictShell &sh, uint64_t step_flags, std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!check_shell_wf(sh)) return fail(err, "cannot export invalid shell");
    const size_t nv = sh.hdr.n_verts, nf = sh.hdr.n_faces, nl = sh.hdr.n_loops, nh = sh.hdr.n_hes, ne = nh / 2 + 1;
    std::vector<BrepStepVert> sv(nv); std::vector<BrepStepEdge> se(ne); std::vector<BrepStepHe> she(nh);
    std::vector<BrepStepLoop> slp(nl); std::vector<BrepStepFace> sfa(nf); std::vector<uint64_t> hmap(nh);
    VkPolyStepPackBufs sb{sv.data(), nv, se.data(), ne, she.data(), nh, slp.data(), nl, sfa.data(), nf, hmap.data(), nh};
    VkPolyShellBufs shb = sh.const_bufs(); BrepStepDesc desc{}; count_x64(4ULL);
    if (leanqbe_brep_vk_pack_step_export_v2(&sh.hdr, &shb, &sb, step_flags, &desc) != BREP_OK
        || leanqbe_brep_step_validate_verts_edges(&desc) != BREP_OK
        || leanqbe_brep_step_validate_topo(&desc) != BREP_OK
        || leanqbe_brep_step_validate_loops(&desc) != BREP_OK) return fail(err, "StepExport v2 pack/validate failed");
    size_t cap = std::max<size_t>(nh * 256 + 16384, 65536); uint64_t out_len = 0ULL;
    for (int a = 0; a < 8; a++, cap *= 2, out_len = 0ULL) {
        out_bytes.resize(cap); count_x64();
        uint64_t rc = leanqbe_brep_step_export_canonical(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_OK && out_len > 100ULL && out_len <= cap) { out_bytes.resize((size_t)out_len); break; }
        if (rc != BREP_ERR_CAPACITY && rc != BREP_STEP_OVF) return fail(err, "StepExport v2 export_canonical failed");
    }
    if (!out_len) return fail(err, "StepExport v2 buffer exhausted");
    size_t scap = std::max<size_t>(nh * 8 + nf * 16 + 4096, 16384);
    for (int a = 0; a < 5; a++, scap *= 2) {
        std::vector<BrepStepVSlot> slots(scap); std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{out_bytes.data(), out_bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64(); uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc != BREP_ERR_CAPACITY) return fail(err, "StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    }
    return fail(err, "StepVerify slot capacity exhausted");
}

inline bool write_bytes_atomic(const std::filesystem::path &path, const uint8_t *data, size_t len, std::string &err) {
    std::filesystem::path tmp = make_unique_tmp_path(path);
    { std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
      if (!out) return fail(err, "cannot open temp file for atomic write");
      out.write(reinterpret_cast<const char *>(data), (std::streamsize)len); out.flush();
      if (!out.good()) { out.close(); std::error_code ec; std::filesystem::remove(tmp, ec); return fail(err, "atomic write error"); } }
    std::error_code ec; std::filesystem::rename(tmp, path, ec);
    if (ec) { std::filesystem::remove(tmp, ec); return fail(err, "atomic rename failed"); }
    return true;
}
inline bool export_step_file(const StrictShell &sh, const std::filesystem::path &path, uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_step_bytes(sh, step_flags, bytes, err) && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}
} // namespace dune3d::vkstrict

#include "vkernel_strict_v5c_host.hpp"
#include "vkernel_strict_v5d_analytic_host.hpp"
