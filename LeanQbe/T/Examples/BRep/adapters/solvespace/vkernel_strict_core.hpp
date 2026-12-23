/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Stage V5d-2 Strict Verified-Only VKernel Polyhedral/Alg/Fillet/HLR Host Core
 * (`vkernel_strict_core.hpp`):
 * Drives ONLY kernel-verified SysV x86-64 machine-code objects (`libvbrep.a`,
 * ZERO `brep_exact_core.c`, ZERO `cag_bridge.cpp`, ZERO `src/srf/` unverified
 * Booleans/NURBS, ZERO OpenCASCADE).
 */
#ifndef SOLVESPACE_VKERNEL_STRICT_CORE_HPP
#define SOLVESPACE_VKERNEL_STRICT_CORE_HPP

#define BREP_LINK_VERIFIED_X64_PROFILE_PROD       1
#define BREP_LINK_VERIFIED_X64_XFORM_PROD         1
#define BREP_LINK_VERIFIED_X64_MINKP              1
#define BREP_LINK_VERIFIED_X64_BSP3D              1
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL    1
#define BREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD   1
#define BREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL     1
#define BREP_LINK_VERIFIED_X64_VKERNEL_POLY       1
#define BREP_LINK_VERIFIED_X64_VKERNEL_ALG        1
#define BREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI 1
#define BREP_LINK_VERIFIED_X64_VKERNEL_HLR        1
#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET     1
#define BREP_LINK_VERIFIED_X64_STEP_V2            1
#define BREP_LINK_VERIFIED_STEP_V3_X64            1
#define BREP_LINK_VERIFIED_VKAB_X64               1
#define BREP_LINK_VERIFIED_VKCAD3D_X64            1

#include "brep_vkernel_poly_proto.h"
#include "brep_vkernel_alg_proto.h"
#include "brep_vkernel_curved_ssi_proto.h"
#include "brep_vkernel_analytic_bool_proto.h"
#include "brep_vkernel_cad3d_proto.h"
#include "brep_vkernel_hlr_proto.h"
#include "brep_vkernel_fillet_proto.h"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <limits>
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
extern uint64_t leanqbe_brep_dcel2d_check_twins(
    const BrepDcel2DHe *hes, uint64_t n_he, uint64_t n_verts, uint64_t n_faces);
extern uint64_t leanqbe_brep_dcel2d_check_cycles(
    const BrepDcel2DHe *hes, uint64_t n_he, const BrepDcel2DCycle *cycles,
    uint64_t n_cycles, uint64_t n_faces, uint64_t n_comps);
extern uint64_t leanqbe_brep_dcel2d_check_euler_components(
    const BrepDcel2DEuler *eu, const BrepDcel2DCycle *cycles, uint64_t n_cycles);
#ifdef __cplusplus
}
#endif

namespace slvs_vkstrict {

static constexpr double kPi = 3.14159265358979323846;

inline std::atomic<uint64_t> g_strict_x64_calls{0};
inline std::atomic<uint64_t> g_tmp_seq{0};

inline void count_x64(uint64_t n = 1ULL) {
    g_strict_x64_calls.fetch_add(n, std::memory_order_relaxed);
}
inline uint64_t total_x64_calls() {
    return g_strict_x64_calls.load(std::memory_order_relaxed);
}
inline void reset_x64_calls() {
    g_strict_x64_calls.store(0ULL, std::memory_order_relaxed);
}

inline bool fail(std::string &err, const std::string &msg) {
    err = msg;
    return false;
}

inline uint64_t uabs_i64(int64_t x) {
    return (x < 0) ? (0ULL - static_cast<uint64_t>(x)) : static_cast<uint64_t>(x);
}

inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    count_x64();
    return leanqbe_brep_vk_gcd_u64(a, b);
}

inline uint64_t lcm_u64_capped(uint64_t a, uint64_t b, uint64_t cap) {
    if (!a || !b) return 0ULL;
    uint64_t q = a / gcd_u64(a, b);
    return (q > cap / b) ? 0ULL : (q * b);
}

inline void gcd_reduce4(int64_t &a, int64_t &b, int64_t &c, int64_t &d) {
    uint64_t g = gcd_u64(gcd_u64(uabs_i64(a), uabs_i64(b)),
                         gcd_u64(uabs_i64(c), uabs_i64(d)));
    if (g > 1ULL) {
        a /= static_cast<int64_t>(g);
        b /= static_cast<int64_t>(g);
        c /= static_cast<int64_t>(g);
        d /= static_cast<int64_t>(g);
    }
}

inline bool checked_round_i64(double v, int64_t sd, int64_t bound,
                              int64_t &out, std::string &err) {
    if (!std::isfinite(v) || sd < 1 || bound < 0) {
        return fail(err, "non-finite value or invalid scale");
    }
    double sv = v * static_cast<double>(sd);
    if (!std::isfinite(sv) || std::fabs(sv) > static_cast<double>(bound)) {
        return fail(err, "scaled coordinate exceeds exact integer bound");
    }
    int64_t rv = static_cast<int64_t>(std::llround(sv));
    if (uabs_i64(rv) > static_cast<uint64_t>(bound)) {
        return fail(err, "rounded coordinate exceeds exact integer bound");
    }
    out = rv;
    return true;
}

inline std::filesystem::path make_unique_tmp_path(const std::filesystem::path &base) {
    uint64_t seq = g_tmp_seq.fetch_add(1ULL, std::memory_order_relaxed);
    uint64_t pid = 0ULL;
#if !defined(_WIN32)
    pid = static_cast<uint64_t>(::getpid());
#endif
    std::filesystem::path tmp = base;
    tmp += ".strict_tmp." + std::to_string(pid) + "." + std::to_string(seq);
    return tmp;
}

inline bool write_bytes_atomic(const std::filesystem::path &path,
                               const uint8_t *data, size_t len,
                               std::string &err) {
    std::filesystem::path tmp = make_unique_tmp_path(path);
    {
        std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
        if (!out) return fail(err, "cannot open temp file for atomic write");
        out.write(reinterpret_cast<const char *>(data), static_cast<std::streamsize>(len));
        out.flush();
        if (!out.good()) {
            out.close();
            std::error_code ec;
            std::filesystem::remove(tmp, ec);
            return fail(err, "atomic write I/O error");
        }
    }
    std::error_code ec;
    std::filesystem::rename(tmp, path, ec);
    if (ec) {
        std::filesystem::remove(tmp, ec);
        return fail(err, "atomic rename failed");
    }
    return true;
}

inline bool verify_step_bytes_strict(const uint8_t *data, size_t len,
                                     uint64_t &err_code_out, std::string &err) {
    if (!data || len == 0) return fail(err, "empty STEP stream");
    size_t scap = std::max<size_t>(len / 8 + 4096u, 16384u);
    for (int a = 0; a < 5; a++, scap *= 2) {
        if (scap > BREP_STEPV_MAX_SLOTS) scap = static_cast<size_t>(BREP_STEPV_MAX_SLOTS);
        std::vector<BrepStepVSlot> slots(scap);
        std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{data, len, slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64();
        uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        err_code_out = vd.err_code;
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc != BREP_ERR_CAPACITY || scap >= BREP_STEPV_MAX_SLOTS) {
            return fail(err, "StepVerify --strict failed (rc=" + std::to_string(vrc)
                             + ", err=" + std::to_string(vd.err_code) + ")");
        }
    }
    return fail(err, "StepVerify slot capacity exhausted");
}

/* ============================================================================
 * 1. Canonical Polyhedral Shell (`VKernelPoly`)
 * ============================================================================ */

struct StrictPolyShell {
    VkPolyShellHdr          hdr{};
    std::vector<VkPolyVert> verts;
    std::vector<VkPolySurf> surfs;
    std::vector<VkPolyFace> faces;
    std::vector<VkPolyLoop> loops;
    std::vector<VkPolyHe>   hes;

    void reserve_caps(size_t nv, size_t ns, size_t nf, size_t nl, size_t nh) {
        verts.assign(std::max<size_t>(nv, 16), {});
        surfs.assign(std::max<size_t>(ns, 16), {});
        faces.assign(std::max<size_t>(nf, 16), {});
        loops.assign(std::max<size_t>(nl, 16), {});
        hes.assign(std::max<size_t>(nh, 64), {});
        hdr = {};
    }
    VkPolyShellBufs bufs() {
        return {verts.data(), verts.size(), surfs.data(), surfs.size(),
                faces.data(), faces.size(), loops.data(), loops.size(),
                hes.data(), hes.size()};
    }
    VkPolyShellBufs const_bufs() const {
        return const_cast<StrictPolyShell *>(this)->bufs();
    }
    void shrink_to_hdr() {
        verts.resize(static_cast<size_t>(hdr.n_verts));
        surfs.resize(static_cast<size_t>(hdr.n_surfs));
        faces.resize(static_cast<size_t>(hdr.n_faces));
        loops.resize(static_cast<size_t>(hdr.n_loops));
        hes.resize(static_cast<size_t>(hdr.n_hes));
    }
    bool valid() const {
        return hdr.n_faces > 0 && hdr.n_verts > 0 && hdr.n_hes > 0 && hdr.scale_den >= 1;
    }
};

inline bool check_shell_wf(const StrictPolyShell &sh) {
    if (!sh.valid()) return false;
    VkPolyShellBufs b = sh.const_bufs();
    count_x64();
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
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2};
    static constexpr int kV[6] = {1, 0, 0, 2, 2, 1};
    u = c[kU[proj % 6]];
    vv = c[kV[proj % 6]];
}

inline void vert_to_double(const StrictPolyShell &sh, uint64_t vi,
                           double &x, double &y, double &z) {
    const VkPolyVert &v = sh.verts[static_cast<size_t>(vi)];
    const double den = static_cast<double>(v.w) * static_cast<double>(sh.hdr.scale_den);
    x = static_cast<double>(v.x) / den;
    y = static_cast<double>(v.y) / den;
    z = static_cast<double>(v.z) / den;
}

inline int64_t choose_scale_den(const std::vector<double> &vals, std::string &err) {
    double max_abs = 0.0;
    for (double v : vals) {
        if (!std::isfinite(v)) { err = "non-finite coordinate"; return 0; }
        max_abs = std::max(max_abs, std::fabs(v));
    }
    if (max_abs > static_cast<double>(VKPOLY_COORD_BOUND)) {
        err = "coordinate exceeds 2^18 exact integer bound";
        return 0;
    }
    static constexpr int64_t kCands[] = {1, 10, 100, 1000};
    for (int64_t sd : kCands) {
        if (max_abs * static_cast<double>(sd) > 131072.0) continue;
        bool exact = true;
        for (double v : vals) {
            if (std::fabs(v * static_cast<double>(sd) - std::round(v * static_cast<double>(sd))) > 1e-6) {
                exact = false;
                break;
            }
        }
        if (exact) return sd;
    }
    for (int i = 3; i >= 0; i--) {
        if (max_abs * static_cast<double>(kCands[i]) <= 131072.0) return kCands[i];
    }
    return 1;
}

inline bool validate_loop_dcel2d(uint64_t n_pts) {
    if (n_pts < 3ULL || n_pts > 4096ULL) return false;
    const uint32_t n = static_cast<uint32_t>(n_pts);
    std::vector<BrepDcel2DHe> hes(2u * n);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nxt = (i + 1u) % n, prv = (i + n - 1u) % n;
        hes[i]     = {i, nxt, n + i, nxt, prv, 1u, i, 5u};
        hes[n + i] = {nxt, i, i, n + prv, n + nxt, 0u, i, 1u};
    }
    BrepDcel2DCycle cycs[2] = {
        {1u, 0u, n, 1u, 1u, 0u, 0u, 0u},
        {0u, n,  n, 0u, 0u, 2u, n,  0u}
    };
    BrepDcel2DEuler eu{n_pts, 2ULL * n_pts, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL};
    count_x64(3ULL);
    return leanqbe_brep_dcel2d_check_twins(hes.data(), 2ULL * n_pts, n_pts, 2ULL) == BREP_OK
        && leanqbe_brep_dcel2d_check_cycles(hes.data(), 2ULL * n_pts, cycs, 2ULL, 2ULL, 1ULL) == BREP_OK
        && leanqbe_brep_dcel2d_check_euler_components(&eu, cycs, 2ULL) == BREP_OK;
}

inline bool earclip_face_2d(const std::vector<VkPolyPt2> &pts,
                            const std::vector<VkPolyLoop2> &loops,
                            std::vector<VkPolyTri2> &out_tris,
                            int64_t &out_area2) {
    if (pts.size() < 3 || loops.empty()) return false;
    size_t rcap = pts.size() + 2 * loops.size() + 16;
    size_t hcap = loops.size() + 8;
    size_t tcap = rcap + 16;
    for (int a = 0; a < 6; a++) {
        std::vector<uint64_t> ring(rcap), ho(hcap), hr(hcap);
        out_tris.resize(tcap);
        VkPolyEarOut eo{ring.data(), rcap, ho.data(), hr.data(), hcap,
                        out_tris.data(), tcap, 0ULL, 0LL, 0ULL};
        count_x64();
        uint64_t rc = leanqbe_brep_vk_bridge_and_earclip_face(
            pts.data(), pts.size(), loops.data(), loops.size(), &eo);
        if (rc == BREP_OK) {
            out_tris.resize(static_cast<size_t>(eo.n_tris));
            out_area2 = eo.total_area2;
            return true;
        }
        if (rc != BREP_ERR_CAPACITY) return false;
        rcap *= 2; hcap *= 2; tcap *= 2;
    }
    return false;
}

inline double poly_shell_signed_volume(const StrictPolyShell &sh) {
    if (!sh.valid()) return 0.0;
    bool all_w1 = true;
    for (uint64_t i = 0; i < sh.hdr.n_verts && all_w1; i++) {
        const VkPolyVert &v = sh.verts[static_cast<size_t>(i)];
        all_w1 = (v.w == 1LL && uabs_i64(v.x) <= VKPOLY_COORD_BOUND
               && uabs_i64(v.y) <= VKPOLY_COORD_BOUND && uabs_i64(v.z) <= VKPOLY_COORD_BOUND);
    }
    if (all_w1) {
        VkPolyShellBufs b = sh.const_bufs();
        VkPolyI128 v6{};
        count_x64();
        if (leanqbe_brep_vk_shell_signed_vol6(&sh.hdr, &b, &v6) == BREP_OK) {
            long double sd = static_cast<long double>(sh.hdr.scale_den);
            return static_cast<double>(
                (static_cast<long double>(v6.hi) * 18446744073709551616.0L
                 + static_cast<long double>(v6.lo)) / (6.0L * sd * sd * sd));
        }
    }
    double v6 = 0.0;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        uint64_t flp = sh.faces[static_cast<size_t>(f)].first_loop;
        double ax = 0.0, ay = 0.0, az = 0.0;
        vert_to_double(sh, sh.hes[static_cast<size_t>(sh.loops[static_cast<size_t>(flp)].first_he)].v0,
                       ax, ay, az);
        for (uint64_t lk = 0; lk < sh.faces[static_cast<size_t>(f)].n_loops; lk++) {
            const VkPolyLoop &lp = sh.loops[static_cast<size_t>(flp + lk)];
            uint64_t cur = lp.first_he;
            for (uint64_t hk = 0; hk < lp.n_hes; hk++, cur = sh.hes[static_cast<size_t>(cur)].next) {
                double ux = 0.0, uy = 0.0, uz = 0.0, vx = 0.0, vy = 0.0, vz = 0.0;
                vert_to_double(sh, sh.hes[static_cast<size_t>(cur)].v0, ux, uy, uz);
                vert_to_double(sh, sh.hes[static_cast<size_t>(cur)].v1, vx, vy, vz);
                v6 += ax * (uy * vz - uz * vy) - ay * (ux * vz - uz * vx) + az * (ux * vy - uy * vx);
            }
        }
    }
    return v6 / 6.0;
}

/* ============================================================================
 * 2. Verified Polyhedral Extrude & Planar Revolve (`ProfileProd` + `VKernelPoly`)
 * ============================================================================ */

inline bool produce_poly_extrude(const std::vector<BrepProfLoop> &loops,
                                 const std::vector<BrepProfSeg> &segs,
                                 int64_t z0, int64_t z1, int64_t scale_den,
                                 uint64_t bot_tag, uint64_t top_tag,
                                 StrictPolyShell &out, std::string &err) {
    if (loops.empty() || segs.size() < 3 || scale_den < 1) {
        return fail(err, "invalid poly extrude inputs");
    }
    const uint64_t m = segs.size();
    BrepProfInput inp{loops.data(), loops.size(), segs.data(), m};
    BrepProfExtrudeParams ext{z0, z1, bot_tag, top_tag};
    size_t vcap = static_cast<size_t>(2 * m + 16);
    size_t scap = static_cast<size_t>(m + 16);
    size_t hcap = static_cast<size_t>(6 * m + 32);
    std::vector<BrepProfVert3> pv;
    std::vector<BrepProfSurf>  ps;
    std::vector<BrepProfFace>  pf;
    std::vector<BrepProfHe>    ph;
    BrepProfCounts pc{};
    uint64_t rc = BREP_ERR_CAPACITY;
    for (int a = 0; a < 6; a++, vcap *= 2, scap *= 2, hcap *= 2) {
        pv.resize(vcap); ps.resize(scap); pf.resize(scap); ph.resize(hcap);
        BrepProfOutBufs pb{pv.data(), vcap, ps.data(), scap, pf.data(), scap, ph.data(), hcap};
        count_x64();
        rc = leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc);
        if (rc == BREP_OK) break;
        if (rc != BREP_ERR_CAPACITY) {
            return fail(err, "ProfileProd extrude failed (rc=" + std::to_string(rc) + ")");
        }
    }
    count_x64();
    if (rc != BREP_OK
        || leanqbe_brep_prof_check_shell_watertight(ph.data(), pc.n_hes, pc.n_verts, pc.n_faces) != BREP_OK) {
        return fail(err, "ProfileProd extrude watertight check failed");
    }
    BrepProfOutBufs pb{pv.data(), pv.size(), ps.data(), ps.size(), pf.data(), pf.size(), ph.data(), ph.size()};
    size_t nv = static_cast<size_t>(pc.n_verts + 16);
    size_t ns = static_cast<size_t>(pc.n_surfs + 16);
    size_t nl = static_cast<size_t>(2 * loops.size() + m + 16);
    size_t nh = static_cast<size_t>(pc.n_hes + 32);
    for (int a = 0; a < 6; a++, nv *= 2, ns *= 2, nl *= 2, nh *= 2) {
        out.reserve_caps(nv, ns, ns, nl, nh);
        VkPolyShellBufs ob = out.bufs();
        count_x64();
        rc = leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &ob, &out.hdr);
        if (rc == BREP_OK) {
            out.hdr.scale_den = scale_den;
            out.shrink_to_hdr();
            return check_shell_wf(out) ? true : fail(err, "check_shell_wf failed");
        }
        if (rc != BREP_ERR_CAPACITY) {
            return fail(err, "from_profile_prod failed (rc=" + std::to_string(rc) + ")");
        }
    }
    return fail(err, "from_profile_prod capacity exhausted");
}

inline bool compute_exact_face_plane(const std::vector<VkPolyVert> &verts,
                                     const std::vector<uint64_t> &fvs_outer,
                                     const std::vector<uint64_t> &fvs_all,
                                     int64_t &pa, int64_t &pb, int64_t &pc, int64_t &pd) {
    if (fvs_outer.size() < 3) return false;
    for (uint64_t vi : fvs_all) {
        if (vi >= verts.size()) return false;
        const VkPolyVert &v = verts[static_cast<size_t>(vi)];
        if (v.w < 1LL || v.w > static_cast<int64_t>(VKPOLY_HOM_BOUND)
            || uabs_i64(v.x) > VKPOLY_HOM_BOUND || uabs_i64(v.y) > VKPOLY_HOM_BOUND
            || uabs_i64(v.z) > VKPOLY_HOM_BOUND) {
            return false;
        }
    }
    auto abs128 = [](__int128 x) -> unsigned __int128 {
        return x < 0 ? static_cast<unsigned __int128>(-(x + 1)) + 1 : static_cast<unsigned __int128>(x);
    };
    auto gcd128 = [](unsigned __int128 a, unsigned __int128 b) -> unsigned __int128 {
        while (b) { unsigned __int128 r = a % b; a = b; b = r; }
        return a;
    };
    const VkPolyVert &v0 = verts[static_cast<size_t>(fvs_outer[0])];
    bool found = false;
    for (size_t i = 1; i + 1 < fvs_outer.size() && !found; i++) {
        const VkPolyVert &v1 = verts[static_cast<size_t>(fvs_outer[i])];
        const VkPolyVert &v2 = verts[static_cast<size_t>(fvs_outer[i + 1])];
        __int128 e1x = static_cast<__int128>(v1.x) * v0.w - static_cast<__int128>(v0.x) * v1.w;
        __int128 e1y = static_cast<__int128>(v1.y) * v0.w - static_cast<__int128>(v0.y) * v1.w;
        __int128 e1z = static_cast<__int128>(v1.z) * v0.w - static_cast<__int128>(v0.z) * v1.w;
        __int128 e2x = static_cast<__int128>(v2.x) * v0.w - static_cast<__int128>(v0.x) * v2.w;
        __int128 e2y = static_cast<__int128>(v2.y) * v0.w - static_cast<__int128>(v0.y) * v2.w;
        __int128 e2z = static_cast<__int128>(v2.z) * v0.w - static_cast<__int128>(v0.z) * v2.w;
        __int128 nx = e1y * e2z - e1z * e2y;
        __int128 ny = e1z * e2x - e1x * e2z;
        __int128 nz = e1x * e2y - e1y * e2x;
        if (!nx && !ny && !nz) continue;
        __int128 a = nx * v0.w, b = ny * v0.w, c = nz * v0.w;
        __int128 d = -(nx * v0.x + ny * v0.y + nz * v0.z);
        unsigned __int128 g = gcd128(gcd128(abs128(a), abs128(b)), gcd128(abs128(c), abs128(d)));
        if (g > 1) {
            a /= static_cast<__int128>(g);
            b /= static_cast<__int128>(g);
            c /= static_cast<__int128>(g);
            d /= static_cast<__int128>(g);
        }
        if (abs128(a) > VKPOLY_COORD_BOUND || abs128(b) > VKPOLY_COORD_BOUND
            || abs128(c) > VKPOLY_COORD_BOUND || abs128(d) > VKPOLY_PLANE_D_BOUND) {
            return false;
        }
        pa = static_cast<int64_t>(a);
        pb = static_cast<int64_t>(b);
        pc = static_cast<int64_t>(c);
        pd = static_cast<int64_t>(d);
        found = true;
    }
    if (!found) return false;
    for (uint64_t vi : fvs_all) {
        const VkPolyVert &v = verts[static_cast<size_t>(vi)];
        if (static_cast<__int128>(pa) * v.x + static_cast<__int128>(pb) * v.y
            + static_cast<__int128>(pc) * v.z + static_cast<__int128>(pd) * v.w != 0) {
            return false;
        }
    }
    uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
    uint64_t w_lcm = 1ULL;
    for (uint64_t vi : fvs_outer) {
        w_lcm = lcm_u64_capped(w_lcm, static_cast<uint64_t>(verts[static_cast<size_t>(vi)].w),
                               VKPOLY_HOM_BOUND);
        if (!w_lcm) return false;
    }
    __int128 area2 = 0;
    const size_t n = fvs_outer.size();
    for (size_t i = 0; i < n; i++) {
        const VkPolyVert &va = verts[static_cast<size_t>(fvs_outer[i])];
        const VkPolyVert &vb = verts[static_cast<size_t>(fvs_outer[(i + 1) % n])];
        int64_t ua = 0, sa = 0, ub = 0, sb = 0;
        proj_uv_i64(va, proj, ua, sa);
        proj_uv_i64(vb, proj, ub, sb);
        __int128 ma = static_cast<__int128>(w_lcm / static_cast<uint64_t>(va.w));
        __int128 mb = static_cast<__int128>(w_lcm / static_cast<uint64_t>(vb.w));
        area2 += (static_cast<__int128>(ua) * ma) * (static_cast<__int128>(sb) * mb)
               - (static_cast<__int128>(ub) * mb) * (static_cast<__int128>(sa) * ma);
    }
    if (area2 == 0) return false;
    if (area2 < 0) { pa = -pa; pb = -pb; pc = -pc; pd = -pd; }
    return true;
}

inline bool produce_revolve_planar(const std::vector<BrepProfLoop> &loops,
                                   const std::vector<BrepProfSeg> &segs,
                                   const BrepProfRevolveParams &rev, int64_t scale_den,
                                   StrictPolyShell &out, std::string &err) {
    if (loops.empty() || segs.size() < 3 || scale_den < 1) {
        return fail(err, "invalid planar revolve inputs");
    }
    for (const auto &s : segs) {
        if (s.kind != BREP_PPROD_SEG_LINE) {
            return fail(err, "curved segment in planar revolve");
        }
    }
    BrepProfInput inp{loops.data(), loops.size(), segs.data(), segs.size()};
    BrepProfCounts meas{}, pc{};
    count_x64();
    if (leanqbe_brep_prof_revolve_measure(&inp, &rev, &meas) != BREP_OK) {
        return fail(err, "ProfileProd revolve_measure failed");
    }
    std::vector<BrepProfVert3> pv(static_cast<size_t>(meas.n_verts + 8));
    std::vector<BrepProfSurf>  ps(static_cast<size_t>(meas.n_surfs + 8));
    std::vector<BrepProfFace>  pf(static_cast<size_t>(meas.n_faces + 8));
    std::vector<BrepProfHe>    ph(static_cast<size_t>(meas.n_hes + 16));
    BrepProfOutBufs pb{pv.data(), pv.size(), ps.data(), ps.size(),
                       pf.data(), pf.size(), ph.data(), ph.size()};
    count_x64(2ULL);
    if (leanqbe_brep_prof_produce_revolve(&inp, &rev, &pb, &pc) != BREP_OK
        || leanqbe_brep_prof_check_shell_watertight(ph.data(), pc.n_hes, pc.n_verts, pc.n_faces) != BREP_OK) {
        return fail(err, "ProfileProd produce_revolve failed");
    }
    if (!rev.full_360 && pc.n_faces < 2ULL) {
        return fail(err, "partial revolve missing cap faces");
    }
    const uint64_t nl_tot = (rev.full_360 ? 0ULL : 2ULL * loops.size())
                          + (pc.n_faces - (rev.full_360 ? 0ULL : 2ULL));
    out.reserve_caps(static_cast<size_t>(pc.n_verts), static_cast<size_t>(pc.n_faces),
                     static_cast<size_t>(pc.n_faces), static_cast<size_t>(nl_tot),
                     static_cast<size_t>(pc.n_hes));
    for (uint64_t i = 0; i < pc.n_verts; i++) {
        int64_t x = pv[static_cast<size_t>(i)].x;
        int64_t y = pv[static_cast<size_t>(i)].y;
        int64_t z = pv[static_cast<size_t>(i)].z;
        int64_t w = pv[static_cast<size_t>(i)].w;
        if (w < 1LL) return fail(err, "non-positive revolved vertex weight");
        gcd_reduce4(x, y, z, w);
        out.verts[static_cast<size_t>(i)] = {x, y, z, w};
    }
    std::vector<uint64_t> old2new(static_cast<size_t>(pc.n_hes), UINT64_MAX), new2old;
    new2old.reserve(static_cast<size_t>(pc.n_hes));
    uint64_t lp_cur = 0;
    for (uint64_t f = 0; f < pc.n_faces; f++) {
        out.faces[static_cast<size_t>(f)] = {f, lp_cur, pf[static_cast<size_t>(f)].n_loops,
                                             pf[static_cast<size_t>(f)].origin_tag};
        std::vector<uint64_t> fvs_outer, fvs_all;
        for (uint64_t li = 0; li < pf[static_cast<size_t>(f)].n_loops; li++) {
            if (lp_cur >= out.loops.size()) return fail(err, "revolve loop buffer capacity exceeded");
            uint64_t st_he = UINT64_MAX;
            for (uint64_t h = 0; h < pc.n_hes; h++) {
                if (ph[static_cast<size_t>(h)].face == f && ph[static_cast<size_t>(h)].loop == li) {
                    st_he = h;
                    break;
                }
            }
            if (st_he == UINT64_MAX) return fail(err, "revolve face missing loop HE");
            uint64_t he0 = new2old.size(), cur = st_he, cnt = 0;
            do {
                if (old2new[static_cast<size_t>(cur)] != UINT64_MAX || cnt > pc.n_hes) {
                    return fail(err, "revolve non-simple loop");
                }
                old2new[static_cast<size_t>(cur)] = new2old.size();
                new2old.push_back(cur);
                if (li == 0) fvs_outer.push_back(ph[static_cast<size_t>(cur)].v0);
                fvs_all.push_back(ph[static_cast<size_t>(cur)].v0);
                cur = ph[static_cast<size_t>(cur)].next;
                cnt++;
            } while (cur != st_he);
            uint64_t is_h = (li > 0 && !rev.full_360 && f < 2) ? loops[static_cast<size_t>(li)].is_hole : 0ULL;
            out.loops[static_cast<size_t>(lp_cur++)] = {f, he0, cnt, is_h};
        }
        int64_t pa = 0, pb_p = 0, pc_p = 0, pd = 0;
        if (!compute_exact_face_plane(out.verts, fvs_outer, fvs_all, pa, pb_p, pc_p, pd)) {
            return fail(err, "revolve face plane synthesis/incidence failed");
        }
        out.surfs[static_cast<size_t>(f)] = {VKPOLY_SURF_PLANE, pa, pb_p, pc_p, pd, 1LL,
                                             0ULL, pf[static_cast<size_t>(f)].origin_tag};
    }
    if (new2old.size() != static_cast<size_t>(pc.n_hes) || lp_cur != nl_tot) {
        return fail(err, "revolve packing mismatch");
    }
    for (uint64_t nh = 0; nh < pc.n_hes; nh++) {
        const BrepProfHe &oh = ph[static_cast<size_t>(new2old[static_cast<size_t>(nh)])];
        out.hes[static_cast<size_t>(nh)] = {
            oh.v0, oh.v1,
            old2new[static_cast<size_t>(oh.twin)],
            old2new[static_cast<size_t>(oh.next)],
            old2new[static_cast<size_t>(oh.prev)],
            out.faces[static_cast<size_t>(oh.face)].first_loop + oh.loop
        };
    }
    out.hdr = {pc.n_verts, pc.n_faces, pc.n_faces, lp_cur, pc.n_hes, scale_den, 1ULL, 0ULL};
    out.shrink_to_hdr();
    return check_shell_wf(out) ? true : fail(err, "revolve shell failed check_shell_wf");
}

/* ============================================================================
 * 3. Grid Rescaling & Verified Transforms (`XformProd` + `VKernelAlg` Cyclotomic)
 * ============================================================================ */

inline int64_t compute_w1_scale_den(const StrictPolyShell &sh) {
    uint64_t lcm_w = 1ULL;
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        lcm_w = lcm_u64_capped(lcm_w, static_cast<uint64_t>(sh.verts[static_cast<size_t>(i)].w),
                               VKPOLY_COORD_BOUND);
        if (!lcm_w) return 0;
    }
    uint64_t sd = lcm_w * static_cast<uint64_t>(sh.hdr.scale_den);
    return (sd > VKPOLY_COORD_BOUND) ? 0 : static_cast<int64_t>(sd);
}

inline bool rescale_shell_to_w1(const StrictPolyShell &in, int64_t target_sd,
                                StrictPolyShell &out, std::string &err) {
    if (!in.valid() || target_sd < 1 || target_sd > static_cast<int64_t>(VKPOLY_COORD_BOUND)
        || (target_sd % in.hdr.scale_den) != 0) {
        return fail(err, "invalid scale_den for grid normalization");
    }
    out = in;
    const int64_t k_sd = target_sd / in.hdr.scale_den;
    for (uint64_t i = 0; i < out.hdr.n_verts; i++) {
        VkPolyVert &v = out.verts[static_cast<size_t>(i)];
        if ((k_sd % v.w) != 0) return fail(err, "vertex weight does not divide grid");
        int64_t m = k_sd / v.w;
        __int128 nx = static_cast<__int128>(v.x) * m;
        __int128 ny = static_cast<__int128>(v.y) * m;
        __int128 nz = static_cast<__int128>(v.z) * m;
        if (nx < -static_cast<int64_t>(VKPOLY_COORD_BOUND) || nx > static_cast<int64_t>(VKPOLY_COORD_BOUND)
            || ny < -static_cast<int64_t>(VKPOLY_COORD_BOUND) || ny > static_cast<int64_t>(VKPOLY_COORD_BOUND)
            || nz < -static_cast<int64_t>(VKPOLY_COORD_BOUND) || nz > static_cast<int64_t>(VKPOLY_COORD_BOUND)) {
            return fail(err, "rescaled vertex exceeds 2^18 bound");
        }
        v = {static_cast<int64_t>(nx), static_cast<int64_t>(ny), static_cast<int64_t>(nz), 1LL};
    }
    for (uint64_t s = 0; s < out.hdr.n_surfs; s++) {
        VkPolySurf &sf = out.surfs[static_cast<size_t>(s)];
        if (sf.kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = static_cast<__int128>(sf.p3) * k_sd;
        if (pd < -static_cast<int64_t>(VKPOLY_PLANE_D_BOUND)
            || pd > static_cast<int64_t>(VKPOLY_PLANE_D_BOUND)) {
            return fail(err, "plane offset exceeds 2^38");
        }
        int64_t a = sf.p0, b = sf.p1, c = sf.p2, d = static_cast<int64_t>(pd);
        gcd_reduce4(a, b, c, d);
        sf.p0 = a; sf.p1 = b; sf.p2 = c; sf.p3 = d;
    }
    out.hdr.scale_den = target_sd;
    return check_shell_wf(out) ? true : fail(err, "rescaled shell failed check_shell_wf");
}

inline bool rescale_shell_sd_hom(const StrictPolyShell &in, int64_t target_sd,
                                 StrictPolyShell &out, std::string &err) {
    if (in.hdr.scale_den == target_sd) { out = in; return true; }
    if (!in.valid() || target_sd < 1 || target_sd > static_cast<int64_t>(VKPOLY_COORD_BOUND)
        || (target_sd % in.hdr.scale_den) != 0) {
        return fail(err, "invalid scale_den for multi-shell merge");
    }
    out = in;
    const int64_t k_sd = target_sd / in.hdr.scale_den;
    for (uint64_t i = 0; i < out.hdr.n_verts; i++) {
        VkPolyVert &v = out.verts[static_cast<size_t>(i)];
        uint64_t g = gcd_u64(static_cast<uint64_t>(k_sd), static_cast<uint64_t>(v.w));
        int64_t mul = k_sd / static_cast<int64_t>(g);
        int64_t nw  = v.w / static_cast<int64_t>(g);
        __int128 nx = static_cast<__int128>(v.x) * mul;
        __int128 ny = static_cast<__int128>(v.y) * mul;
        __int128 nz = static_cast<__int128>(v.z) * mul;
        if (nx < -static_cast<int64_t>(VKPOLY_HOM_BOUND) || nx > static_cast<int64_t>(VKPOLY_HOM_BOUND)
            || ny < -static_cast<int64_t>(VKPOLY_HOM_BOUND) || ny > static_cast<int64_t>(VKPOLY_HOM_BOUND)
            || nz < -static_cast<int64_t>(VKPOLY_HOM_BOUND) || nz > static_cast<int64_t>(VKPOLY_HOM_BOUND)) {
            return fail(err, "merged homogeneous vertex exceeds 2^30 bound");
        }
        v = {static_cast<int64_t>(nx), static_cast<int64_t>(ny), static_cast<int64_t>(nz), nw};
    }
    for (uint64_t s = 0; s < out.hdr.n_surfs; s++) {
        VkPolySurf &sf = out.surfs[static_cast<size_t>(s)];
        if (sf.kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = static_cast<__int128>(sf.p3) * k_sd;
        if (pd < -static_cast<int64_t>(VKPOLY_PLANE_D_BOUND)
            || pd > static_cast<int64_t>(VKPOLY_PLANE_D_BOUND)) {
            return fail(err, "merged plane offset exceeds 2^38");
        }
        int64_t a = sf.p0, b = sf.p1, c = sf.p2, d = static_cast<int64_t>(pd);
        gcd_reduce4(a, b, c, d);
        sf.p0 = a; sf.p1 = b; sf.p2 = c; sf.p3 = d;
    }
    out.hdr.scale_den = target_sd;
    return check_shell_wf(out) ? true : fail(err, "merged shell failed check_shell_wf");
}

template <typename ProducerFn>
inline bool run_xform_op(const StrictPolyShell &src_in, uint64_t n_copies,
                         ProducerFn &&prod, StrictPolyShell &out, std::string &err) {
    if (n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES) {
        return fail(err, "xform copy count outside [1, 4096]");
    }
    int64_t sd = compute_w1_scale_den(src_in);
    StrictPolyShell src;
    if (!sd || !rescale_shell_to_w1(src_in, sd, src, err)) return false;
    std::vector<BrepXformVert>  xvi(static_cast<size_t>(src.hdr.n_verts));
    std::vector<BrepXformVert>  xvo(static_cast<size_t>(src.hdr.n_verts * n_copies));
    std::vector<BrepXformPlane> xpi(static_cast<size_t>(src.hdr.n_faces));
    std::vector<BrepXformPlane> xpo(static_cast<size_t>(src.hdr.n_faces * n_copies));
    std::vector<BrepXformHe>    xhi(static_cast<size_t>(src.hdr.n_hes));
    std::vector<BrepXformHe>    xho(static_cast<size_t>(src.hdr.n_hes * n_copies));
    VkPolyXformPackBufs xpb{xvi.data(), xvi.size(), xpi.data(), xpi.size(), xhi.data(), xhi.size()};
    VkPolyShellBufs sb = src.const_bufs();
    BrepXformShellIn xin{};
    count_x64();
    if (leanqbe_brep_vk_to_xform_in(&src.hdr, &sb, &xpb, &xin) != BREP_OK) {
        return fail(err, "to_xform_in failed");
    }
    BrepXformShellOut xout{xvo.data(), xvo.size(), 0ULL, xpo.data(), xpo.size(), 0ULL,
                           xho.data(), xho.size(), 0ULL, 0ULL, 0LL, 0ULL};
    count_x64();
    if (prod(&xin, &xout, sd) != BREP_OK) {
        return fail(err, "XformProd producer failed");
    }
    out.reserve_caps(static_cast<size_t>(xout.n_verts), static_cast<size_t>(xout.n_faces),
                     static_cast<size_t>(xout.n_faces),
                     static_cast<size_t>(src.hdr.n_loops * n_copies),
                     static_cast<size_t>(xout.n_he));
    VkPolyShellBufs ob = out.bufs();
    count_x64();
    if (leanqbe_brep_vk_from_xform_out(&xout, &src.hdr, &sb, &ob, &out.hdr) != BREP_OK) {
        return fail(err, "from_xform_out failed");
    }
    out.shrink_to_hdr();
    return check_shell_wf(out) ? true : fail(err, "xform output failed check_shell_wf");
}

inline bool apply_xform_mat(const StrictPolyShell &src, const BrepXformMat3 &mat,
                            StrictPolyShell &out, std::string &err) {
    int64_t ds = 0;
    count_x64();
    if (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) != BREP_OK) {
        return fail(err, "non-orthogonal matrix");
    }
    return run_xform_op(src, 1ULL,
        [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t) {
            return leanqbe_brep_xform_produce_shell(in, &mat, 0ULL, xo);
        }, out, err);
}

inline bool produce_linear_array(const StrictPolyShell &src,
                                 int64_t dx, int64_t dy, int64_t dz,
                                 uint64_t n_copies, StrictPolyShell &out, std::string &err) {
    return run_xform_op(src, n_copies,
        [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t sd) -> uint64_t {
            int64_t m = sd / src.hdr.scale_den;
            __int128 sx = static_cast<__int128>(dx) * m;
            __int128 sy = static_cast<__int128>(dy) * m;
            __int128 sz = static_cast<__int128>(dz) * m;
            if (sx < -BREP_XFORM_COORD_BOUND || sx > BREP_XFORM_COORD_BOUND
                || sy < -BREP_XFORM_COORD_BOUND || sy > BREP_XFORM_COORD_BOUND
                || sz < -BREP_XFORM_COORD_BOUND || sz > BREP_XFORM_COORD_BOUND) {
                return BREP_ERR_CERT_FAIL;
            }
            return leanqbe_brep_xform_produce_linear_array(
                in, static_cast<int64_t>(sx), static_cast<int64_t>(sy),
                static_cast<int64_t>(sz), n_copies, xo);
        }, out, err);
}

inline bool produce_polar_array(const StrictPolyShell &src,
                                const std::vector<BrepXformMat3> &mats,
                                StrictPolyShell &out, std::string &err) {
    if (mats.empty()) return fail(err, "empty polar matrices");
    return run_xform_op(src, mats.size(),
        [&](const BrepXformShellIn *in, BrepXformShellOut *xo, int64_t) {
            return leanqbe_brep_xform_produce_polar_array(in, mats.data(), mats.size(), xo);
        }, out, err);
}

/* ============================================================================
 * 4. Verified Cyclotomic Q(cos 2pi/n) Polar Frames (`VKernelAlg`, ZERO trig!)
 * ============================================================================ */

struct CyclotomicTrig {
    uint64_t n = 0;
    uint64_t minpoly_deg = 0;
    double   cos_lo = 0.0, cos_hi = 0.0;
    double   sin_lo = 0.0, sin_hi = 0.0;
    double   cos_val = 1.0, sin_val = 0.0;
};

inline double vkalg_num_to_double(const BrepVkAlgArena &a, const BrepVkAlgNum &n) {
    double acc = 0.0, base = 1.0;
    for (uint64_t i = 0; i < n.len; i++) {
        acc += static_cast<double>(a.limbs[n.off + i]) * base;
        base *= 4294967296.0;
    }
    return n.neg ? -acc : acc;
}

inline double vkalg_rat_to_double(const BrepVkAlgArena &a, const BrepVkAlgRat &r) {
    return vkalg_num_to_double(a, r.num) / vkalg_num_to_double(a, r.den);
}

inline bool compute_cyclotomic_trig(uint64_t n, CyclotomicTrig &out, std::string &err) {
    if (n < 3ULL || n > BREP_VKALG_MAX_CYC_N) {
        return fail(err, "cyclotomic fold n outside [3, 32]");
    }
    size_t lcap = 131072;
    for (int att = 0; att < 3; att++, lcap *= 4) {
        std::vector<uint64_t> limbs(lcap, 0ULL);
        std::vector<BrepVkAlgNum> scr_nums(4096);
        BrepVkAlgNum   tmp[16]{};
        BrepVkAlgPoly1 scr_polys[32]{};
        BrepVkAlgPoly2 scr_bivs[8]{};
        BrepVkAlgRat   scr_rats[16]{};
        BrepVkAlgArena   arena{limbs.data(), 0ULL, lcap, tmp};
        BrepVkAlgScratch scr{scr_nums.data(), scr_nums.size(), scr_polys, 32ULL,
                             scr_bivs, 8ULL, scr_rats, 16ULL};
        BrepVkAlgNum pbuf[33]{};
        BrepVkAlgCycloFrame fr{};
        fr.psi_2cos.c = pbuf;
        fr.psi_2cos.cap = 33ULL;

        count_x64();
        uint64_t rc = leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&arena, n, &fr, &scr);
        if (rc == BREP_ERR_CAPACITY) continue;
        if (rc != BREP_OK || fr.psi_2cos.len < 2ULL) {
            return fail(err, "VKernelAlg cyclotomic_cos_minpoly failed (rc=" + std::to_string(rc) + ")");
        }
        BrepVkAlgReal alg_2cos{};
        alg_2cos.poly = fr.psi_2cos;
        count_x64(2ULL);
        uint64_t rc_l = leanqbe_brep_vkalg_bi_add_sub(
            &arena, &fr.cos_lo.num, &fr.cos_lo.num, 0ULL, &alg_2cos.lo.num);
        alg_2cos.lo.den = fr.cos_lo.den;
        uint64_t rc_h = leanqbe_brep_vkalg_bi_add_sub(
            &arena, &fr.cos_hi.num, &fr.cos_hi.num, 0ULL, &alg_2cos.hi.num);
        alg_2cos.hi.den = fr.cos_hi.den;
        if (rc_l == BREP_ERR_CAPACITY || rc_h == BREP_ERR_CAPACITY) continue;
        if (rc_l != BREP_OK || rc_h != BREP_OK) return fail(err, "VKernelAlg bi_add_sub failed");

        count_x64();
        uint64_t rc_r = leanqbe_brep_vkalg_algreal_refine(&arena, &alg_2cos, 20ULL, &scr);
        if (rc_r == BREP_ERR_CAPACITY) continue;
        if (rc_r != BREP_OK) {
            return fail(err, "VKernelAlg algreal_refine failed (rc=" + std::to_string(rc_r) + ")");
        }

        double clo = 0.5 * vkalg_rat_to_double(arena, alg_2cos.lo);
        double chi = 0.5 * vkalg_rat_to_double(arena, alg_2cos.hi);
        double slo = vkalg_rat_to_double(arena, fr.sin_lo);
        double shi = vkalg_rat_to_double(arena, fr.sin_hi);
        if (!std::isfinite(clo) || !std::isfinite(chi) || !std::isfinite(slo) || !std::isfinite(shi)
            || clo > chi + 1e-12 || (chi - clo) > 1e-8) {
            return fail(err, "VKernelAlg refined cyclotomic bracket invalid");
        }
        double cval = std::clamp(0.5 * (clo + chi), -1.0, 1.0);
        double sval = std::sqrt(std::max(0.0, 1.0 - cval * cval));
        if (sval < slo - 1e-8 || sval > shi + 1e-8) {
            return fail(err, "VKernelAlg sin(2pi/n) inconsistent with Sturm-certified bracket");
        }
        double c2_max = std::max(clo * clo, chi * chi);
        double c2_min = (clo <= 0.0 && chi >= 0.0) ? 0.0 : std::min(clo * clo, chi * chi);
        double r_slo = std::max(slo, std::sqrt(std::max(0.0, 1.0 - c2_max)));
        double r_shi = std::min(shi, std::sqrt(std::max(0.0, 1.0 - c2_min)));
        out = {n, fr.psi_2cos.len - 1ULL, clo, chi, r_slo, std::max(r_slo, r_shi), cval, sval};
        return true;
    }
    return fail(err, "VKernelAlg cyclotomic arena exhausted");
}

/* Exact Cayley Z-rotation from verified (cos, sin) pair (ZERO std::cos/sin/tan!). */
inline bool build_cayley_rot_z_from_cs(double c_in, double s_in,
                                       int64_t cx, int64_t cy, int64_t cz,
                                       BrepXformMat3 &mat, std::string &err) {
    if (!std::isfinite(c_in) || !std::isfinite(s_in)) {
        return fail(err, "non-finite (cos, sin)");
    }
    if (std::fabs(c_in - 1.0) < 1e-9 && std::fabs(s_in) < 1e-9) {
        count_x64();
        return (leanqbe_brep_xform_make_cayley_rot_z(0, 1, cx, cy, cz, &mat) == BREP_OK)
             ? true : fail(err, "identity Cayley rot_z failed");
    }
    if (1.0 + c_in <= 1e-9) {
        int64_t tx = 2LL * cx, ty = 2LL * cy;
        if (uabs_i64(tx) > static_cast<uint64_t>(BREP_XFORM_COORD_BOUND)
            || uabs_i64(ty) > static_cast<uint64_t>(BREP_XFORM_COORD_BOUND)) {
            return fail(err, "180-deg polar translation exceeds 2^18 bound");
        }
        mat = {{-1, 0, 0, 0, -1, 0, 0, 0, 1}, 1, tx, ty, 0, 1, 0, 0};
        int64_t ds = 0;
        count_x64();
        return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1)
             ? true : fail(err, "180-deg polar ortho check failed");
    }
    double t = s_in / (1.0 + c_in);
    bool found = false;
    int64_t best_s = INT64_MAX;
    double best_ang = 1e30;
    for (int64_t q = 1; q <= BREP_XFORM_CAYLEY_BOUND; q++) {
        double pf = t * static_cast<double>(q);
        if (std::fabs(pf) > static_cast<double>(BREP_XFORM_CAYLEY_BOUND)) continue;
        int64_t p = static_cast<int64_t>(std::llround(pf));
        if (uabs_i64(p) > static_cast<uint64_t>(BREP_XFORM_CAYLEY_BOUND)) continue;
        uint64_t g = gcd_u64(uabs_i64(p), static_cast<uint64_t>(q));
        int64_t rp = p / static_cast<int64_t>(g), rq = q / static_cast<int64_t>(g);
        int64_t s = rp * rp + rq * rq;
        double cpq = static_cast<double>(rq * rq - rp * rp) / static_cast<double>(s);
        double spq = static_cast<double>(2LL * rp * rq) / static_cast<double>(s);
        double ang = std::hypot(c_in - cpq, s_in - spq);
        if (ang <= 1e-3) {
            if (!found || s < best_s || (s == best_s && ang < best_ang)) {
                BrepXformMat3 cand{};
                count_x64();
                if (leanqbe_brep_xform_make_cayley_rot_z(rp, rq, cx, cy, cz, &cand) == BREP_OK) {
                    found = true; best_s = s; best_ang = ang; mat = cand;
                    if (s <= 512 && ang <= 5e-4) break;
                }
            }
        }
    }
    if (!found || best_ang > 1e-3) {
        return fail(err, "cyclotomic Cayley Z-rotation cannot meet 1e-3 rad tolerance");
    }
    return true;
}

/* Build verified general-axis rotation from verified (cos, sin) via exact principal-axis Cayley conjugation
 * or half-angle algebraic identities (ZERO std::cos/sin/tan!). */
inline bool build_rot_mat_from_cs_axis(const double ax_in[3], const double ctr[3],
                                       double c_in, double s_in, int64_t sd,
                                       BrepXformMat3 &mat, std::string &err) {
    for (int k = 0; k < 3; k++) {
        if (!std::isfinite(ax_in[k]) || !std::isfinite(ctr[k])) {
            return fail(err, "non-finite rotation axis or center");
        }
    }
    double alen = std::sqrt(ax_in[0]*ax_in[0] + ax_in[1]*ax_in[1] + ax_in[2]*ax_in[2]);
    if (!(alen > 1e-12) || !std::isfinite(alen)) return fail(err, "degenerate zero rotation axis");
    const double ax[3] = {ax_in[0] / alen, ax_in[1] / alen, ax_in[2] / alen};

    int64_t cx = 0, cy = 0, cz = 0;
    if (!checked_round_i64(ctr[0], sd, BREP_XFORM_COORD_BOUND, cx, err)
        || !checked_round_i64(ctr[1], sd, BREP_XFORM_COORD_BOUND, cy, err)
        || !checked_round_i64(ctr[2], sd, BREP_XFORM_COORD_BOUND, cz, err)) {
        return false;
    }
    auto finalize_centered_mat = [&](BrepXformMat3 &m_out) -> bool {
        __int128 tx = static_cast<__int128>(m_out.s) * cx
                    - (static_cast<__int128>(m_out.m[0]) * cx + static_cast<__int128>(m_out.m[1]) * cy + static_cast<__int128>(m_out.m[2]) * cz);
        __int128 ty = static_cast<__int128>(m_out.s) * cy
                    - (static_cast<__int128>(m_out.m[3]) * cx + static_cast<__int128>(m_out.m[4]) * cy + static_cast<__int128>(m_out.m[5]) * cz);
        __int128 tz = static_cast<__int128>(m_out.s) * cz
                    - (static_cast<__int128>(m_out.m[6]) * cx + static_cast<__int128>(m_out.m[7]) * cy + static_cast<__int128>(m_out.m[8]) * cz);
        if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND
            || ty < -BREP_XFORM_COORD_BOUND || ty > BREP_XFORM_COORD_BOUND
            || tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND) {
            return fail(err, "polar translation exceeds 2^18 bound");
        }
        m_out.tx = static_cast<int64_t>(tx);
        m_out.ty = static_cast<int64_t>(ty);
        m_out.tz = static_cast<int64_t>(tz);
        int64_t ds = 0;
        count_x64();
        return (leanqbe_brep_xform_check_ortho_mat(&m_out, &ds) == BREP_OK && ds == 1)
             ? true : fail(err, "polar ortho check failed");
    };

    /* Exact principal-axis dispatch (+/-Z, +/-X, +/-Y) via det=+1 cyclic permutation conjugation of Cayley Rz! */
    if (std::fabs(ax[0]) < 1e-9 && std::fabs(ax[1]) < 1e-9 && std::fabs(std::fabs(ax[2]) - 1.0) < 1e-9) {
        double eff_s = (ax[2] > 0.0) ? s_in : -s_in;
        return build_cayley_rot_z_from_cs(c_in, eff_s, cx, cy, cz, mat, err);
    }
    if (std::fabs(std::fabs(ax[0]) - 1.0) < 1e-9 && std::fabs(ax[1]) < 1e-9 && std::fabs(ax[2]) < 1e-9) {
        BrepXformMat3 rz{};
        double eff_s = (ax[0] > 0.0) ? s_in : -s_in;
        if (!build_cayley_rot_z_from_cs(c_in, eff_s, 0, 0, 0, rz, err)) return false;
        /* Rx = P^T * Rz * P: [[s, 0, 0], [0, a, -b], [0, b, a]] where Rz = [[a, -b, 0], [b, a, 0], [0, 0, s]]. */
        mat = {{rz.s, 0, 0, 0, rz.m[0], rz.m[1], 0, rz.m[3], rz.m[4]}, rz.s, 0, 0, 0, 1, 0, 0};
        return finalize_centered_mat(mat);
    }
    if (std::fabs(ax[0]) < 1e-9 && std::fabs(std::fabs(ax[1]) - 1.0) < 1e-9 && std::fabs(ax[2]) < 1e-9) {
        BrepXformMat3 rz{};
        double eff_s = (ax[1] > 0.0) ? s_in : -s_in;
        if (!build_cayley_rot_z_from_cs(c_in, eff_s, 0, 0, 0, rz, err)) return false;
        /* Ry = Q^T * Rz * Q: [[a, 0, b], [0, s, 0], [-b, 0, a]] (maps +Z -> +X for +theta). */
        mat = {{rz.m[0], 0, rz.m[3], 0, rz.s, 0, rz.m[1], 0, rz.m[4]}, rz.s, 0, 0, 0, 1, 0, 0};
        return finalize_centered_mat(mat);
    }

    /* General oblique axis: algebraic half-angle quaternion from (c, s). */
    double qw = 0.0, qsin = 0.0;
    if (1.0 + c_in > 1e-12) {
        qw = std::sqrt(0.5 * (1.0 + c_in));
        qsin = s_in / (2.0 * qw);
    } else {
        qw = 0.0;
        qsin = (s_in >= 0.0) ? 1.0 : -1.0;
    }
    double qx = ax[0] * qsin, qy = ax[1] * qsin, qz = ax[2] * qsin;
    double best_ang = 1e30;
    int64_t bw = 1, bx = 0, by = 0, bz = 0;
    bool found = false;
    for (int sc = 1; sc <= static_cast<int>(BREP_XFORM_QUAT_BOUND); sc++) {
        int64_t iw = static_cast<int64_t>(std::llround(qw * sc));
        int64_t ix = static_cast<int64_t>(std::llround(qx * sc));
        int64_t iy = static_cast<int64_t>(std::llround(qy * sc));
        int64_t iz = static_cast<int64_t>(std::llround(qz * sc));
        if ((iw | ix | iy | iz) == 0) continue;
        gcd_reduce4(iw, ix, iy, iz);
        if (std::max({uabs_i64(iw), uabs_i64(ix), uabs_i64(iy), uabs_i64(iz)})
            > static_cast<uint64_t>(BREP_XFORM_QUAT_BOUND)) continue;
        double nrm = std::sqrt(static_cast<double>(iw)*iw + static_cast<double>(ix)*ix
                             + static_cast<double>(iy)*iy + static_cast<double>(iz)*iz);
        double dp = std::clamp(std::fabs((qw*iw + qx*ix + qy*iy + qz*iz) / nrm), 0.0, 1.0);
        double chord = std::sqrt(std::max(0.0, 1.0 - dp * dp));
        double ang_approx = 2.0 * chord;
        if (ang_approx < best_ang - 1e-12) {
            best_ang = ang_approx; bw = iw; bx = ix; by = iy; bz = iz; found = true;
        }
        if (best_ang < 1e-9) break;
    }
    if (!found || best_ang > 2e-3) {
        return fail(err, "polar axis rotation cannot snap within 2e-3 rad Cayley quaternion tolerance");
    }
    count_x64();
    if (leanqbe_brep_xform_make_cayley_quat(bw, bx, by, bz, &mat) != BREP_OK) {
        return fail(err, "XformProd make_cayley_quat failed");
    }
    return finalize_centered_mat(mat);
}

/* Build full n-fold cyclotomic polar array matrices via VKernelAlg (3 <= n <= 32, ZERO std::cos/sin/tan!). */
inline bool build_cyclotomic_polar_mats(uint64_t n_fold, const double ax[3], const double ctr[3],
                                        int64_t sd, bool skip_first, uint64_t n_copies,
                                        std::vector<BrepXformMat3> &out_mats,
                                        CyclotomicTrig *trig_out, std::string &err) {
    CyclotomicTrig ct{};
    if (!compute_cyclotomic_trig(n_fold, ct, err)) return false;
    if (trig_out) *trig_out = ct;
    out_mats.clear();
    double ck = 1.0, sk = 0.0;
    uint64_t total_steps = skip_first ? (n_copies + 1ULL) : n_copies;
    for (uint64_t k = 0; k < total_steps; k++) {
        if (!(skip_first && k == 0ULL)) {
            BrepXformMat3 mat{};
            if (!build_rot_mat_from_cs_axis(ax, ctr, ck, sk, sd, mat, err)) return false;
            out_mats.push_back(mat);
        }
        double nck = ck * ct.cos_val - sk * ct.sin_val;
        double nsk = sk * ct.cos_val + ck * ct.sin_val;
        double rn = std::hypot(nck, nsk);
        ck = (rn > 1e-12) ? (nck / rn) : 1.0;
        sk = (rn > 1e-12) ? (nsk / rn) : 0.0;
    }
    return !out_mats.empty();
}

/* ============================================================================
 * 5. Verified Chamfer & Minkowski Offset (`MinkowskiProd` + `VKernelPoly`)
 * ============================================================================ */

inline bool materialize_hspaces(const std::vector<BrepMinkPlane> &planes, int64_t sd,
                                StrictPolyShell &out, std::string &err) {
    if (planes.size() < 4 || planes.size() > VKPOLY_MAX_HSPACES) {
        return fail(err, "half-space count outside [4, 64]");
    }
    size_t vcap = 256, fcap = planes.size() + 16, hcap = 1024, fvcap = 256;
    for (int a = 0; a < 6; a++, vcap *= 2, fcap *= 2, hcap *= 2, fvcap *= 2) {
        out.reserve_caps(vcap, fcap, fcap, fcap, hcap);
        std::vector<uint64_t> fv(fvcap), aux(fvcap);
        VkPolyMatWork mw{fv.data(), fvcap, aux.data(), fvcap, {}, {}};
        VkPolyShellBufs ob = out.bufs();
        count_x64();
        uint64_t rc = leanqbe_brep_vk_materialize_hspaces(
            planes.data(), planes.size(), &mw, &ob, &out.hdr);
        if (rc == BREP_OK) {
            out.hdr.scale_den = sd;
            out.shrink_to_hdr();
            return check_shell_wf(out) ? true : fail(err, "materialized shell failed check_shell_wf");
        }
        if (rc != BREP_ERR_CAPACITY) {
            return fail(err, "materialize_hspaces failed (rc=" + std::to_string(rc) + ")");
        }
    }
    return fail(err, "materialize_hspaces capacity exhausted");
}

inline bool shell_extract_convex_hspaces(const StrictPolyShell &sh,
                                         std::vector<BrepMinkPlane> &out_pl,
                                         std::string &err) {
    if (!sh.valid() || sh.hdr.n_shells != 1ULL) {
        return fail(err, "chamfer/offset requires single convex shell");
    }
    out_pl.clear();
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        const VkPolySurf &sf = sh.surfs[static_cast<size_t>(sh.faces[static_cast<size_t>(f)].surf_id)];
        if (sf.kind != VKPOLY_SURF_PLANE) return fail(err, "non-planar face unsupported in chamfer");
        int64_t a = sf.p0, b = sf.p1, c = sf.p2, d = sf.p3;
        if (sf.orient < 0LL) { a = -a; b = -b; c = -c; d = -d; }
        gcd_reduce4(a, b, c, d);
        if (uabs_i64(a) > VKPOLY_HSPACE_N_BOUND || uabs_i64(b) > VKPOLY_HSPACE_N_BOUND
            || uabs_i64(c) > VKPOLY_HSPACE_N_BOUND || uabs_i64(d) > VKPOLY_HSPACE_D_BOUND) {
            return fail(err, "face plane exceeds half-space bound");
        }
        for (uint64_t v = 0; v < sh.hdr.n_verts; v++) {
            const VkPolyVert &vt = sh.verts[static_cast<size_t>(v)];
            if (static_cast<__int128>(a) * vt.x + static_cast<__int128>(b) * vt.y
                + static_cast<__int128>(c) * vt.z + static_cast<__int128>(d) * vt.w > 0) {
                return fail(err, "non-convex chamfer unsupported");
            }
        }
        out_pl.push_back({a, b, c, d});
    }
    return true;
}

struct ChamferEdgeSpec { uint64_t face1, face2; int64_t s1, s2, setback; };

inline bool produce_chamfer_convex(const StrictPolyShell &src,
                                   const std::vector<ChamferEdgeSpec> &edges,
                                   StrictPolyShell &out, std::string &err) {
    std::vector<BrepMinkPlane> base, ch_pl, all_pl;
    if (edges.empty() || !shell_extract_convex_hspaces(src, base, err)) return false;
    for (const auto &e : edges) {
        if (e.face1 >= base.size() || e.face2 >= base.size() || e.face1 == e.face2) {
            return fail(err, "invalid chamfer faces");
        }
        BrepMinkPlane cp{};
        count_x64();
        if (leanqbe_brep_minkp_make_edge_chamfer_plane(
                &base[static_cast<size_t>(e.face1)], &base[static_cast<size_t>(e.face2)],
                e.s1, e.s2, e.setback, &cp) != BREP_OK) {
            return fail(err, "make_edge_chamfer_plane failed");
        }
        ch_pl.push_back(cp);
    }
    std::vector<BrepBsp3DNode> nodes(base.size() + ch_pl.size() + 4);
    BrepBsp3DBuf bsp{nodes.data(), nodes.size(), 0ULL, 0ULL};
    count_x64(2ULL);
    if (leanqbe_brep_minkp_produce_chamfer_bsp(
            base.data(), base.size(), ch_pl.data(), ch_pl.size(), &bsp) != BREP_OK
        || leanqbe_brep_bsp3d_check_tree_wf(bsp.nodes, bsp.count) != BREP_OK) {
        return fail(err, "chamfer BSP failed");
    }
    for (uint64_t i = 0; i < base.size() + ch_pl.size(); i++) {
        all_pl.push_back({bsp.nodes[i].a, bsp.nodes[i].b, bsp.nodes[i].c, bsp.nodes[i].d});
    }
    return materialize_hspaces(all_pl, src.hdr.scale_den, out, err);
}

/* ============================================================================
 * 6. Verified Total Polyhedral Booleans (`VKernelPoly` + `Bsp3D` + `PolyBoolTotal`)
 * ============================================================================ */

inline bool shell_to_bsp(const StrictPolyShell &sh, std::vector<BrepBsp3DNode> &out_nodes,
                         std::string &err) {
    size_t ncap = std::max<size_t>(static_cast<size_t>(sh.hdr.n_faces * 8 + 64), 128);
    size_t pcap = std::max<size_t>(static_cast<size_t>(sh.hdr.n_faces * 32 + 256), 2048);
    size_t scap = std::max<size_t>(static_cast<size_t>(sh.hdr.n_faces * 4 + 64), 256);
    size_t ecap = std::max<size_t>(static_cast<size_t>(sh.hdr.n_verts * 2 + 256), 512);
    VkPolyShellBufs sb = sh.const_bufs();
    for (int a = 0; a < 6; a++, ncap *= 2, pcap *= 2, scap *= 2, ecap *= 2) {
        out_nodes.resize(ncap);
        std::vector<uint64_t> pool(pcap), sn(scap), ss(scap), sl(scap), ev(ecap), er(ecap * 2),
                              eho(64), ehr(64);
        std::vector<VkPolyPt2> ep(ecap);
        std::vector<VkPolyLoop2> el(64);
        std::vector<VkPolyTri2> et(ecap * 2);
        VkPolyEarOut eo{er.data(), er.size(), eho.data(), ehr.data(), 64ULL,
                        et.data(), et.size(), 0ULL, 0LL, 0ULL};
        VkPolyBspWork w{pool.data(), pcap, sn.data(), ss.data(), sl.data(), scap,
                        ep.data(), el.data(), ev.data(), &eo, ecap, 64ULL, {}, {}};
        BrepBsp3DBuf buf{out_nodes.data(), ncap, 0ULL, 0ULL};
        count_x64();
        uint64_t rc = leanqbe_brep_vk_shell_to_bsp(&sh.hdr, &sb, &w, &buf);
        if (rc == BREP_OK) {
            out_nodes.resize(static_cast<size_t>(buf.count));
            count_x64(2ULL);
            return (leanqbe_brep_bsp3d_check_tree_wf(out_nodes.data(), out_nodes.size()) == BREP_OK
                 && leanqbe_brep_vk_bsp_eval_inf(out_nodes.data(), out_nodes.size()) == 0ULL)
                 ? true : fail(err, "Bsp3D post-check failed");
        }
        if (rc != BREP_ERR_CAPACITY) {
            return fail(err, "shell_to_bsp failed (rc=" + std::to_string(rc) + ")");
        }
    }
    return fail(err, "shell_to_bsp capacity exhausted");
}

/* Wave G5: Verified `VkPolyShell + Bsp3D -> BrepPbtArena` promoter via live x86-64
 * `leanqbe_brep_vkcad3d_promote_poly_to_pbt` (replaces unverified C++ limb/BSP/face packing!).
 * Multi-loop holed faces are first decomposed via verified `earclip_face_2d` into single-loop
 * triangular faces so every face obeys the `first_loop` precondition. */
inline bool promote_shell_to_pbt(const StrictPolyShell &sh,
                                 const std::vector<BrepBsp3DNode> &bsp, uint64_t solid_id,
                                 BrepPbtCtx &ctx, std::vector<BrepPbtHomPlane> &planes,
                                 std::vector<BrepPbtBspNode> &pbt_nodes,
                                 std::vector<BrepPbtPoly> &pbt_polys) {
    if (!sh.valid() || bsp.empty() || bsp.size() > BREP_VKCAD3D_MAX_POLY || solid_id > 1ULL) {
        return false;
    }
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

    std::vector<BrepVkcad3dPolyVert> c_verts(static_cast<size_t>(sh.hdr.n_verts));
    std::vector<BrepVkcad3dPolySurf> c_surfs(static_cast<size_t>(sh.hdr.n_surfs));
    std::vector<BrepVkcad3dBspNode>  c_bsp(bsp.size());
    std::memcpy(c_verts.data(), sh.verts.data(), c_verts.size() * sizeof(BrepVkcad3dPolyVert));
    std::memcpy(c_surfs.data(), sh.surfs.data(), c_surfs.size() * sizeof(BrepVkcad3dPolySurf));
    std::memcpy(c_bsp.data(), bsp.data(), c_bsp.size() * sizeof(BrepVkcad3dBspNode));

    bool all_single_loop = true;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        if (sh.faces[static_cast<size_t>(f)].n_loops != 1ULL) { all_single_loop = false; break; }
    }

    std::vector<BrepVkcad3dPolyFace> c_faces;
    std::vector<BrepVkcad3dPolyLoop> c_loops;
    std::vector<BrepVkcad3dPolyHe>   c_hes;
    std::vector<uint64_t>            orig_face_ids;
    if (all_single_loop) {
        c_faces.resize(static_cast<size_t>(sh.hdr.n_faces));
        c_loops.resize(static_cast<size_t>(sh.hdr.n_loops));
        c_hes.resize(static_cast<size_t>(sh.hdr.n_hes));
        std::memcpy(c_faces.data(), sh.faces.data(), c_faces.size() * sizeof(BrepVkcad3dPolyFace));
        std::memcpy(c_loops.data(), sh.loops.data(), c_loops.size() * sizeof(BrepVkcad3dPolyLoop));
        std::memcpy(c_hes.data(), sh.hes.data(), c_hes.size() * sizeof(BrepVkcad3dPolyHe));
    } else {
        for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
            const VkPolyFace &fc = sh.faces[static_cast<size_t>(f)];
            if (fc.n_loops == 1ULL) {
                const VkPolyLoop &lp = sh.loops[static_cast<size_t>(fc.first_loop)];
                uint64_t nf = c_faces.size(), nl = c_loops.size(), fhe = c_hes.size();
                uint64_t cur = lp.first_he;
                for (uint64_t k = 0; k < lp.n_hes; k++, cur = sh.hes[static_cast<size_t>(cur)].next) {
                    const VkPolyHe &oh = sh.hes[static_cast<size_t>(cur)];
                    uint64_t nxt = fhe + ((k + 1ULL < lp.n_hes) ? (k + 1ULL) : 0ULL);
                    uint64_t prv = fhe + ((k == 0ULL) ? (lp.n_hes - 1ULL) : (k - 1ULL));
                    c_hes.push_back({oh.v0, oh.v1, 0ULL, nxt, prv, nl});
                }
                c_loops.push_back({nf, fhe, lp.n_hes, 0ULL});
                c_faces.push_back({fc.surf_id, nl, 1ULL, fc.topo_tag});
                orig_face_ids.push_back(f);
            } else {
                const VkPolySurf &sf = sh.surfs[static_cast<size_t>(fc.surf_id)];
                int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2;
                if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
                uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
                std::vector<VkPolyPt2> pts2;
                std::vector<VkPolyLoop2> lps2;
                std::vector<uint64_t> vmap;
                for (uint64_t lk = 0; lk < fc.n_loops; lk++) {
                    const VkPolyLoop &lp = sh.loops[static_cast<size_t>(fc.first_loop + lk)];
                    lps2.push_back({pts2.size(), lp.n_hes});
                    uint64_t cur = lp.first_he;
                    for (uint64_t k = 0; k < lp.n_hes; k++, cur = sh.hes[static_cast<size_t>(cur)].next) {
                        int64_t u = 0, vv = 0;
                        proj_uv_i64(sh.verts[static_cast<size_t>(sh.hes[static_cast<size_t>(cur)].v0)], proj, u, vv);
                        pts2.push_back({u, vv});
                        vmap.push_back(sh.hes[static_cast<size_t>(cur)].v0);
                    }
                }
                std::vector<VkPolyTri2> tris;
                int64_t a2 = 0;
                if (!earclip_face_2d(pts2, lps2, tris, a2)) return false;
                for (const auto &t : tris) {
                    uint64_t nf = c_faces.size(), nl = c_loops.size(), fhe = c_hes.size();
                    uint64_t v0 = vmap[static_cast<size_t>(t.i0)];
                    uint64_t v1 = vmap[static_cast<size_t>(t.i1)];
                    uint64_t v2 = vmap[static_cast<size_t>(t.i2)];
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

    BrepVkcad3dPolyHdr chdr{c_verts.size(), c_surfs.size(), c_faces.size(), c_loops.size(),
                            c_hes.size(), sh.hdr.scale_den, sh.hdr.n_shells, sh.hdr.flags};
    BrepVkcad3dPolyBufs cbufs{c_verts.data(), c_verts.size(), c_surfs.data(), c_surfs.size(),
                              c_faces.data(), c_faces.size(), c_loops.data(), c_loops.size(),
                              c_hes.data(), c_hes.size()};
    BrepVkcad3dPromoteIn inp{&chdr, &cbufs, c_bsp.data(), c_bsp.size(), solid_id, 0ULL};

    const uint64_t init_vlen = ctx.v_len;
    const uint64_t init_plen = planes.size();
    const uint64_t pl_cap = init_plen + c_bsp.size() + c_faces.size() + 16ULL;
    std::vector<BrepVkcad3dPbtHomPt>   c_pverts(static_cast<size_t>(ctx.v_cap));
    if (init_vlen > 0ULL) {
        std::memcpy(c_pverts.data(), ctx.verts, static_cast<size_t>(init_vlen) * sizeof(BrepVkcad3dPbtHomPt));
    }
    std::vector<BrepVkcad3dPbtPlane>   c_planes(static_cast<size_t>(pl_cap));
    if (init_plen > 0ULL) {
        std::memcpy(c_planes.data(), planes.data(), static_cast<size_t>(init_plen) * sizeof(BrepVkcad3dPbtPlane));
    }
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
                    static_cast<size_t>(cpctx.v_len - init_vlen) * sizeof(BrepPbtHomPt));
    }
    ctx.v_len = cpctx.v_len;
    planes.resize(static_cast<size_t>(out.n_planes));
    if (out.n_planes > 0ULL) {
        std::memcpy(planes.data(), c_planes.data(), static_cast<size_t>(out.n_planes) * sizeof(BrepPbtHomPlane));
    }
    pbt_nodes.resize(c_pnodes.size());
    std::memcpy(pbt_nodes.data(), c_pnodes.data(), c_pnodes.size() * sizeof(BrepPbtBspNode));
    pbt_polys.resize(static_cast<size_t>(out.n_polys));
    if (out.n_polys > 0ULL) {
        std::memcpy(pbt_polys.data(), c_ppolys.data(), static_cast<size_t>(out.n_polys) * sizeof(BrepPbtPoly));
    }
    if (!all_single_loop) {
        for (size_t i = 0; i < pbt_polys.size() && i < orig_face_ids.size(); i++) {
            pbt_polys[i].face_id = orig_face_ids[i];
        }
    }
    return true;
}

inline bool extract_shell_component(const StrictPolyShell &src, uint64_t comp_id,
                                    StrictPolyShell &out, std::string &err) {
    if (src.hdr.n_shells <= 1ULL) { out = src; return true; }
    std::vector<uint64_t> vm(static_cast<size_t>(src.hdr.n_verts), UINT64_MAX);
    std::vector<uint64_t> hm(static_cast<size_t>(src.hdr.n_hes), UINT64_MAX);
    out = {};
    for (uint64_t f = 0; f < src.hdr.n_faces; f++) {
        const VkPolyFace &fc = src.faces[static_cast<size_t>(f)];
        if (src.surfs[static_cast<size_t>(fc.surf_id)].tag0 != comp_id) continue;
        uint64_t nf = out.faces.size(), flp = out.loops.size();
        VkPolySurf sf = src.surfs[static_cast<size_t>(fc.surf_id)];
        sf.tag0 = 0ULL;
        out.surfs.push_back(sf);
        for (uint64_t lk = 0; lk < fc.n_loops; lk++) {
            const VkPolyLoop &slp = src.loops[static_cast<size_t>(fc.first_loop + lk)];
            uint64_t lid = out.loops.size(), fhe = out.hes.size(), cur = slp.first_he;
            for (uint64_t hk = 0; hk < slp.n_hes; hk++, cur = src.hes[static_cast<size_t>(cur)].next) {
                const VkPolyHe &she = src.hes[static_cast<size_t>(cur)];
                hm[static_cast<size_t>(cur)] = out.hes.size();
                uint64_t v0 = she.v0, v1 = she.v1;
                if (vm[static_cast<size_t>(v0)] == UINT64_MAX) {
                    vm[static_cast<size_t>(v0)] = out.verts.size();
                    out.verts.push_back(src.verts[static_cast<size_t>(v0)]);
                }
                if (vm[static_cast<size_t>(v1)] == UINT64_MAX) {
                    vm[static_cast<size_t>(v1)] = out.verts.size();
                    out.verts.push_back(src.verts[static_cast<size_t>(v1)]);
                }
                out.hes.push_back({vm[static_cast<size_t>(v0)], vm[static_cast<size_t>(v1)],
                                   she.twin, she.next, she.prev, lid});
            }
            out.loops.push_back({nf, fhe, slp.n_hes, slp.is_hole});
        }
        out.faces.push_back({nf, flp, fc.n_loops, fc.topo_tag});
    }
    for (auto &he : out.hes) {
        if (hm[static_cast<size_t>(he.twin)] == UINT64_MAX
            || hm[static_cast<size_t>(he.next)] == UINT64_MAX
            || hm[static_cast<size_t>(he.prev)] == UINT64_MAX) {
            return fail(err, "broken component HE");
        }
        he.twin = hm[static_cast<size_t>(he.twin)];
        he.next = hm[static_cast<size_t>(he.next)];
        he.prev = hm[static_cast<size_t>(he.prev)];
    }
    out.hdr = {out.verts.size(), out.surfs.size(), out.faces.size(),
               out.loops.size(), out.hes.size(), src.hdr.scale_den, 1ULL, 0ULL};
    return check_shell_wf(out) ? true : fail(err, "component failed check_shell_wf");
}

inline bool split_shell_components(const StrictPolyShell &sh,
                                   std::vector<StrictPolyShell> &out, std::string &err) {
    if (sh.hdr.n_shells <= 1ULL) { out.push_back(sh); return true; }
    for (uint64_t c = 0; c < sh.hdr.n_shells; c++) {
        StrictPolyShell comp;
        if (!extract_shell_component(sh, c, comp, err)) return false;
        out.push_back(std::move(comp));
    }
    return true;
}

inline bool shells_aabb_disjoint(const StrictPolyShell &a, const StrictPolyShell &b) {
    struct Rat { int64_t num; int64_t den; };
    auto r_lt = [](Rat x, Rat y) {
        return static_cast<__int128>(x.num) * y.den < static_cast<__int128>(y.num) * x.den;
    };
    auto get_box = [&](const StrictPolyShell &sh, Rat lo[3], Rat hi[3]) {
        const int64_t v0[3] = {sh.verts[0].x, sh.verts[0].y, sh.verts[0].z};
        int64_t d0 = sh.verts[0].w * sh.hdr.scale_den;
        for (int k = 0; k < 3; k++) lo[k] = hi[k] = {v0[k], d0};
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
    get_box(a, alo, ahi);
    get_box(b, blo, bhi);
    for (int k = 0; k < 3; k++) {
        if (r_lt(ahi[k], blo[k]) || r_lt(bhi[k], alo[k])) return true;
    }
    return false;
}

inline bool merge_disjoint_shells(const StrictPolyShell &a_in, const StrictPolyShell &b_in,
                                  StrictPolyShell &out, std::string &err) {
    uint64_t tsd = lcm_u64_capped(static_cast<uint64_t>(a_in.hdr.scale_den),
                                  static_cast<uint64_t>(b_in.hdr.scale_den), VKPOLY_COORD_BOUND);
    if (!tsd) return fail(err, "disjoint merge scale_den LCM exceeds 2^18");
    StrictPolyShell a, b;
    if (!rescale_shell_sd_hom(a_in, static_cast<int64_t>(tsd), a, err)
        || !rescale_shell_sd_hom(b_in, static_cast<int64_t>(tsd), b, err)) {
        return false;
    }
    out = a;
    if (out.hdr.n_shells == 1ULL) for (auto &s : out.surfs) s.tag0 = 0ULL;
    const uint64_t vo = a.hdr.n_verts, so = a.hdr.n_surfs, fo = a.hdr.n_faces;
    const uint64_t lo = a.hdr.n_loops, ho = a.hdr.n_hes, sho = a.hdr.n_shells;
    out.verts.insert(out.verts.end(), b.verts.begin(), b.verts.end());
    for (auto s : b.surfs) {
        s.tag0 = (b.hdr.n_shells == 1ULL ? 0ULL : s.tag0) + sho;
        out.surfs.push_back(s);
    }
    for (auto f : b.faces) { f.surf_id += so; f.first_loop += lo; out.faces.push_back(f); }
    for (auto l : b.loops) { l.face_id += fo; l.first_he += ho; out.loops.push_back(l); }
    for (auto h : b.hes) {
        h.v0 += vo; h.v1 += vo; h.twin += ho; h.next += ho; h.prev += ho; h.loop_id += lo;
        out.hes.push_back(h);
    }
    out.hdr = {out.verts.size(), out.surfs.size(), out.faces.size(), out.loops.size(),
               out.hes.size(), static_cast<int64_t>(tsd), sho + b.hdr.n_shells, 1ULL};
    return check_shell_wf(out) ? true : fail(err, "merged disjoint shell failed check_shell_wf");
}

enum class BoolStatus { Ok, Empty, Error };

inline bool harmonize_pair_w1(const StrictPolyShell &a_in, const StrictPolyShell &b_in,
                              StrictPolyShell &shA, StrictPolyShell &shB, std::string &err) {
    int64_t sdA = compute_w1_scale_den(a_in), sdB = compute_w1_scale_den(b_in);
    uint64_t csd = (sdA && sdB)
        ? lcm_u64_capped(static_cast<uint64_t>(sdA), static_cast<uint64_t>(sdB), VKPOLY_COORD_BOUND)
        : 0ULL;
    if (!csd) return fail(err, "Boolean operand grid LCM exceeds 2^18");
    return rescale_shell_to_w1(a_in, static_cast<int64_t>(csd), shA, err)
        && rescale_shell_to_w1(b_in, static_cast<int64_t>(csd), shB, err);
}

inline BoolStatus poly_boolean_single_grid(const StrictPolyShell &shA,
                                           const StrictPolyShell &shB, uint64_t op,
                                           StrictPolyShell &out, std::string &err) {
    if (shells_aabb_disjoint(shA, shB)) {
        if (op == BREP_BSP3D_OP_UNION) {
            return merge_disjoint_shells(shA, shB, out, err) ? BoolStatus::Ok : BoolStatus::Error;
        }
        if (op == BREP_BSP3D_OP_DIFF) { out = shA; return BoolStatus::Ok; }
        err = "Boolean intersection is empty";
        return BoolStatus::Empty;
    }
    const uint64_t csd = static_cast<uint64_t>(shA.hdr.scale_den);
    std::vector<BrepBsp3DNode> bspA, bspB;
    if (!shell_to_bsp(shA, bspA, err) || !shell_to_bsp(shB, bspB, err)) return BoolStatus::Error;

    size_t lcap = 262144, vcap = 4096, ecap = 512, wcap = 1024, ocap = 1024;
    for (int att = 0; att < 6; att++, lcap *= 2, vcap *= 2, ecap *= 2, wcap *= 2, ocap *= 2) {
        std::vector<uint64_t> limbs(lcap);
        std::vector<BrepPbtHomPt> verts(vcap);
        std::vector<BrepPbtNum> ebuf(ecap);
        std::vector<BrepPbtWorkItem> work(wcap);
        std::vector<BrepPbtPoly> opolys(ocap), facesA, facesB;
        std::vector<BrepPbtHomPlane> all_pl;
        std::vector<BrepPbtBspNode> pbtA, pbtB;
        BrepPbtPoly ptmp[3]{};
        BrepPbtNum ntmp[8]{};
        BrepPbtArena arena{limbs.data(), 0ULL, lcap, ntmp};
        BrepPbtCtx ctx{&arena, verts.data(), 0ULL, vcap, ebuf.data(), ecap, ptmp, 0ULL};
        if (!promote_shell_to_pbt(shA, bspA, 0ULL, ctx, all_pl, pbtA, facesA)
            || !promote_shell_to_pbt(shB, bspB, 1ULL, ctx, all_pl, pbtB, facesB)) {
            continue;
        }
        count_x64(2ULL);
        if (leanqbe_brep_pbt_check_bsp_wf(pbtA.data(), pbtA.size(), all_pl.data(), all_pl.size()) != BREP_OK
            || leanqbe_brep_pbt_check_bsp_wf(pbtB.data(), pbtB.size(), all_pl.data(), all_pl.size()) != BREP_OK) {
            err = "PolyBoolTotal check_bsp_wf failed";
            return BoolStatus::Error;
        }
        BrepPbtBspView viewA{pbtA.data(), pbtA.size(), all_pl.data(), all_pl.size(), work.data(), wcap};
        BrepPbtBspView viewB{pbtB.data(), pbtB.size(), all_pl.data(), all_pl.size(), work.data(), wcap};
        BrepPbtPolyBuf obuf{opolys.data(), ocap, 0ULL, 0ULL};
        uint64_t frc = BREP_OK;
        for (const auto &fa : facesA) {
            count_x64();
            frc = leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewB, &fa, op, &obuf);
            if (frc != BREP_OK) break;
        }
        if (frc == BREP_OK) {
            for (const auto &fb : facesB) {
                count_x64();
                frc = leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewA, &fb, op, &obuf);
                if (frc != BREP_OK) break;
            }
        }
        if (frc == BREP_ERR_CAPACITY) continue;
        if (frc != BREP_OK) {
            err = "PolyBoolTotal filter failed (rc=" + std::to_string(frc) + ")";
            return BoolStatus::Error;
        }
        if (!obuf.count) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }

        VkPolyPbtIn pin{arena.limbs, arena.len, ctx.verts, ctx.v_len,
                        all_pl.data(), all_pl.size(), obuf.polys, obuf.count};
        size_t sv = std::max<size_t>(static_cast<size_t>(ctx.v_len + 64), 512);
        size_t sf = std::max<size_t>(static_cast<size_t>(obuf.count + 32), 256);
        size_t shc = std::max<size_t>(static_cast<size_t>(obuf.count * 8 + 128), 2048);
        size_t fvc = 512;
        uint64_t prc = BREP_ERR_CAPACITY;
        for (int pa = 0; pa < 6; pa++, sv *= 2, sf *= 2, shc *= 2, fvc *= 2) {
            out.reserve_caps(sv, sf, sf, sf, shc);
            std::vector<uint64_t> fv(fvc), aux(fvc);
            VkPolyMatWork mw{fv.data(), fvc, aux.data(), fvc, {}, {}};
            VkPolyShellBufs sb = out.bufs();
            count_x64();
            prc = leanqbe_brep_vk_pbt_polys_to_shell(&pin, &mw, &sb, &out.hdr);
            if (prc == BREP_OK) break;
            if (prc != BREP_ERR_CAPACITY) {
                err = "pbt_polys_to_shell failed (rc=" + std::to_string(prc) + ")";
                return BoolStatus::Error;
            }
        }
        if (prc != BREP_OK) { err = "pbt_polys_to_shell capacity exhausted"; return BoolStatus::Error; }
        out.hdr.scale_den = static_cast<int64_t>(csd);
        out.shrink_to_hdr();
        std::vector<BrepPbtCellHe> ches(static_cast<size_t>(out.hdr.n_hes));
        for (uint64_t h = 0; h < out.hdr.n_hes; h++) {
            const VkPolyHe &he = out.hes[static_cast<size_t>(h)];
            ches[static_cast<size_t>(h)] = {
                out.loops[static_cast<size_t>(he.loop_id)].face_id,
                he.v0, he.v1, he.twin, he.next, he.prev, 0ULL, 0ULL
            };
        }
        std::vector<uint64_t> fsh(static_cast<size_t>(out.hdr.n_faces), 0ULL);
        std::vector<uint64_t> q(static_cast<size_t>(out.hdr.n_faces + 8), 0ULL);
        uint64_t nsh = 0ULL;
        count_x64();
        if (leanqbe_brep_pbt_extract_cellular_shells(
                ches.data(), ches.size(), out.hdr.n_faces, fsh.data(), q.data(), &nsh) != BREP_OK
            || nsh == 0ULL) {
            err = "PolyBoolTotal extract_cellular_shells failed";
            return BoolStatus::Error;
        }
        out.hdr.n_shells = nsh;
        out.hdr.flags = (nsh > 1ULL) ? 1ULL : 0ULL;
        if (nsh > 1ULL) {
            for (uint64_t f = 0; f < out.hdr.n_faces; f++) {
                out.surfs[static_cast<size_t>(out.faces[static_cast<size_t>(f)].surf_id)].tag0 =
                    fsh[static_cast<size_t>(f)];
            }
        }
        if (!check_shell_wf(out)) { err = "Boolean output failed check_shell_wf"; return BoolStatus::Error; }
        return BoolStatus::Ok;
    }
    err = "PolyBoolTotal arena exhausted";
    return BoolStatus::Error;
}

inline bool poly_boolean_op(const StrictPolyShell &a_in, const StrictPolyShell &b_in,
                            uint64_t op, StrictPolyShell &out, std::string &err) {
    if (!a_in.valid() || !b_in.valid()) return fail(err, "invalid poly Boolean operand");
    if (op == BREP_BSP3D_OP_UNION && shells_aabb_disjoint(a_in, b_in)) {
        return merge_disjoint_shells(a_in, b_in, out, err);
    }
    if (a_in.hdr.n_shells == 1ULL && b_in.hdr.n_shells == 1ULL) {
        StrictPolyShell shA, shB;
        if (!harmonize_pair_w1(a_in, b_in, shA, shB, err)) return false;
        return poly_boolean_single_grid(shA, shB, op, out, err) == BoolStatus::Ok;
    }
    std::vector<StrictPolyShell> compsA, compsB;
    if (!split_shell_components(a_in, compsA, err) || !split_shell_components(b_in, compsB, err)) {
        return false;
    }
    std::vector<StrictPolyShell> result;
    if (op == BREP_BSP3D_OP_UNION) {
        result = std::move(compsA);
        for (auto &bc : compsB) {
            StrictPolyShell cur = std::move(bc);
            std::vector<StrictPolyShell> next_r;
            for (auto &ac : result) {
                if (shells_aabb_disjoint(ac, cur)) { next_r.push_back(std::move(ac)); continue; }
                StrictPolyShell hA, hB, merged;
                if (!harmonize_pair_w1(ac, cur, hA, hB, err)) return false;
                if (poly_boolean_single_grid(hA, hB, BREP_BSP3D_OP_UNION, merged, err) != BoolStatus::Ok) {
                    return false;
                }
                /* Accept merged result whenever components actually merged (including cavity-forming
                 * unions where n_shells >= 2 with an enclosed void, detected via negative-volume void shell
                 * or changed face count vs disjoint sum). */
                bool actually_merged = (merged.hdr.n_shells == 1ULL)
                    || (merged.hdr.n_faces != hA.hdr.n_faces + hB.hdr.n_faces);
                if (actually_merged) {
                    if (merged.hdr.n_shells == 1ULL) {
                        cur = std::move(merged);
                    } else {
                        /* P2-B: Multi-shell merged result (e.g. cavity): split into components and pick
                         * the positive-volume outer shell as cur rather than assuming mcomps[0]! */
                        std::vector<StrictPolyShell> mcomps;
                        if (!split_shell_components(merged, mcomps, err) || mcomps.empty()) return false;
                        size_t outer_idx = 0;
                        double best_vol = -1e300;
                        for (size_t mi = 0; mi < mcomps.size(); mi++) {
                            double mv = poly_shell_signed_volume(mcomps[mi]);
                            if (mv > best_vol) { best_vol = mv; outer_idx = mi; }
                        }
                        cur = std::move(mcomps[outer_idx]);
                        for (size_t mi = 0; mi < mcomps.size(); mi++) {
                            if (mi != outer_idx) next_r.push_back(std::move(mcomps[mi]));
                        }
                    }
                } else {
                    next_r.push_back(std::move(ac));
                }
            }
            next_r.push_back(std::move(cur));
            result = std::move(next_r);
        }
    } else if (op == BREP_BSP3D_OP_DIFF) {
        result = std::move(compsA);
        for (const auto &bc : compsB) {
            std::vector<StrictPolyShell> next_r;
            for (auto &ac : result) {
                if (shells_aabb_disjoint(ac, bc)) { next_r.push_back(std::move(ac)); continue; }
                StrictPolyShell hA, hB, nxt;
                std::string derr;
                if (!harmonize_pair_w1(ac, bc, hA, hB, err)) return false;
                BoolStatus st = poly_boolean_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, nxt, derr);
                if (st == BoolStatus::Error) return fail(err, derr);
                if (st == BoolStatus::Ok && !split_shell_components(nxt, next_r, err)) return false;
            }
            result = std::move(next_r);
        }
    } else {
        for (const auto &ac : compsA) {
            for (const auto &bc : compsB) {
                if (shells_aabb_disjoint(ac, bc)) continue;
                StrictPolyShell hA, hB, nxt;
                std::string derr;
                if (!harmonize_pair_w1(ac, bc, hA, hB, err)) return false;
                BoolStatus st = poly_boolean_single_grid(hA, hB, BREP_BSP3D_OP_INTER, nxt, derr);
                if (st == BoolStatus::Error) return fail(err, derr);
                if (st == BoolStatus::Ok && !split_shell_components(nxt, result, err)) return false;
            }
        }
    }
    if (result.empty()) return fail(err, "Boolean produced empty solid");
    out = std::move(result[0]);
    for (size_t i = 1; i < result.size(); i++) {
        StrictPolyShell nxt;
        if (!merge_disjoint_shells(out, result[i], nxt, err)) return false;
        out = std::move(nxt);
    }
    return true;
}

/* ============================================================================
 * 7. Verified Polyhedral STEP v2 Export (`StepExport` + `StepVerify --strict`)
 * ============================================================================ */

inline bool export_poly_step_bytes(const StrictPolyShell &sh, uint64_t step_flags,
                                   std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!check_shell_wf(sh)) return fail(err, "cannot export invalid poly shell");
    const size_t nv = static_cast<size_t>(sh.hdr.n_verts);
    const size_t nf = static_cast<size_t>(sh.hdr.n_faces);
    const size_t nl = static_cast<size_t>(sh.hdr.n_loops);
    const size_t nh = static_cast<size_t>(sh.hdr.n_hes);
    const size_t ne = nh / 2 + 1;
    std::vector<BrepStepVert> sv(nv);
    std::vector<BrepStepEdge> se(ne);
    std::vector<BrepStepHe>   she(nh);
    std::vector<BrepStepLoop> slp(nl);
    std::vector<BrepStepFace> sfa(nf);
    std::vector<uint64_t>     hmap(nh);
    VkPolyStepPackBufs sb{sv.data(), nv, se.data(), ne, she.data(), nh,
                          slp.data(), nl, sfa.data(), nf, hmap.data(), nh};
    VkPolyShellBufs shb = sh.const_bufs();
    BrepStepDesc desc{};
    count_x64(4ULL);
    if (leanqbe_brep_vk_pack_step_export_v2(&sh.hdr, &shb, &sb, step_flags, &desc) != BREP_OK
        || leanqbe_brep_step_validate_verts_edges(&desc) != BREP_OK
        || leanqbe_brep_step_validate_topo(&desc) != BREP_OK
        || leanqbe_brep_step_validate_loops(&desc) != BREP_OK) {
        return fail(err, "StepExport v2 pack/validate failed");
    }
    size_t cap = std::max<size_t>(nh * 256 + 16384, 65536);
    uint64_t out_len = 0ULL;
    for (int a = 0; a < 8; a++, cap *= 2, out_len = 0ULL) {
        out_bytes.resize(cap);
        count_x64();
        uint64_t rc = leanqbe_brep_step_export_canonical(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_OK && out_len > 100ULL && out_len <= cap) {
            out_bytes.resize(static_cast<size_t>(out_len));
            break;
        }
        if (rc != BREP_ERR_CAPACITY && rc != BREP_STEP_OVF) {
            return fail(err, "StepExport v2 export_canonical failed");
        }
    }
    if (!out_len) return fail(err, "StepExport v2 buffer exhausted");
    uint64_t v_err = 999ULL;
    return verify_step_bytes_strict(out_bytes.data(), out_bytes.size(), v_err, err);
}

inline bool export_poly_step_file(const StrictPolyShell &sh,
                                  const std::filesystem::path &path,
                                  uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_poly_step_bytes(sh, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

} // namespace slvs_vkstrict

#include "vkernel_strict_hlr_fillet.hpp"

#endif /* SOLVESPACE_VKERNEL_STRICT_CORE_HPP */
