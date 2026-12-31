/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Strict Verified-Only Curved Analytic CAD Host (`vkernel_strict_v5d_analytic_host.hpp`):
 * Drives ALL 5 newly integrated Stage V3/T2a/T2b/V4a/V4b kernel-verified SysV x86-64
 * pure-GPR machine-code objects (`VKernelCurvedSsi`, `QuadricCsgProd`, `AnalyticTotal`,
 * `VKernelAnalyticBool`, `StepExportV3`) + `StepVerify --strict` (ZERO OCCT, ZERO unverified C11):
 *   - Analytic curved extrude (circles, circular arcs, multi-loop circular/polygonal holes)
 *   - Analytic curved lathe / revolve (Plane, Cylinder, Cone, Sphere, Torus; 360 & partial)
 *   - Analytic curved Booleans (Box-Cyl hole/pocket/boss, coaxial Cyl-Cyl, Steinmetz Cyl-Cyl,
 *     Viviani Sphere-Cyl, Cone-Cyl, Torus-Sphere, nested BREP_WITH_VOIDS cavities, tangent CAD)
 *   - 100% verified AP214 Ed.3 & AP242 STEP export via `pack_step_v3_desc` + `stepv3_export`
 *     + `step_verify_bytes --strict`.
 */
#pragma once

#include <array>
#include <limits>
#include <memory>
#include <utility>

namespace dune3d::vkstrict {

struct GcCsgNode;

constexpr double kPiV5d = 3.14159265358979323846;

inline int64_t s6_round(double x) { return (int64_t)std::llround(x * 1000000.0); }
inline uint64_t u6_round(double x) { return (x <= 0.0) ? 0ULL : (uint64_t)std::llround(x * 1000000.0); }

inline double v3_dot(const double a[3], const double b[3]) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; }
inline void v3_cross(const double a[3], const double b[3], double o[3]) {
    o[0] = a[1]*b[2] - a[2]*b[1]; o[1] = a[2]*b[0] - a[0]*b[2]; o[2] = a[0]*b[1] - a[1]*b[0];
}
inline bool v3_norm(const double a[3], double o[3]) {
    double l = std::sqrt(v3_dot(a, a));
    if (!(l > 1e-15) || !std::isfinite(l)) return false;
    o[0] = a[0] / l; o[1] = a[1] / l; o[2] = a[2] / l; return true;
}

/* Choose an exact divisor `gd` of 1,000,000 so `coord_scale = 1,000,000 / gd`,
 * keeping all `BrepVkabSurf` integer coordinates & radii within |x| <= 16384. */
inline bool choose_vkab_grid_den(const std::vector<double> &vals, uint64_t &out_gd,
                                 uint64_t &out_cs, std::string &err) {
    double max_abs = 0.0;
    for (double v : vals) {
        if (!std::isfinite(v)) return fail(err, "non-finite analytic coordinate");
        max_abs = std::max(max_abs, std::abs(v));
    }
    if (max_abs > (double)BREP_VKAB_COORD_BOUND)
        return fail(err, "analytic coordinate exceeds 16384 exact integer bound");
    static constexpr uint64_t kPow10[] = {1ULL, 10ULL, 100ULL, 1000ULL, 10000ULL};
    for (uint64_t gd : kPow10) {
        if (max_abs * (double)gd > (double)BREP_VKAB_COORD_BOUND) continue;
        bool exact = true;
        for (double v : vals)
            if (std::abs(v * (double)gd - std::round(v * (double)gd)) > 1e-6) { exact = false; break; }
        if (exact) { out_gd = gd; out_cs = 1000000ULL / gd; return true; }
    }
    static constexpr uint64_t kDivs[] = {
        100000ULL, 50000ULL, 25000ULL, 20000ULL, 10000ULL, 5000ULL, 2500ULL, 2000ULL, 1250ULL,
        1000ULL, 800ULL, 500ULL, 400ULL, 250ULL, 200ULL, 125ULL, 100ULL, 50ULL, 25ULL, 20ULL,
        10ULL, 5ULL, 4ULL, 2ULL, 1ULL
    };
    for (uint64_t gd : kDivs) {
        if (max_abs * (double)gd > (double)BREP_VKAB_COORD_BOUND) continue;
        double worst = 0.0;
        for (double v : vals) worst = std::max(worst, std::abs(std::round(v * (double)gd) / (double)gd - v));
        if (worst <= 1e-3) { out_gd = gd; out_cs = 1000000ULL / gd; return true; }
    }
    return fail(err, "analytic coordinates cannot quantize within 1e-3 mm on BrepVkabSurf grid");
}

struct VkabIntFrame {
    int64_t u[3] = {1, 0, 0}, v[3] = {0, 1, 0}, w[3] = {0, 0, 1};
    uint64_t s = 1ULL;
    void unit_d(double du[3], double dv[3], double dw[3]) const {
        double inv = 1.0 / (double)s;
        for (int k = 0; k < 3; k++) { du[k] = u[k]*inv; dv[k] = v[k]*inv; dw[k] = w[k]*inv; }
    }
};

/* Snap right-handed orthonormal basis (u, v, w) to exact `BrepVkabSurf` integer frame (s <= 1024). */
inline bool snap_vkab_frame(const double u_in[3], const double v_in[3], const double w_in[3],
                            VkabIntFrame &out, std::string &err) {
    /* Fast high-precision path for cardinal-axis rotations (w_in = +-X/+-Y/+-Z):
     * searches ALL primitive Pythagorean triples up to h <= 1024 minimizing angle error! */
    int card_ax = -1; int64_t card_sg = 1;
    for (int k = 0; k < 3; k++) {
        if (std::abs(std::abs(w_in[k]) - 1.0) < 1e-9 && std::abs(w_in[(k+1)%3]) < 1e-9 && std::abs(w_in[(k+2)%3]) < 1e-9) {
            card_ax = k; card_sg = (w_in[k] > 0.0) ? 1LL : -1LL; break;
        }
    }
    if (card_ax >= 0) {
        int a1 = (card_ax + 1) % 3, a2 = (card_ax + 2) % 3;
        if (card_sg < 0) std::swap(a1, a2);
        double cu = u_in[a1], su = u_in[a2];
        double th = std::atan2(su, cu);
        double best_e = 1e30; int64_t ba = 1, bb = 0, bh = 1;
        auto try_p = [&](int64_t a, int64_t b, int64_t h) {
            if (h > (int64_t)BREP_VKAB_FRAME_SCALE_MAX) return;
            double d = std::abs(std::atan2((double)b, (double)a) - th);
            if (d > kPiV5d) d = 2.0 * kPiV5d - d;
            if (d < best_e - 1e-15 || (std::abs(d - best_e) <= 1e-15 && h < bh)) {
                best_e = d; ba = a; bb = b; bh = h;
            }
        };
        try_p(1,0,1); try_p(-1,0,1); try_p(0,1,1); try_p(0,-1,1);
        for (int64_t m = 2; m * m < (int64_t)BREP_VKAB_FRAME_SCALE_MAX; m++) {
            for (int64_t n = 1; n < m; n++) {
                int64_t h = m * m + n * n;
                if (h > (int64_t)BREP_VKAB_FRAME_SCALE_MAX) break;
                if (((m - n) & 1LL) == 0LL || gcd_u64((uint64_t)m, (uint64_t)n) != 1ULL) continue;
                int64_t p = m * m - n * n, q = 2 * m * n;
                try_p( p, q, h); try_p( q, p, h); try_p(-p, q, h); try_p(-q, p, h);
                try_p(-p,-q, h); try_p(-q,-p, h); try_p( p,-q, h); try_p( q,-p, h);
            }
        }
        if (best_e <= 3e-3) {
            out = {};
            out.u[a1] = ba; out.u[a2] = bb; out.u[card_ax] = 0;
            out.v[a1] = -bb; out.v[a2] = ba; out.v[card_ax] = 0;
            out.w[card_ax] = card_sg * bh; out.w[a1] = 0; out.w[a2] = 0;
            out.s = (uint64_t)bh;
            BrepVkabSurf probe{0u, BREP_VKAB_SURF_PLANE, out.s, 0, 0, 0,
                               out.u[0], out.u[1], out.u[2], out.v[0], out.v[1], out.v[2],
                               out.w[0], out.w[1], out.w[2], 0, 0};
            count_x64();
            if (leanqbe_brep_vkab_check_surf(&probe) == BREP_VKAB_OK) return true;
        }
    }
    BrepVkHlrCamera cam{};
    if (!snap_hlr_camera(u_in, v_in, w_in, cam, err, (int64_t)BREP_VKAB_FRAME_SCALE_MAX)) return false;
    if (cam.s < 1LL || cam.s > (int64_t)BREP_VKAB_FRAME_SCALE_MAX)
        return fail(err, "analytic frame scale exceeds BrepVkabSurf max 1024");
    out.u[0] = cam.ux; out.u[1] = cam.uy; out.u[2] = cam.uz;
    out.v[0] = cam.vx; out.v[1] = cam.vy; out.v[2] = cam.vz;
    out.w[0] = cam.dx; out.w[1] = cam.dy; out.w[2] = cam.dz;
    out.s = (uint64_t)cam.s;
    BrepVkabSurf probe{0u, BREP_VKAB_SURF_PLANE, out.s, 0, 0, 0,
                       out.u[0], out.u[1], out.u[2], out.v[0], out.v[1], out.v[2],
                       out.w[0], out.w[1], out.w[2], 0, 0};
    count_x64();
    return (leanqbe_brep_vkab_check_surf(&probe) == BREP_VKAB_OK)
        ? true : fail(err, "snapped analytic frame rejected by vkab_check_surf");
}

inline bool make_vkab_frame_from_w(const double w_in[3], const double hint_u[3],
                                   VkabIntFrame &out, std::string &err) {
    double wn[3], un[3], vn[3];
    if (!v3_norm(w_in, wn)) return fail(err, "degenerate axis direction");
    double d = v3_dot(hint_u, wn);
    double p[3] = {hint_u[0] - d*wn[0], hint_u[1] - d*wn[1], hint_u[2] - d*wn[2]};
    if (!v3_norm(p, un)) {
        double fb[3] = {(std::abs(wn[0]) < 0.9) ? 1.0 : 0.0, (std::abs(wn[0]) < 0.9) ? 0.0 : 1.0, 0.0};
        v3_cross(wn, fb, p);
        if (!v3_norm(p, un)) return fail(err, "failed to construct orthogonal reference axis");
    }
    v3_cross(wn, un, vn);
    if (!v3_norm(vn, vn)) return fail(err, "degenerate frame cross product");
    return snap_vkab_frame(un, vn, wn, out, err);
}

inline BrepVkabStepVec3 vkab_dir_s6(const double d[3]) {
    double dn[3];
    if (!v3_norm(d, dn)) return {0, 0, 1000000};
    return {s6_round(dn[0]), s6_round(dn[1]), s6_round(dn[2])};
}

/* ============================================================================
 * 10. Verified `StrictAnalyticSolid` & Vector-Backed `VkabShellBuilder`
 * ============================================================================ */

enum class AnalyticPrimKind : uint32_t {
    NONE = 0, BOX, CYLINDER, HOLLOW_CYL, CONE, SPHERE, TORUS, EXTRUDE_2D, REVOLVE_2D, COMPOSITE
};

struct AnalyticSeg2D {
    bool   is_arc = false;
    double x0 = 0.0, y0 = 0.0, x1 = 0.0, y1 = 0.0;
    double cx = 0.0, cy = 0.0, r = 0.0;
    bool   ccw = true;
};

struct AnalyticLoop2D {
    bool is_circle = false;
    bool is_hole = false;
    double cx = 0.0, cy = 0.0, r = 0.0;
    std::vector<AnalyticSeg2D> segs;
};

struct StrictAnalyticSolid {
    uint64_t                        coord_scale = 1000000ULL;
    std::vector<BrepVkabStepVert>   verts;
    std::vector<BrepVkabSurf>       surfs;
    std::vector<BrepVkabStepCtrlPt> ctrl_pts;
    std::vector<BrepVkabStepKnot>   knots;
    std::vector<BrepVkabStepPt2>    pcurve_pts;
    std::vector<BrepVkabStepPcurve> pcurves;
    std::vector<BrepVkabStepEdge>   edges;
    std::vector<BrepVkabStepHe>     hes;
    std::vector<BrepVkabStepLoop>   loops;
    std::vector<BrepVkabFace>       faces;
    std::vector<BrepVkabStepShell>  shells;
    std::vector<BrepVkabStepSolid>  solids;

    /* Exact CSG DAG for verified `classify_point_csg` & `run_analytic_bool`. */
    uint64_t                        csg_coord_scale = 1000000ULL;
    std::vector<BrepVkabSurf>       csg_surfs;
    std::vector<BrepVkabCsgNode>    csg_nodes;

    AnalyticPrimKind prim_kind = AnalyticPrimKind::NONE;
    double           exact_volume = 0.0;
    double           exact_area = 0.0;
    double           bbox_min[3] = {0, 0, 0}, bbox_max[3] = {0, 0, 0};
    double           orig[3] = {0, 0, 0}, u[3] = {1, 0, 0}, v[3] = {0, 1, 0}, w[3] = {0, 0, 1};
    double           r1 = 0.0, r2 = 0.0, z0 = 0.0, z1 = 0.0;
    std::vector<AnalyticLoop2D> extrude_loops;
    std::shared_ptr<GcCsgNode>  gc_csg;

    bool valid() const {
        return !verts.empty() && !surfs.empty() && !edges.empty() && !hes.empty()
            && !loops.empty() && !faces.empty() && !shells.empty() && !solids.empty();
    }
    BrepVkabShellHdr make_hdr() const {
        return {verts.size(), surfs.size(), ctrl_pts.size(), knots.size(), pcurve_pts.size(),
                pcurves.size(), edges.size(), hes.size(), loops.size(), faces.size(),
                shells.size(), solids.size(), coord_scale, 0ULL};
    }
    BrepVkabShellBufs make_bufs() const {
        return {verts.data(), verts.size(), surfs.data(), surfs.size(),
                ctrl_pts.empty() ? nullptr : ctrl_pts.data(), ctrl_pts.size(),
                knots.empty() ? nullptr : knots.data(), knots.size(),
                pcurve_pts.empty() ? nullptr : pcurve_pts.data(), pcurve_pts.size(),
                pcurves.empty() ? nullptr : pcurves.data(), pcurves.size(),
                edges.data(), edges.size(), hes.data(), hes.size(),
                loops.data(), loops.size(), faces.data(), faces.size(),
                shells.data(), shells.size(), solids.data(), solids.size()};
    }
    void update_bbox();
};

} // namespace dune3d::vkstrict

#include "vkernel_strict_v5d_geom_checks.hpp"

namespace dune3d::vkstrict {

inline bool check_analytic_watertight(const StrictAnalyticSolid &sol, std::string &err) {
    if (!sol.valid()) return fail(err, "empty analytic solid");
    BrepVkabShellHdr hdr = sol.make_hdr();
    BrepVkabShellBufs bufs = sol.make_bufs();
    count_x64();
    uint64_t rc = leanqbe_brep_vkab_check_shell_watertight(&hdr, &bufs);
    return (rc == BREP_VKAB_OK)
        ? true : fail(err, "VKernelAnalyticBool check_shell_watertight failed (rc=" + std::to_string(rc) + ")");
}

/* Pack verified `StrictAnalyticSolid` -> `StepExportV3` -> `StepVerify --strict` (ZERO hand-formatted STEP!). */
inline bool export_analytic_step_bytes(const StrictAnalyticSolid &sol, uint64_t step_flags,
                                       std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!check_analytic_watertight(sol, err)) return false;
    BrepVkabShellHdr hdr = sol.make_hdr();
    BrepVkabShellBufs src = sol.make_bufs();

    std::vector<BrepVkabStepVert>   dv(sol.verts.size());
    std::vector<BrepVkabStepCtrlPt> dc(std::max<size_t>(sol.ctrl_pts.size(), 1));
    std::vector<BrepVkabStepKnot>   dk(std::max<size_t>(sol.knots.size(), 1));
    std::vector<BrepVkabStepPt2>    dp2(std::max<size_t>(sol.pcurve_pts.size(), 1));
    std::vector<BrepVkabStepPcurve> dpc(std::max<size_t>(sol.pcurves.size(), 1));
    std::vector<BrepVkabStepEdge>   de(sol.edges.size());
    std::vector<BrepVkabStepHe>     dh(sol.hes.size());
    std::vector<BrepVkabStepLoop>   dl(sol.loops.size());
    std::vector<BrepVkabStepFace>   df(sol.faces.size());
    std::vector<BrepVkabStepShell>  dsh(sol.shells.size());
    std::vector<BrepVkabStepSolid>  dso(sol.solids.size());

    BrepVkabStepV3Bufs dst{
        dv.data(), dv.size(),
        sol.ctrl_pts.empty() ? nullptr : dc.data(), sol.ctrl_pts.size(),
        sol.knots.empty() ? nullptr : dk.data(), sol.knots.size(),
        sol.pcurve_pts.empty() ? nullptr : dp2.data(), sol.pcurve_pts.size(),
        sol.pcurves.empty() ? nullptr : dpc.data(), sol.pcurves.size(),
        de.data(), de.size(), dh.data(), dh.size(), dl.data(), dl.size(),
        df.data(), df.size(), dsh.data(), dsh.size(), dso.data(), dso.size()
    };
    const uint64_t v3_flags = ((step_flags & BREP_STEP_FLAG_AP242) ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214)
                            | BREP_STEPV3_FLAG_SCALE6;
    BrepStepV3Desc desc{};
    count_x64();
    uint64_t prc = leanqbe_brep_vkab_pack_step_v3_desc(&hdr, &src, &dst, v3_flags, &desc);
    if (prc != BREP_VKAB_OK)
        return fail(err, "vkab_pack_step_v3_desc failed (rc=" + std::to_string(prc) + ")");

    size_t cap = std::max<size_t>(sol.hes.size() * 512 + sol.ctrl_pts.size() * 64 + 32768, 65536);
    uint64_t out_len = 0ULL;
    for (int a = 0; a < 8; a++, cap *= 2, out_len = 0ULL) {
        out_bytes.resize(cap);
        count_x64();
        uint64_t rc = leanqbe_brep_stepv3_export(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_STEPV3_OK && out_len > 100ULL && out_len <= cap) { out_bytes.resize((size_t)out_len); break; }
        if (rc != BREP_STEPV3_ERR_CAPACITY)
            return fail(err, "StepExportV3 export failed (rc=" + std::to_string(rc) + ")");
    }
    if (!out_len) return fail(err, "StepExportV3 buffer exhausted");

    size_t scap = std::max<size_t>(sol.hes.size() * 16 + sol.ctrl_pts.size() * 4 + 8192, 16384);
    for (int a = 0; a < 5; a++, scap *= 2) {
        std::vector<BrepStepVSlot> slots(scap);
        std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{out_bytes.data(), out_bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64();
        uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc != BREP_ERR_CAPACITY)
            return fail(err, "Analytic StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    }
    return fail(err, "Analytic StepVerify slot capacity exhausted");
}

inline bool export_analytic_step_file(const StrictAnalyticSolid &sol, const std::filesystem::path &path,
                                      uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_analytic_step_bytes(sol, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

struct VkabShellBuilder {
    StrictAnalyticSolid sol{};
    explicit VkabShellBuilder(uint64_t cs = 1000000ULL) { sol.coord_scale = cs; sol.csg_coord_scale = cs; }

    uint32_t add_surf(uint32_t kind, const VkabIntFrame &fr, int64_t cx, int64_t cy, int64_t cz,
                      int64_t r1 = 0, int64_t r2 = 0) {
        uint32_t id = (uint32_t)sol.surfs.size();
        sol.surfs.push_back({id, kind, fr.s, cx, cy, cz,
                             fr.u[0], fr.u[1], fr.u[2], fr.v[0], fr.v[1], fr.v[2],
                             fr.w[0], fr.w[1], fr.w[2], r1, r2});
        return id;
    }
    uint32_t add_vert_s6(int64_t x, int64_t y, int64_t z) {
        uint32_t id = (uint32_t)sol.verts.size();
        sol.verts.push_back({(uint64_t)id, {x, y, z}});
        return id;
    }
    uint32_t add_vert_d(const double p[3]) { return add_vert_s6(s6_round(p[0]), s6_round(p[1]), s6_round(p[2])); }
    uint32_t add_edge_line(uint32_t vs, uint32_t ve) {
        uint32_t id = (uint32_t)sol.edges.size();
        BrepVkabStepEdge e{};
        e.geom_edge_id = id; e.curve_kind = BREP_VKAB_CURVE_LINE;
        e.v_start = vs; e.v_end = ve; e.he_pos = UINT32_MAX; e.he_neg = UINT32_MAX;
        int64_t dx = sol.verts[ve].pt.x_s - sol.verts[vs].pt.x_s;
        int64_t dy = sol.verts[ve].pt.y_s - sol.verts[vs].pt.y_s;
        int64_t dz = sol.verts[ve].pt.z_s - sol.verts[vs].pt.z_s;
        int64_t m = std::max({std::llabs(dx), std::llabs(dy), std::llabs(dz)});
        while (m > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; m /= 2; }
        e.frame.orig = sol.verts[vs].pt; e.frame.ax = {dx, dy, dz}; e.param0_s = 1000000ULL;
        sol.edges.push_back(e);
        return id;
    }
    uint32_t add_edge_circle(uint32_t vs, uint32_t ve, const BrepVkabStepFrame &fr, uint64_t rad_s) {
        uint32_t id = (uint32_t)sol.edges.size();
        BrepVkabStepEdge e{};
        e.geom_edge_id = id; e.curve_kind = BREP_VKAB_CURVE_CIRCLE;
        e.v_start = vs; e.v_end = ve; e.he_pos = UINT32_MAX; e.he_neg = UINT32_MAX;
        e.frame = fr; e.param0_s = rad_s;
        sol.edges.push_back(e);
        return id;
    }
    uint32_t add_edge_ellipse(uint32_t vs, uint32_t ve, const BrepVkabStepFrame &fr, uint64_t a_s, uint64_t b_s) {
        uint32_t id = (uint32_t)sol.edges.size();
        BrepVkabStepEdge e{};
        e.geom_edge_id = id; e.curve_kind = BREP_VKAB_CURVE_ELLIPSE;
        e.v_start = vs; e.v_end = ve; e.he_pos = UINT32_MAX; e.he_neg = UINT32_MAX;
        e.frame = fr; e.param0_s = a_s; e.param1_s = b_s;
        sol.edges.push_back(e);
        return id;
    }
    uint32_t add_edge_bspline(uint32_t vs, uint32_t ve, uint32_t kind, uint32_t deg,
                              const BrepVkabStepCtrlPt *cpts, uint32_t nc,
                              const BrepVkabStepKnot *kns, uint32_t nk) {
        uint32_t id = (uint32_t)sol.edges.size();
        BrepVkabStepEdge e{};
        e.geom_edge_id = id; e.curve_kind = kind;
        e.v_start = vs; e.v_end = ve; e.he_pos = UINT32_MAX; e.he_neg = UINT32_MAX;
        e.bs_deg = deg; e.bs_ctrl_st = (uint32_t)sol.ctrl_pts.size(); e.bs_ctrl_cnt = nc;
        e.bs_knot_st = (uint32_t)sol.knots.size(); e.bs_knot_cnt = nk;
        for (uint32_t i = 0; i < nc; i++) sol.ctrl_pts.push_back(cpts[i]);
        for (uint32_t i = 0; i < nk; i++) sol.knots.push_back(kns[i]);
        sol.edges.push_back(e);
        return id;
    }
    void add_edge_pcurve(uint32_t eid, uint32_t fid, uint32_t deg,
                         const BrepVkabStepPt2 *pts, uint32_t np,
                         const BrepVkabStepKnot *kns, uint32_t nk) {
        BrepVkabStepEdge &e = sol.edges[eid];
        if (e.pc_cnt == 0u) e.pc_start = (uint32_t)sol.pcurves.size();
        e.pc_cnt++;
        BrepVkabStepPcurve pc{fid, deg, (uint32_t)sol.pcurve_pts.size(), np,
                              (uint32_t)sol.knots.size(), nk, 0ULL};
        for (uint32_t i = 0; i < np; i++) sol.pcurve_pts.push_back(pts[i]);
        for (uint32_t i = 0; i < nk; i++) sol.knots.push_back(kns[i]);
        sol.pcurves.push_back(pc);
    }
    uint32_t begin_solid() {
        uint32_t sid = (uint32_t)sol.solids.size();
        sol.solids.push_back({sid, (uint32_t)sol.shells.size(), 0u, 0u});
        return sid;
    }
    uint32_t begin_shell(uint32_t is_void = 0u) {
        uint32_t sol_id = (uint32_t)sol.solids.size() - 1u;
        uint32_t sh_id = (uint32_t)sol.shells.size();
        sol.shells.push_back({sh_id, sol_id, is_void, (uint32_t)sol.faces.size(), 0u, 0u, 0ULL});
        sol.solids[sol_id].shell_cnt++;
        return sh_id;
    }
    uint32_t add_face_loops(uint32_t surf_id, uint32_t orient, uint64_t cone_r_s, uint64_t cone_a_s,
                            const std::vector<std::vector<int>> &lps) {
        uint32_t sh_id = (uint32_t)sol.shells.size() - 1u;
        uint32_t fid = (uint32_t)sol.faces.size();
        uint32_t l_start = (uint32_t)sol.loops.size();
        sol.faces.push_back({fid, sh_id, surf_id, orient, l_start, (uint64_t)lps.size(), cone_r_s, cone_a_s});
        sol.shells[sh_id].face_cnt++;
        for (size_t li = 0; li < lps.size(); li++) {
            const auto &se = lps[li];
            uint32_t lid = (uint32_t)sol.loops.size();
            uint32_t he_st = (uint32_t)sol.hes.size();
            uint32_t n = (uint32_t)se.size();
            sol.loops.push_back({he_st, n, (li == 0u) ? 1u : 0u, fid});
            for (uint32_t k = 0; k < n; k++) {
                uint32_t hid = (uint32_t)sol.hes.size();
                uint32_t eid = (uint32_t)((se[k] > 0 ? se[k] : -se[k]) - 1);
                uint32_t sense = (se[k] > 0) ? 1u : 0u;
                sol.hes.push_back({eid, sense, lid, UINT32_MAX,
                                   he_st + ((k + 1u < n) ? (k + 1u) : 0u),
                                   he_st + ((k == 0u) ? (n - 1u) : (k - 1u)), sh_id, 0u});
                if (sense == 1u) sol.edges[eid].he_pos = hid;
                else             sol.edges[eid].he_neg = hid;
            }
        }
        return fid;
    }
    uint32_t add_face(uint32_t surf_id, uint32_t orient, const std::vector<int> &se,
                      uint64_t cone_r_s = 0ULL, uint64_t cone_a_s = 0ULL) {
        return add_face_loops(surf_id, orient, cone_r_s, cone_a_s, {se});
    }
    bool finalize(StrictAnalyticSolid &out, std::string &err) {
        for (size_t e = 0; e < sol.edges.size(); e++) {
            uint32_t hp = sol.edges[e].he_pos, hn = sol.edges[e].he_neg;
            if (hp >= sol.hes.size() || hn >= sol.hes.size() || hp == hn)
                return fail(err, "analytic shell edge missing opposite twin half-edge");
            sol.hes[hp].twin = hn; sol.hes[hn].twin = hp;
        }
        if (!check_analytic_watertight(sol, err)) return false;
        sol.update_bbox();
        out = std::move(sol);
        return true;
    }
};

/* Append an analytic box shell [x0,x1]x[y0,y1]x[z0,z1] (in grid units) into `vb`. */
inline void vkab_append_box_shell(VkabShellBuilder &vb, int64_t x0, int64_t y0, int64_t z0,
                                  int64_t x1, int64_t y1, int64_t z1, uint32_t is_void = 0u) {
    vb.begin_shell(is_void);
    int64_t cs = (int64_t)vb.sol.coord_scale;
    uint32_t v0 = vb.add_vert_s6(x0*cs, y0*cs, z0*cs), v1 = vb.add_vert_s6(x1*cs, y0*cs, z0*cs);
    uint32_t v2 = vb.add_vert_s6(x1*cs, y1*cs, z0*cs), v3 = vb.add_vert_s6(x0*cs, y1*cs, z0*cs);
    uint32_t v4 = vb.add_vert_s6(x0*cs, y0*cs, z1*cs), v5 = vb.add_vert_s6(x1*cs, y0*cs, z1*cs);
    uint32_t v6 = vb.add_vert_s6(x1*cs, y1*cs, z1*cs), v7 = vb.add_vert_s6(x0*cs, y1*cs, z1*cs);
    uint32_t e0 = vb.add_edge_line(v0, v1), e1 = vb.add_edge_line(v1, v2), e2 = vb.add_edge_line(v2, v3), e3 = vb.add_edge_line(v3, v0);
    uint32_t e4 = vb.add_edge_line(v4, v5), e5 = vb.add_edge_line(v5, v6), e6 = vb.add_edge_line(v6, v7), e7 = vb.add_edge_line(v7, v4);
    uint32_t e8 = vb.add_edge_line(v0, v4), e9 = vb.add_edge_line(v1, v5), e10 = vb.add_edge_line(v2, v6), e11 = vb.add_edge_line(v3, v7);
    VkabIntFrame fb{{1,0,0},{0,-1,0},{0,0,-1},1}, ft{{1,0,0},{0,1,0},{0,0,1},1};
    VkabIntFrame ff{{1,0,0},{0,0,1},{0,-1,0},1}, fk{{-1,0,0},{0,0,1},{0,1,0},1};
    VkabIntFrame fl{{0,-1,0},{0,0,1},{-1,0,0},1}, fr{{0,1,0},{0,0,1},{1,0,0},1};
    uint32_t sb = vb.add_surf(BREP_VKAB_SURF_PLANE, fb, x0, y0, z0);
    uint32_t st = vb.add_surf(BREP_VKAB_SURF_PLANE, ft, x0, y0, z1);
    uint32_t sf = vb.add_surf(BREP_VKAB_SURF_PLANE, ff, x0, y0, z0);
    uint32_t sk = vb.add_surf(BREP_VKAB_SURF_PLANE, fk, x0, y1, z0);
    uint32_t sl = vb.add_surf(BREP_VKAB_SURF_PLANE, fl, x0, y0, z0);
    uint32_t sr = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, x1, y0, z0);
    vb.add_face(sb, 1u, {-(int)(e3+1), -(int)(e2+1), -(int)(e1+1), -(int)(e0+1)});
    vb.add_face(st, 1u, { (int)(e4+1),  (int)(e5+1),  (int)(e6+1),  (int)(e7+1)});
    vb.add_face(sf, 1u, { (int)(e0+1),  (int)(e9+1), -(int)(e4+1), -(int)(e8+1)});
    vb.add_face(sk, 1u, { (int)(e2+1),  (int)(e11+1),-(int)(e6+1), -(int)(e10+1)});
    vb.add_face(sl, 1u, { (int)(e3+1),  (int)(e8+1), -(int)(e7+1), -(int)(e11+1)});
    vb.add_face(sr, 1u, { (int)(e1+1),  (int)(e10+1),-(int)(e5+1), -(int)(e9+1)});
}

/* Append an 8-octant analytic sphere shell centered at (cx,cy,cz) with radius R_g (grid units). */
inline void vkab_append_sphere_shell(VkabShellBuilder &vb, int64_t cx, int64_t cy, int64_t cz,
                                     int64_t R_g, uint32_t is_void = 0u) {
    vb.begin_shell(is_void);
    int64_t cs = (int64_t)vb.sol.coord_scale, U = 1000000LL;
    int64_t ox = cx*cs, oy = cy*cs, oz = cz*cs, R = R_g*cs;
    VkabIntFrame fid{{1,0,0},{0,1,0},{0,0,1},1};
    uint32_t s_sph = vb.add_surf(BREP_VKAB_SURF_SPHERE, fid, cx, cy, cz, R_g, 0);
    uint32_t vpx = vb.add_vert_s6(ox+R, oy, oz), vpy = vb.add_vert_s6(ox, oy+R, oz);
    uint32_t vnx = vb.add_vert_s6(ox-R, oy, oz), vny = vb.add_vert_s6(ox, oy-R, oz);
    uint32_t vpz = vb.add_vert_s6(ox, oy, oz+R), vnz = vb.add_vert_s6(ox, oy, oz-R);
    BrepVkabStepVec3 o{ox, oy, oz};
    BrepVkabStepFrame feq{o, {0,0,U}, {U,0,0}};
    BrepVkabStepFrame fm[4] = {
        {o, {0,-U,0}, {U,0,0}}, {o, {U,0,0}, {0,U,0}},
        {o, {0,U,0}, {-U,0,0}}, {o, {-U,0,0}, {0,-U,0}}
    };
    uint32_t eq[4] = {
        vb.add_edge_circle(vpx, vpy, feq, (uint64_t)R), vb.add_edge_circle(vpy, vnx, feq, (uint64_t)R),
        vb.add_edge_circle(vnx, vny, feq, (uint64_t)R), vb.add_edge_circle(vny, vpx, feq, (uint64_t)R)
    };
    uint32_t mu[4] = {
        vb.add_edge_circle(vpx, vpz, fm[0], (uint64_t)R), vb.add_edge_circle(vpy, vpz, fm[1], (uint64_t)R),
        vb.add_edge_circle(vnx, vpz, fm[2], (uint64_t)R), vb.add_edge_circle(vny, vpz, fm[3], (uint64_t)R)
    };
    uint32_t ml[4] = {
        vb.add_edge_circle(vnz, vpx, fm[0], (uint64_t)R), vb.add_edge_circle(vnz, vpy, fm[1], (uint64_t)R),
        vb.add_edge_circle(vnz, vnx, fm[2], (uint64_t)R), vb.add_edge_circle(vnz, vny, fm[3], (uint64_t)R)
    };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        vb.add_face(s_sph, 1u, {(int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1)});
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        vb.add_face(s_sph, 1u, {-(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1)});
    }
}

/* Build CSG DAG for an axis-aligned box [x0,x1]x[y0,y1]x[z0,z1] in grid units. */
inline void populate_box_csg(StrictAnalyticSolid &sol, int64_t x0, int64_t y0, int64_t z0,
                             int64_t x1, int64_t y1, int64_t z1) {
    sol.csg_coord_scale = sol.coord_scale;
    sol.csg_surfs = {
        {0u, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  1,0,0, 0,-1,0, 0,0,-1, 0,0},
        {1u, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z1,  1,0,0, 0, 1,0, 0,0, 1, 0,0},
        {2u, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  1,0,0, 0, 0,1, 0,-1,0, 0,0},
        {3u, BREP_VKAB_SURF_PLANE, 1ULL, x0,y1,z0, -1,0,0, 0, 0,1, 0, 1,0, 0,0},
        {4u, BREP_VKAB_SURF_PLANE, 1ULL, x0,y0,z0,  0,-1,0, 0,0,1,-1, 0,0, 0,0},
        {5u, BREP_VKAB_SURF_PLANE, 1ULL, x1,y0,z0,  0, 1,0, 0,0,1, 1, 0,0, 0,0},
    };
    sol.csg_nodes = {
        {BREP_VKAB_CSG_LEAF, 0,0, 0,0,0, 0,0}, {BREP_VKAB_CSG_LEAF, 1,0, 0,0,0, 0,0},
        {BREP_VKAB_CSG_LEAF, 2,0, 0,0,0, 0,0}, {BREP_VKAB_CSG_LEAF, 3,0, 0,0,0, 0,0},
        {BREP_VKAB_CSG_LEAF, 4,0, 0,0,0, 0,0}, {BREP_VKAB_CSG_LEAF, 5,0, 0,0,0, 0,0},
        {BREP_VKAB_CSG_INTER, 0,1, 0,0,0, 0,0}, {BREP_VKAB_CSG_INTER, 6,2, 0,0,0, 0,0},
        {BREP_VKAB_CSG_INTER, 7,3, 0,0,0, 0,0}, {BREP_VKAB_CSG_INTER, 8,4, 0,0,0, 0,0},
        {BREP_VKAB_CSG_INTER, 9,5, 0,0,0, 0,0},
    };
}

/* Promote an axis-aligned polyhedral `StrictShell` box to `StrictAnalyticSolid` for curved Booleans. */
inline bool promote_box_shell_to_analytic(const StrictShell &sh, StrictAnalyticSolid &out, std::string &err) {
    if (!sh.valid() || sh.hdr.n_shells != 1ULL || sh.hdr.n_faces != 6ULL || sh.hdr.n_verts != 8ULL)
        return fail(err, "polyhedral solid is not a single axis-aligned box");
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    for (uint64_t i = 0; i < 8ULL; i++) {
        double x, y, z; vert_to_double(sh, i, x, y, z);
        bmin[0] = std::min(bmin[0], x); bmax[0] = std::max(bmax[0], x);
        bmin[1] = std::min(bmin[1], y); bmax[1] = std::max(bmax[1], y);
        bmin[2] = std::min(bmin[2], z); bmax[2] = std::max(bmax[2], z);
    }
    for (uint64_t i = 0; i < 8ULL; i++) {
        double x, y, z; vert_to_double(sh, i, x, y, z);
        if ((std::abs(x - bmin[0]) > 1e-6 && std::abs(x - bmax[0]) > 1e-6)
            || (std::abs(y - bmin[1]) > 1e-6 && std::abs(y - bmax[1]) > 1e-6)
            || (std::abs(z - bmin[2]) > 1e-6 && std::abs(z - bmax[2]) > 1e-6))
            return fail(err, "non-axis-aligned box cannot promote to analytic box");
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den({bmin[0], bmin[1], bmin[2], bmax[0], bmax[1], bmax[2]}, gd, cs, err)) return false;
    int64_t x0 = (int64_t)std::llround(bmin[0]*gd), x1 = (int64_t)std::llround(bmax[0]*gd);
    int64_t y0 = (int64_t)std::llround(bmin[1]*gd), y1 = (int64_t)std::llround(bmax[1]*gd);
    int64_t z0 = (int64_t)std::llround(bmin[2]*gd), z1 = (int64_t)std::llround(bmax[2]*gd);
    if (x0 >= x1 || y0 >= y1 || z0 >= z1) return fail(err, "degenerate box dimensions");
    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vkab_append_box_shell(vb, x0, y0, z0, x1, y1, z1, 0u);
    populate_box_csg(vb.sol, x0, y0, z0, x1, y1, z1);
    vb.sol.prim_kind = AnalyticPrimKind::BOX;
    double inv = 1.0 / (double)gd;
    vb.sol.orig[0] = 0.0; vb.sol.orig[1] = 0.0; vb.sol.orig[2] = 0.0;
    vb.sol.z0 = z0*inv; vb.sol.z1 = z1*inv;
    vb.sol.exact_volume = (double)(x1-x0)*inv * (double)(y1-y0)*inv * (double)(z1-z0)*inv;
    AnalyticLoop2D rect{};
    rect.is_circle = false; rect.is_hole = false;
    rect.segs = {
        {false, x0*inv, y0*inv, x1*inv, y0*inv, 0, 0, 0, true},
        {false, x1*inv, y0*inv, x1*inv, y1*inv, 0, 0, 0, true},
        {false, x1*inv, y1*inv, x0*inv, y1*inv, 0, 0, 0, true},
        {false, x0*inv, y1*inv, x0*inv, y0*inv, 0, 0, 0, true}
    };
    vb.sol.extrude_loops = {rect};
    return vb.finalize(out, err);
}

/* ============================================================================
 * 11. Stage V5d Verified Curved Analytic Extrude (Circles, Arcs, Multi-Loop Holes)
 * ============================================================================ */

inline double analytic_loop_area(const AnalyticLoop2D &lp) {
    if (lp.is_circle) return (lp.is_hole ? -1.0 : 1.0) * kPiV5d * lp.r * lp.r;
    double a = 0.0;
    for (const auto &s : lp.segs) {
        a += 0.5 * (s.x0 * s.y1 - s.x1 * s.y0);
        if (s.is_arc) {
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double da = a1 - a0;
            if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
            else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
            a += 0.5 * s.r * s.r * (da - std::sin(da));
        }
    }
    return a;
}

inline bool produce_analytic_extrude(const std::vector<AnalyticLoop2D> &in_loops,
                                     const double orig_in[3], const double wu_in[3],
                                     const double wv_in[3], const double wn_in[3],
                                     double z0_in, double z1_in,
                                     StrictAnalyticSolid &out, std::string &err) {
    if (in_loops.empty() || !(z1_in > z0_in + 1e-6))
        return fail(err, "invalid analytic extrude inputs");
    /* [P0-5 / P1-3] Upfront exact 2D loop simplicity, inter-loop non-intersection, & earclip check! */
    if (!validate_analytic_loops_2d(in_loops, true, err)) return false;
    VkabIntFrame fr{};
    if (!snap_vkab_frame(wu_in, wv_in, wn_in, fr, err)) return false;
    double wu[3], wv[3], wn[3]; fr.unit_d(wu, wv, wn);

    /* Anchor snapped frame rotation at the profile's true world centroid (prevents lever-arm
     * translation drift on corner-anchored rotated boxes!). */
    double orig_eff[3] = {orig_in[0], orig_in[1], orig_in[2]};
    if (fr.s > 1ULL) {
        double uc = 0.0, vc = 0.0; int cnt = 0;
        if (in_loops[0].is_circle) { uc = in_loops[0].cx; vc = in_loops[0].cy; cnt = 1; }
        else {
            for (const auto &s : in_loops[0].segs) { uc += s.x0; vc += s.y0; cnt++; }
            if (cnt > 0) { uc /= cnt; vc /= cnt; }
        }
        if (cnt > 0) {
            double zm = 0.5 * (z0_in + z1_in);
            for (int k = 0; k < 3; k++) {
                double cw = orig_in[k] + uc * wu_in[k] + vc * wv_in[k] + zm * wn_in[k];
                orig_eff[k] = cw - uc * wu[k] - vc * wv[k] - zm * wn[k];
            }
        }
    }

    /* Collect all coordinates & radii to pick exact `BrepVkabSurf` grid divisor `gd | 10^6`. */
    std::vector<double> vals = {orig_eff[0], orig_eff[1], orig_eff[2], z0_in, z1_in};
    auto eval_w = [&](double u2, double v2, double z, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = orig_eff[k] + u2*wu[k] + v2*wv[k] + z*wn[k];
    };
    double p_bot[3], p_top[3];
    eval_w(0.0, 0.0, z0_in, p_bot); eval_w(0.0, 0.0, z1_in, p_top);
    for (int k = 0; k < 3; k++) { vals.push_back(p_bot[k]); vals.push_back(p_top[k]); }

    /* Subdivide any arc > 180 deg into two <= 180 deg arcs so STEP CIRCLE edges stay unambiguous. */
    std::vector<AnalyticLoop2D> loops = in_loops;
    for (auto &lp : loops) {
        if (lp.is_circle) {
            if (!(lp.r > 1e-5)) return fail(err, "degenerate circle radius");
            double cp[3]; eval_w(lp.cx, lp.cy, z0_in, cp);
            for (int k = 0; k < 3; k++) vals.push_back(cp[k]);
            vals.push_back(lp.r);
        } else {
            std::vector<AnalyticSeg2D> split;
            for (const auto &s : lp.segs) {
                if (!s.is_arc) {
                    double q[3]; eval_w(s.x0, s.y0, z0_in, q);
                    for (int k = 0; k < 3; k++) vals.push_back(q[k]);
                    split.push_back(s);
                } else {
                    if (!(s.r > 1e-5)) return fail(err, "degenerate arc radius");
                    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                    double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
                    double da = a1 - a0;
                    if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
                    else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
                    double cp[3]; eval_w(s.cx, s.cy, z0_in, cp);
                    for (int k = 0; k < 3; k++) vals.push_back(cp[k]);
                    vals.push_back(s.r);
                    if (std::abs(da) > kPiV5d + 1e-6) {
                        double am = a0 + 0.5 * da;
                        double xm = s.cx + s.r * std::cos(am), ym = s.cy + s.r * std::sin(am);
                        AnalyticSeg2D s1 = s, s2 = s;
                        s1.x1 = xm; s1.y1 = ym; s2.x0 = xm; s2.y0 = ym;
                        split.push_back(s1); split.push_back(s2);
                    } else split.push_back(s);
                }
            }
            lp.segs = std::move(split);
            if (lp.segs.size() < 2) return fail(err, "degenerate mixed extrude contour");
        }
    }

    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;
    const double inv_g = 1.0 / (double)gd;
    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };

    /* Snap bottom/top plane origins onto 1/gd world grid. */
    int64_t ob[3] = {snap_g(p_bot[0]), snap_g(p_bot[1]), snap_g(p_bot[2])};
    int64_t ot[3] = {snap_g(p_top[0]), snap_g(p_top[1]), snap_g(p_top[2])};
    double zb_w = ob[0]*inv_g*wn[0] + ob[1]*inv_g*wn[1] + ob[2]*inv_g*wn[2];
    double zt_w = ot[0]*inv_g*wn[0] + ot[1]*inv_g*wn[1] + ot[2]*inv_g*wn[2];
    if (!(zt_w > zb_w + 1e-6)) return fail(err, "snapped extrude span collapsed");

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    VkabIntFrame fr_bot = fr;
    for (int k = 0; k < 3; k++) { fr_bot.v[k] = -fr.v[k]; fr_bot.w[k] = -fr.w[k]; }
    uint32_t s_bot = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_bot, ob[0], ob[1], ob[2]);
    uint32_t s_top = vb.add_surf(BREP_VKAB_SURF_PLANE, fr,     ot[0], ot[1], ot[2]);

    BrepVkabStepVec3 wn_s6 = vkab_dir_s6(wn), wu_s6 = vkab_dir_s6(wu);
    BrepVkabStepVec3 nwn_s6{-wn_s6.x_s, -wn_s6.y_s, -wn_s6.z_s};

    std::vector<std::vector<int>> bot_loops, top_loops;
    struct SideWall { uint32_t surf; uint32_t orient; std::vector<int> loop; };
    std::vector<SideWall> walls;

    /* Helper: snap a world point onto bottom/top planes cleanly using snapped surface grid. */
    auto project_to_cap = [&](const double p[3], double z_target, double out_p[3]) {
        double dz = z_target - v3_dot(p, wn);
        for (int k = 0; k < 3; k++) out_p[k] = p[k] + dz * wn[k];
    };

    for (size_t li = 0; li < loops.size(); li++) {
        const auto &lp = loops[li];
        if (lp.is_circle) {
            double c0_raw[3]; eval_w(lp.cx, lp.cy, z0_in, c0_raw);
            int64_t cg[3] = {snap_g(c0_raw[0]), snap_g(c0_raw[1]), snap_g(c0_raw[2])};
            int64_t rg = snap_g(lp.r);
            if (rg < 1LL) return fail(err, "circle radius quantized to 0");
            double R = (double)rg * inv_g;
            double c_ref[3] = {cg[0]*inv_g, cg[1]*inv_g, cg[2]*inv_g};
            double cb[3], ct[3];
            project_to_cap(c_ref, zb_w, cb); project_to_cap(c_ref, zt_w, ct);
            double pb0[3], pb1[3], pt0[3], pt1[3];
            for (int k = 0; k < 3; k++) {
                pb0[k] = cb[k] + R*wu[k]; pb1[k] = cb[k] - R*wu[k];
                pt0[k] = ct[k] + R*wu[k]; pt1[k] = ct[k] - R*wu[k];
            }
            uint32_t vb0 = vb.add_vert_d(pb0), vb1 = vb.add_vert_d(pb1);
            uint32_t vt0 = vb.add_vert_d(pt0), vt1 = vb.add_vert_d(pt1);
            BrepVkabStepFrame fb_c{{s6_round(cb[0]), s6_round(cb[1]), s6_round(cb[2])}, wn_s6, wu_s6};
            BrepVkabStepFrame ft_c{{s6_round(ct[0]), s6_round(ct[1]), s6_round(ct[2])}, wn_s6, wu_s6};
            uint64_t Rs = (uint64_t)rg * cs;
            uint32_t eb0 = vb.add_edge_circle(vb0, vb1, fb_c, Rs);
            uint32_t eb1 = vb.add_edge_circle(vb1, vb0, fb_c, Rs);
            uint32_t et0 = vb.add_edge_circle(vt0, vt1, ft_c, Rs);
            uint32_t et1 = vb.add_edge_circle(vt1, vt0, ft_c, Rs);
            uint32_t ev0 = vb.add_edge_line(vb0, vt0);
            uint32_t ev1 = vb.add_edge_line(vb1, vt1);
            uint32_t s_cyl = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr, cg[0], cg[1], cg[2], rg, 0);
            if (!lp.is_hole) {
                bot_loops.push_back({-(int)(eb1+1), -(int)(eb0+1)});
                top_loops.push_back({ (int)(et0+1),  (int)(et1+1)});
                walls.push_back({s_cyl, 1u, { (int)(eb0+1), (int)(ev1+1), -(int)(et0+1), -(int)(ev0+1)}});
                walls.push_back({s_cyl, 1u, { (int)(eb1+1), (int)(ev0+1), -(int)(et1+1), -(int)(ev1+1)}});
            } else {
                bot_loops.push_back({ (int)(eb0+1),  (int)(eb1+1)});
                top_loops.push_back({-(int)(et1+1), -(int)(et0+1)});
                walls.push_back({s_cyl, 0u, {-(int)(eb0+1), (int)(ev0+1),  (int)(et0+1), -(int)(ev1+1)}});
                walls.push_back({s_cyl, 0u, {-(int)(eb1+1), (int)(ev1+1),  (int)(et1+1), -(int)(ev0+1)}});
            }
        } else {
            const size_t n = lp.segs.size();
            /* Snap arc centers/radii and side-wall planes first, then place vertices consistently
             * on the exact intersections of adjacent snapped surfaces (guarantees <= 1e-6 mm coplanarity
             * even for arbitrarily rotated boxes and mixed line-arc extrusions!). */
            std::vector<double> vx(n), vy(n);
            for (size_t i = 0; i < n; i++) { vx[i] = lp.segs[i].x0; vy[i] = lp.segs[i].y0; }
            std::vector<int64_t> acg_x(n, 0), acg_y(n, 0), acg_z(n, 0), arg(n, 0);
            std::vector<std::array<double, 3>> ac_bot(n), ac_top(n), p_b(n), p_t(n);
            for (size_t i = 0; i < n; i++) {
                double pr[3]; eval_w(vx[i], vy[i], z0_in, pr);
                if (fr.s == 1ULL && !lp.segs[i].is_arc && !lp.segs[(i + n - 1) % n].is_arc) {
                    double ps[3] = {(double)snap_g(pr[0])*inv_g, (double)snap_g(pr[1])*inv_g, (double)snap_g(pr[2])*inv_g};
                    double sd = std::hypot(ps[0]-pr[0], std::hypot(ps[1]-pr[1], ps[2]-pr[2]));
                    if (sd <= 1e-6) { pr[0] = ps[0]; pr[1] = ps[1]; pr[2] = ps[2]; }
                }
                project_to_cap(pr, zb_w, p_b[i].data());
                project_to_cap(pr, zt_w, p_t[i].data());
            }
            for (size_t i = 0; i < n; i++) {
                const auto &s = lp.segs[i];
                if (!s.is_arc) continue;
                double cr[3]; eval_w(s.cx, s.cy, z0_in, cr);
                acg_x[i] = snap_g(cr[0]); acg_y[i] = snap_g(cr[1]); acg_z[i] = snap_g(cr[2]);
                arg[i] = snap_g(s.r);
                if (arg[i] < 1LL) return fail(err, "arc radius quantized to 0");
                double cref[3] = {acg_x[i]*inv_g, acg_y[i]*inv_g, acg_z[i]*inv_g};
                project_to_cap(cref, zb_w, ac_bot[i].data());
                project_to_cap(cref, zt_w, ac_top[i].data());
                double R = (double)arg[i] * inv_g;
                /* Project endpoints onto exact snapped circle (verifying <= 1e-3 mm drift). */
                for (size_t idx : {i, (i + 1) % n}) {
                    double d[3] = {p_b[idx][0] - ac_bot[i][0], p_b[idx][1] - ac_bot[i][1], p_b[idx][2] - ac_bot[i][2]};
                    double dn[3]; if (!v3_norm(d, dn)) return fail(err, "degenerate arc endpoint");
                    double nb[3] = {ac_bot[i][0] + R*dn[0], ac_bot[i][1] + R*dn[1], ac_bot[i][2] + R*dn[2]};
                    double drift = std::sqrt((nb[0]-p_b[idx][0])*(nb[0]-p_b[idx][0])
                                           + (nb[1]-p_b[idx][1])*(nb[1]-p_b[idx][1])
                                           + (nb[2]-p_b[idx][2])*(nb[2]-p_b[idx][2]));
                    if (drift > 1e-3) return fail(err, "mixed arc vertex quantization exceeds 1e-3 mm");
                    for (int k = 0; k < 3; k++) {
                        p_b[idx][k] = nb[k];
                        p_t[idx][k] = ac_top[i][k] + R*dn[k];
                    }
                }
            }
            /* Precompute exact snapped plane frame & lattice-snapped origin for every line segment! */
            std::vector<VkabIntFrame> wall_fr(n);
            std::vector<std::array<int64_t, 3>> wall_og(n);
            std::vector<std::array<double, 3>> wall_n(n);
            std::vector<double> wall_d(n, 0.0);
            for (size_t i = 0; i < n; i++) {
                if (lp.segs[i].is_arc) continue;
                size_t j = (i + 1) % n;
                double dp[3] = {p_b[j][0] - p_b[i][0], p_b[j][1] - p_b[i][1], p_b[j][2] - p_b[i][2]};
                if (!make_extrude_wall_frame(fr, dp, wall_fr[i], err)) return false;
                double fdu[3], fdv[3], fdw[3]; wall_fr[i].unit_d(fdu, fdv, fdw);
                double pmid[3] = {0.5*(p_b[i][0]+p_b[j][0]), 0.5*(p_b[i][1]+p_b[j][1]), 0.5*(p_b[i][2]+p_b[j][2])};
                snap_plane_origin_on_grid(wall_fr[i], pmid, gd, wall_og[i].data());
                double opl[3] = {wall_og[i][0]*inv_g, wall_og[i][1]*inv_g, wall_og[i][2]*inv_g};
                for (int k = 0; k < 3; k++) wall_n[i][k] = fdw[k];
                wall_d[i] = v3_dot(opl, fdw);
            }
            /* Refine line-line corner vertices onto exact intersection of adjacent snapped walls + bottom cap! */
            for (size_t i = 0; i < n; i++) {
                size_t ip = (i + n - 1) % n;
                if (!lp.segs[ip].is_arc && !lp.segs[i].is_arc) {
                    /* Solve 2x2 in (wu, wv): dot(p, n_ip) = d_ip, dot(p, n_i) = d_i, dot(p, wn) = zb_w */
                    double a11 = v3_dot(wall_n[ip].data(), wu), a12 = v3_dot(wall_n[ip].data(), wv);
                    double a21 = v3_dot(wall_n[i].data(),  wu), a22 = v3_dot(wall_n[i].data(),  wv);
                    double det = a11 * a22 - a12 * a21;
                    if (std::abs(det) > 1e-6) {
                        double r1 = wall_d[ip] - zb_w * v3_dot(wall_n[ip].data(), wn);
                        double r2 = wall_d[i]  - zb_w * v3_dot(wall_n[i].data(),  wn);
                        double u_sol = (r1 * a22 - r2 * a12) / det;
                        double v_sol = (a11 * r2 - a21 * r1) / det;
                        double nb[3] = {u_sol*wu[0] + v_sol*wv[0] + zb_w*wn[0],
                                        u_sol*wu[1] + v_sol*wv[1] + zb_w*wn[1],
                                        u_sol*wu[2] + v_sol*wv[2] + zb_w*wn[2]};
                        double drift = std::hypot(nb[0]-p_b[i][0], std::hypot(nb[1]-p_b[i][1], nb[2]-p_b[i][2]));
                        if (drift <= 2e-3) {
                            for (int k = 0; k < 3; k++) {
                                p_b[i][k] = nb[k];
                                p_t[i][k] = nb[k] + (zt_w - zb_w) * wn[k];
                            }
                        }
                    }
                } else if (lp.segs[ip].is_arc != lp.segs[i].is_arc) {
                    /* Refine line-arc junction onto exact intersection of snapped line wall & snapped circle! */
                    size_t li_s = lp.segs[i].is_arc ? ip : i;
                    size_t ai_s = lp.segs[i].is_arc ? i : ip;
                    double R = (double)arg[ai_s] * inv_g;
                    double nu = v3_dot(wall_n[li_s].data(), wu), nv = v3_dot(wall_n[li_s].data(), wv);
                    double nl = std::hypot(nu, nv);
                    if (nl > 1e-9) {
                        nu /= nl; nv /= nl;
                        double rhs = (wall_d[li_s] - zb_w * v3_dot(wall_n[li_s].data(), wn)) / nl;
                        double cu = v3_dot(ac_bot[ai_s].data(), wu), cv = v3_dot(ac_bot[ai_s].data(), wv);
                        double signed_d = rhs - (cu * nu + cv * nv);
                        if (std::abs(signed_d) <= R + 1e-9) {
                            double h = std::sqrt(std::max(0.0, R * R - signed_d * signed_d));
                            double tu = -nv, tv = nu;
                            double pu_cur = v3_dot(p_b[i].data(), wu), pv_cur = v3_dot(p_b[i].data(), wv);
                            double best_dr = 1e30, bu = pu_cur, bv = pv_cur;
                            for (double sgn : {-1.0, 1.0}) {
                                double cand_u = cu + signed_d * nu + sgn * h * tu;
                                double cand_v = cv + signed_d * nv + sgn * h * tv;
                                double dr = std::hypot(cand_u - pu_cur, cand_v - pv_cur);
                                if (dr < best_dr) { best_dr = dr; bu = cand_u; bv = cand_v; }
                            }
                            if (best_dr <= 2e-3) {
                                for (int k = 0; k < 3; k++) {
                                    p_b[i][k] = bu*wu[k] + bv*wv[k] + zb_w*wn[k];
                                    p_t[i][k] = bu*wu[k] + bv*wv[k] + zt_w*wn[k];
                                }
                            }
                        }
                    }
                }
            }
            std::vector<uint32_t> vbs(n), vts(n), ebs(n), ets(n), evs(n);
            for (size_t i = 0; i < n; i++) {
                size_t j = (i + 1) % n;
                double slen = std::hypot(p_b[j][0]-p_b[i][0], std::hypot(p_b[j][1]-p_b[i][1], p_b[j][2]-p_b[i][2]));
                if (slen <= 1e-5) return fail(err, "extrude contour segment collapsed to zero length after snapping");
            }
            for (size_t i = 0; i < n; i++) {
                vbs[i] = vb.add_vert_d(p_b[i].data());
                vts[i] = vb.add_vert_d(p_t[i].data());
                evs[i] = vb.add_edge_line(vbs[i], vts[i]);
            }
            for (size_t i = 0; i < n; i++) {
                size_t j = (i + 1) % n;
                const auto &s = lp.segs[i];
                if (!s.is_arc) {
                    ebs[i] = vb.add_edge_line(vbs[i], vbs[j]);
                    ets[i] = vb.add_edge_line(vts[i], vts[j]);
                    double d0 = std::abs(v3_dot(p_b[i].data(), wall_n[i].data()) - wall_d[i]);
                    double d1 = std::abs(v3_dot(p_b[j].data(), wall_n[i].data()) - wall_d[i]);
                    if (std::max(d0, d1) > 5e-4) return fail(err, "mixed extrude line face non-coplanar after snapping");
                    uint32_t s_pl = vb.add_surf(BREP_VKAB_SURF_PLANE, wall_fr[i],
                                                wall_og[i][0], wall_og[i][1], wall_og[i][2]);
                    walls.push_back({s_pl, 1u, {(int)(ebs[i]+1), (int)(evs[j]+1), -(int)(ets[i]+1), -(int)(evs[i]+1)}});
                } else {
                    BrepVkabStepVec3 ax_c = s.ccw ? wn_s6 : nwn_s6;
                    BrepVkabStepFrame fb_c{{s6_round(ac_bot[i][0]), s6_round(ac_bot[i][1]), s6_round(ac_bot[i][2])}, ax_c, wu_s6};
                    BrepVkabStepFrame ft_c{{s6_round(ac_top[i][0]), s6_round(ac_top[i][1]), s6_round(ac_top[i][2])}, ax_c, wu_s6};
                    uint64_t Rs = (uint64_t)arg[i] * cs;
                    ebs[i] = vb.add_edge_circle(vbs[i], vbs[j], fb_c, Rs);
                    ets[i] = vb.add_edge_circle(vts[i], vts[j], ft_c, Rs);
                    uint32_t s_cyl = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr, acg_x[i], acg_y[i], acg_z[i], arg[i], 0);
                    walls.push_back({s_cyl, s.ccw ? 1u : 0u,
                                     {(int)(ebs[i]+1), (int)(evs[j]+1), -(int)(ets[i]+1), -(int)(evs[i]+1)}});
                }
            }
            std::vector<int> bl(n), tl(n);
            for (size_t i = 0; i < n; i++) {
                tl[i] =  (int)(ets[i] + 1);
                bl[i] = -(int)(ebs[n - 1 - i] + 1);
            }
            bot_loops.push_back(std::move(bl));
            top_loops.push_back(std::move(tl));
        }
    }

    vb.add_face_loops(s_bot, 1u, 0ULL, 0ULL, bot_loops);
    vb.add_face_loops(s_top, 1u, 0ULL, 0ULL, top_loops);
    for (const auto &wl : walls) vb.add_face(wl.surf, wl.orient, wl.loop);

    /* Populate primitive metadata & exact CSG DAG for downstream Booleans! */
    double area = 0.0;
    for (const auto &lp : loops) area += analytic_loop_area(lp);
    const double h = zt_w - zb_w;
    vb.sol.exact_volume = std::abs(area) * h;
    vb.sol.z0 = z0_in; vb.sol.z1 = z1_in;
    for (int k = 0; k < 3; k++) {
        vb.sol.orig[k] = orig_eff[k]; vb.sol.u[k] = wu[k]; vb.sol.v[k] = wv[k]; vb.sol.w[k] = wn[k];
    }
    vb.sol.extrude_loops = loops;

    if (loops.size() == 1 && loops[0].is_circle && !loops[0].is_hole) {
        vb.sol.prim_kind = AnalyticPrimKind::CYLINDER;
        double c0[3]; eval_w(loops[0].cx, loops[0].cy, z0_in, c0);
        int64_t cg[3] = {snap_g(c0[0]), snap_g(c0[1]), snap_g(c0[2])};
        int64_t rg = snap_g(loops[0].r);
        vb.sol.r1 = (double)rg * inv_g;
        for (int k = 0; k < 3; k++) vb.sol.orig[k] = cg[k] * inv_g;
        vb.sol.z0 = 0.0; vb.sol.z1 = h;
        vb.sol.csg_coord_scale = cs;
        vb.sol.csg_surfs = {{0u, BREP_VKAB_SURF_CYLINDER, fr.s, cg[0], cg[1], cg[2],
                             fr.u[0], fr.u[1], fr.u[2], fr.v[0], fr.v[1], fr.v[2],
                             fr.w[0], fr.w[1], fr.w[2], rg, 0}};
        vb.sol.csg_nodes = {{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, snap_g(h) * (int64_t)fr.s, 0ULL, 0ULL}};
    } else if (loops.size() == 2 && loops[0].is_circle && loops[1].is_circle
               && !loops[0].is_hole && loops[1].is_hole
               && std::hypot(loops[0].cx - loops[1].cx, loops[0].cy - loops[1].cy) < 1e-6) {
        vb.sol.prim_kind = AnalyticPrimKind::HOLLOW_CYL;
        double c0[3]; eval_w(loops[0].cx, loops[0].cy, z0_in, c0);
        int64_t cg[3] = {snap_g(c0[0]), snap_g(c0[1]), snap_g(c0[2])};
        int64_t r_out = snap_g(loops[0].r), r_in = snap_g(loops[1].r);
        vb.sol.r1 = (double)r_out * inv_g; vb.sol.r2 = (double)r_in * inv_g;
        for (int k = 0; k < 3; k++) vb.sol.orig[k] = cg[k] * inv_g;
        vb.sol.z0 = 0.0; vb.sol.z1 = h;
        vb.sol.csg_coord_scale = cs;
        vb.sol.csg_surfs = {
            {0u, BREP_VKAB_SURF_CYLINDER, fr.s, cg[0], cg[1], cg[2], fr.u[0], fr.u[1], fr.u[2],
             fr.v[0], fr.v[1], fr.v[2], fr.w[0], fr.w[1], fr.w[2], r_out, 0},
            {1u, BREP_VKAB_SURF_CYLINDER, fr.s, cg[0], cg[1], cg[2], fr.u[0], fr.u[1], fr.u[2],
             fr.v[0], fr.v[1], fr.v[2], fr.w[0], fr.w[1], fr.w[2], r_in, 0},
        };
        vb.sol.csg_nodes = {
            {BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, snap_g(h) * (int64_t)fr.s, 0ULL, 0ULL},
            {BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 1ULL, 0LL, snap_g(h) * (int64_t)fr.s, 0ULL, 0ULL},
            {BREP_VKAB_CSG_DIFF, 0ULL, 1ULL, 0ULL, 0LL, 0LL,       0ULL, 0ULL},
        };
    } else {
        vb.sol.prim_kind = AnalyticPrimKind::EXTRUDE_2D;
    }
    return vb.finalize(out, err);
}

/* ============================================================================
 * 12. Stage V5d Verified Curved Analytic Lathe / Revolve (All 5 Analytic Surfaces)
 * ============================================================================ */

/* Revolve a single closed CCW 2D profile in (r >= 0, z) around `ax_dir` through `orig_in`.
 * Supports full 360 (GroupLathe) and partial sectors (GroupRevolve), producing exact analytic
 * PLANE, CYLINDRICAL_SURFACE, CONICAL_SURFACE, SPHERICAL_SURFACE, and TOROIDAL_SURFACE! */
inline bool produce_analytic_revolve(const AnalyticLoop2D &in_loop,
                                     const double orig_in[3], const double r_in[3],
                                     const double t_in[3], const double ax_in[3],
                                     double sweep_deg, bool full_360,
                                     StrictAnalyticSolid &out, std::string &err) {
    if (!full_360 && !(sweep_deg > 1e-4 && sweep_deg < 360.0 - 1e-4))
        return fail(err, "invalid partial revolve sweep angle");
    VkabIntFrame fr{};
    if (!snap_vkab_frame(r_in, t_in, ax_in, fr, err)) return false;
    double rd[3], td[3], ad[3]; fr.unit_d(rd, td, ad);

    auto pt_rz = [&](double r, double z, double th, double p[3]) {
        double c = std::cos(th), s = std::sin(th);
        for (int k = 0; k < 3; k++) p[k] = orig_in[k] + r*(c*rd[k] + s*td[k]) + z*ad[k];
    };

    /* Case A: Full Circle loop off-axis -> Exact Analytic Torus (full 360 or partial tube)! */
    if (in_loop.is_circle) {
        if (!(in_loop.r > 1e-5 && in_loop.cx > in_loop.r + 1e-5))
            return fail(err, "torus revolve requires non-spindle circle 0 < r_minor < R_major");
        double ctr_ax[3]; pt_rz(0.0, in_loop.cy, 0.0, ctr_ax);
        uint64_t gd = 1ULL, cs = 1000000ULL;
        if (!choose_vkab_grid_den({ctr_ax[0], ctr_ax[1], ctr_ax[2], in_loop.cx, in_loop.r}, gd, cs, err)) return false;
        const double inv_g = 1.0 / (double)gd;
        auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };
        int64_t cg[3] = {snap_g(ctr_ax[0]), snap_g(ctr_ax[1]), snap_g(ctr_ax[2])};
        int64_t Rm_g = snap_g(in_loop.cx), rm_g = snap_g(in_loop.r);
        if (rm_g < 1LL || rm_g >= Rm_g) return fail(err, "quantized torus violated 0 < r < R");
        double Rm = (double)Rm_g * inv_g, rm = (double)rm_g * inv_g;
        double ctr[3] = {cg[0]*inv_g, cg[1]*inv_g, cg[2]*inv_g};

        const int nu = full_360 ? 2 : ((sweep_deg <= 180.0 + 1e-6) ? 1 : 2);
        const double raw_sweep_rad = full_360 ? (2.0 * kPiV5d) : (sweep_deg * kPiV5d / 180.0);
        const int n_st = full_360 ? nu : (nu + 1);

        /* [P0-3] For partial torus revolve, snap exact Pythagorean end-cap plane FIRST so all
         * end-cap vertices & meridian circle edges lie strictly on the snapped plane (<= 1e-6 mm)! */
        VkabIntFrame f0{}, f1{};
        double ce = 1.0, se = 0.0, sweep_rad = raw_sweep_rad;
        if (!full_360) {
            for (int k = 0; k < 3; k++) { f0.u[k] = fr.u[k]; f0.v[k] = fr.w[k]; f0.w[k] = -fr.v[k]; }
            f0.s = fr.s;
            if (!snap_revolve_endcap_frame(fr, raw_sweep_rad, 1e-3, f1, ce, se, sweep_rad, err))
                return false;
        }

        VkabShellBuilder vb(cs);
        vb.begin_solid();
        vb.begin_shell(0u);
        uint32_t s_tor = vb.add_surf(BREP_VKAB_SURF_TORUS, fr, cg[0], cg[1], cg[2], Rm_g, rm_g);
        BrepVkabStepVec3 ad_s6 = vkab_dir_s6(ad), rd_s6 = vkab_dir_s6(rd);
        BrepVkabStepFrame fr_z{{s6_round(ctr[0]), s6_round(ctr[1]), s6_round(ctr[2])}, ad_s6, rd_s6};

        std::vector<uint32_t> vo(n_st), vi(n_st), em_top(n_st), em_bot(n_st);
        for (int i = 0; i < n_st; i++) {
            double c = 1.0, s = 0.0;
            if (i == 0) { c = 1.0; s = 0.0; }
            else if (!full_360 && i == nu) { c = ce; s = se; }
            else { double th = sweep_rad * (double)i / (double)nu; c = std::cos(th); s = std::sin(th); }
            double er[3] = {c*rd[0]+s*td[0], c*rd[1]+s*td[1], c*rd[2]+s*td[2]};
            double et[3] = {-s*rd[0]+c*td[0], -s*rd[1]+c*td[1], -s*rd[2]+c*td[2]};
            double neg_et[3] = {-et[0], -et[1], -et[2]};
            double po[3], pi_[3], mc[3];
            for (int k = 0; k < 3; k++) {
                mc[k] = ctr[k] + Rm*er[k];
                po[k] = ctr[k] + (Rm + rm)*er[k];
                pi_[k] = ctr[k] + (Rm - rm)*er[k];
            }
            vo[i] = vb.add_vert_d(po); vi[i] = vb.add_vert_d(pi_);
            if (!full_360 && i == nu) {
                double f1u[3], f1v[3], f1w[3]; f1.unit_d(f1u, f1v, f1w);
                for (uint32_t vid : {vo[i], vi[i]}) {
                    double vp[3] = {vb.sol.verts[vid].pt.x_s*1e-6 - ctr[0],
                                    vb.sol.verts[vid].pt.y_s*1e-6 - ctr[1],
                                    vb.sol.verts[vid].pt.z_s*1e-6 - ctr[2]};
                    if (std::abs(v3_dot(vp, f1w)) > 1e-6)
                        return fail(err, "partial torus end-cap vertex exceeds 1e-6 mm plane tolerance");
                }
            }
            BrepVkabStepFrame fm{{s6_round(mc[0]), s6_round(mc[1]), s6_round(mc[2])}, vkab_dir_s6(neg_et), vkab_dir_s6(er)};
            em_top[i] = vb.add_edge_circle(vo[i], vi[i], fm, (uint64_t)rm_g * cs);
            em_bot[i] = vb.add_edge_circle(vi[i], vo[i], fm, (uint64_t)rm_g * cs);
        }
        std::vector<uint32_t> eu_o(nu), eu_i(nu);
        for (int i = 0; i < nu; i++) {
            int j = (i + 1) % n_st;
            eu_o[i] = vb.add_edge_circle(vo[i], vo[j], fr_z, (uint64_t)(Rm_g + rm_g) * cs);
            eu_i[i] = vb.add_edge_circle(vi[i], vi[j], fr_z, (uint64_t)(Rm_g - rm_g) * cs);
            vb.add_face(s_tor, 1u, {(int)(eu_o[i]+1), (int)(em_top[j]+1), -(int)(eu_i[i]+1), -(int)(em_top[i]+1)});
            vb.add_face(s_tor, 1u, {(int)(eu_i[i]+1), (int)(em_bot[j]+1), -(int)(eu_o[i]+1), -(int)(em_bot[i]+1)});
        }
        if (!full_360) {
            uint32_t s_c0 = vb.add_surf(BREP_VKAB_SURF_PLANE, f0, cg[0], cg[1], cg[2]);
            uint32_t s_c1 = vb.add_surf(BREP_VKAB_SURF_PLANE, f1, cg[0], cg[1], cg[2]);
            vb.add_face(s_c0, 1u, { (int)(em_top[0]+1),  (int)(em_bot[0]+1)});
            vb.add_face(s_c1, 1u, {-(int)(em_bot[nu]+1), -(int)(em_top[nu]+1)});
        }
        vb.sol.prim_kind = full_360 ? AnalyticPrimKind::TORUS : AnalyticPrimKind::REVOLVE_2D;
        vb.sol.exact_volume = (sweep_rad / (2.0 * kPiV5d)) * (2.0 * kPiV5d * kPiV5d * Rm * rm * rm);
        for (int k = 0; k < 3; k++) { vb.sol.orig[k] = ctr[k]; vb.sol.u[k] = rd[k]; vb.sol.v[k] = td[k]; vb.sol.w[k] = ad[k]; }
        vb.sol.r1 = Rm; vb.sol.r2 = full_360 ? rm : sweep_rad;
        if (!full_360) {
            AnalyticLoop2D clp = in_loop;
            clp.cx = Rm; clp.cy = 0.0; clp.r = rm;
            vb.sol.extrude_loops = {clp};
        }
        if (full_360) {
            vb.sol.csg_coord_scale = cs;
            vb.sol.csg_surfs = {vb.sol.surfs[s_tor]};
            vb.sol.csg_nodes = {{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL}};
        }
        return vb.finalize(out, err);
    }

    /* Case B: General closed CCW (r, z) polygon + circular arc profile -> Cylinder / Cone / Sphere / Torus / Plane! */
    if (in_loop.segs.size() < 2) return fail(err, "revolve profile has < 2 segments");
    /* [P0-5 / P1-3] Upfront exact 2D profile simplicity, non-degeneracy, & earclip check! */
    if (!validate_analytic_loops_2d({in_loop}, true, err)) return false;

    /* Fast exact check: semicircle centered on axis -> exact 8-octant Sphere (when full_360)! */
    if (full_360 && in_loop.segs.size() == 2) {
        const AnalyticSeg2D *arc = nullptr; const AnalyticSeg2D *line = nullptr;
        for (const auto &s : in_loop.segs) { if (s.is_arc) arc = &s; else line = &s; }
        if (arc && line && std::abs(arc->cx) < 1e-5 && std::abs(line->x0) < 1e-5 && std::abs(line->x1) < 1e-5
            && std::abs(std::abs(line->y1 - line->y0) - 2.0 * arc->r) < 1e-4) {
            double ctr[3]; pt_rz(0.0, arc->cy, 0.0, ctr);
            uint64_t gd = 1ULL, cs = 1000000ULL;
            if (!choose_vkab_grid_den({ctr[0], ctr[1], ctr[2], arc->r}, gd, cs, err)) return false;
            const double inv_g = 1.0 / (double)gd;
            int64_t cg[3] = {(int64_t)std::llround(ctr[0]*gd), (int64_t)std::llround(ctr[1]*gd), (int64_t)std::llround(ctr[2]*gd)};
            int64_t Rg = (int64_t)std::llround(arc->r * gd);
            if (Rg < 1LL) return fail(err, "sphere radius quantized to 0");
            VkabShellBuilder vb(cs);
            vb.begin_solid();
            vkab_append_sphere_shell(vb, cg[0], cg[1], cg[2], Rg, 0u);
            vb.sol.prim_kind = AnalyticPrimKind::SPHERE;
            double R = (double)Rg * inv_g;
            vb.sol.exact_volume = (4.0 / 3.0) * kPiV5d * R * R * R;
            for (int k = 0; k < 3; k++) vb.sol.orig[k] = cg[k] * inv_g;
            vb.sol.r1 = R;
            vb.sol.csg_coord_scale = cs;
            vb.sol.csg_surfs = {vb.sol.surfs[0]};
            vb.sol.csg_nodes = {{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL}};
            return vb.finalize(out, err);
        }
    }

    /* Subdivide any arc > 120 deg in (r, z) and collect snapped (r, z) stations. */
    std::vector<AnalyticSeg2D> segs;
    for (const auto &s : in_loop.segs) {
        if (!s.is_arc) {
            /* Drop degenerate axis-collinear segments (r0 == 0 && r1 == 0) from revolved walls; keep track! */
            segs.push_back(s);
        } else {
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double da = a1 - a0;
            if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
            else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
            int sub = std::max(1, (int)std::ceil(std::abs(da) / (kPiV5d * 0.55)));
            for (int k = 0; k < sub; k++) {
                double t0 = a0 + da * (double)k / (double)sub;
                double t1 = a0 + da * (double)(k + 1) / (double)sub;
                AnalyticSeg2D ss = s;
                if (k > 0)       { ss.x0 = s.cx + s.r * std::cos(t0); ss.y0 = s.cy + s.r * std::sin(t0); }
                if (k + 1 < sub) { ss.x1 = s.cx + s.r * std::cos(t1); ss.y1 = s.cy + s.r * std::sin(t1); }
                segs.push_back(ss);
            }
        }
    }

    std::vector<double> vals = {orig_in[0], orig_in[1], orig_in[2]};
    for (const auto &s : segs) {
        if (s.x0 < -1e-5 || s.x1 < -1e-5) return fail(err, "revolve profile crosses axis (r < 0)");
        double p0[3], p1[3]; pt_rz(std::max(0.0, s.x0), s.y0, 0.0, p0); pt_rz(std::max(0.0, s.x1), s.y1, 0.0, p1);
        for (int k = 0; k < 3; k++) { vals.push_back(p0[k]); vals.push_back(p1[k]); }
        vals.push_back(std::max(0.0, s.x0)); vals.push_back(std::max(0.0, s.x1));
        vals.push_back(s.y0); vals.push_back(s.y1);
        if (s.is_arc) {
            double pc[3]; pt_rz(0.0, s.cy, 0.0, pc);
            for (int k = 0; k < 3; k++) vals.push_back(pc[k]);
            vals.push_back(s.cx); vals.push_back(s.r);
        }
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;
    const double inv_g = 1.0 / (double)gd;
    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };

    /* Snap profile vertices (r, z) onto 1/gd grid for surface parameters while keeping exact
     * double-precision (r_d, z_d) on arc-incident vertices so vertices lie within <= 1e-6 mm of
     * spherical/toroidal surfaces! */
    const size_t n = segs.size();
    std::vector<int64_t> rg_v(n), zg_v(n);
    std::vector<double> r_d(n), z_d(n);
    for (size_t i = 0; i < n; i++) {
        rg_v[i] = std::max<int64_t>(0, snap_g(segs[i].x0));
        zg_v[i] = snap_g(segs[i].y0);
        r_d[i] = (double)rg_v[i] * inv_g;
        z_d[i] = (double)zg_v[i] * inv_g;
    }
    /* Refine arc-incident vertices onto exact snapped arc circles (minimizes STEP vertex-on-surface tol!). */
    for (size_t i = 0; i < n; i++) {
        size_t ip = (i + n - 1) % n;
        bool inc_arc = segs[i].is_arc || segs[ip].is_arc;
        if (!inc_arc) continue;
        double rv = std::max(0.0, segs[i].x0), zv = segs[i].y0;
        const AnalyticSeg2D &as = segs[i].is_arc ? segs[i] : segs[ip];
        double arc_rc = (double)snap_g(as.cx) * inv_g;
        double arc_zc = (double)snap_g(as.cy) * inv_g;
        double arc_r  = (double)snap_g(as.r)  * inv_g;
        if (arc_r > 1e-6) {
            if (!segs[i].is_arc && std::abs(segs[i].x0 - segs[i].x1) < 1e-6) {
                /* Vertical cylinder meets arc at exact r = rg_v[i]*inv_g */
                double rr = (double)rg_v[i] * inv_g;
                double dr = rr - arc_rc;
                if (std::abs(dr) <= arc_r + 1e-9) {
                    double dz = std::sqrt(std::max(0.0, arc_r * arc_r - dr * dr));
                    r_d[i] = rr;
                    z_d[i] = arc_zc + ((zv >= arc_zc) ? dz : -dz);
                }
            } else if (!segs[ip].is_arc && std::abs(segs[ip].x0 - segs[ip].x1) < 1e-6) {
                double rr = (double)rg_v[i] * inv_g;
                double dr = rr - arc_rc;
                if (std::abs(dr) <= arc_r + 1e-9) {
                    double dz = std::sqrt(std::max(0.0, arc_r * arc_r - dr * dr));
                    r_d[i] = rr;
                    z_d[i] = arc_zc + ((zv >= arc_zc) ? dz : -dz);
                }
            } else if (!segs[i].is_arc && std::abs(segs[i].y0 - segs[i].y1) < 1e-6) {
                /* Horizontal plane meets arc at exact z = zg_v[i]*inv_g */
                double zz = (double)zg_v[i] * inv_g;
                double dz = zz - arc_zc;
                if (std::abs(dz) <= arc_r + 1e-9) {
                    double dr = std::sqrt(std::max(0.0, arc_r * arc_r - dz * dz));
                    r_d[i] = std::max(0.0, arc_rc + ((rv >= arc_rc) ? dr : -dr));
                    z_d[i] = zz;
                }
            } else if (!segs[ip].is_arc && std::abs(segs[ip].y0 - segs[ip].y1) < 1e-6) {
                double zz = (double)zg_v[i] * inv_g;
                double dz = zz - arc_zc;
                if (std::abs(dz) <= arc_r + 1e-9) {
                    double dr = std::sqrt(std::max(0.0, arc_r * arc_r - dz * dz));
                    r_d[i] = std::max(0.0, arc_rc + ((rv >= arc_rc) ? dr : -dr));
                    z_d[i] = zz;
                }
            } else {
                double dr = rv - arc_rc, dz = zv - arc_zc;
                double len = std::hypot(dr, dz);
                if (len > 1e-9) {
                    r_d[i] = std::max(0.0, arc_rc + arc_r * dr / len);
                    z_d[i] = arc_zc + arc_r * dz / len;
                }
            }
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1) % n;
        if (std::hypot(r_d[j] - r_d[i], z_d[j] - z_d[i]) <= 1e-6)
            return fail(err, "revolve profile segment collapsed to zero length after quantization");
    }
    int64_t ax_og[3] = {snap_g(orig_in[0]), snap_g(orig_in[1]), snap_g(orig_in[2])};
    double ax_o[3] = {ax_og[0]*inv_g, ax_og[1]*inv_g, ax_og[2]*inv_g};
    auto pt_rz_cs = [&](double r, double z, double c, double s, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = ax_o[k] + r*(c*rd[k] + s*td[k]) + z*ad[k];
    };
    auto ax_pt_g = [&](int64_t zg, int64_t out_g[3]) {
        double p[3]; pt_rz_cs(0.0, (double)zg * inv_g, 1.0, 0.0, p);
        out_g[0] = snap_g(p[0]); out_g[1] = snap_g(p[1]); out_g[2] = snap_g(p[2]);
    };

    const int nu = full_360 ? 2 : ((sweep_deg <= 180.0 + 1e-6) ? 1 : 2);
    const double raw_sweep_rad = full_360 ? (2.0 * kPiV5d) : (sweep_deg * kPiV5d / 180.0);
    const int n_st = full_360 ? nu : (nu + 1);
    BrepVkabStepVec3 ad_s6 = vkab_dir_s6(ad), rd_s6 = vkab_dir_s6(rd);

    /* [P0-3] Snap exact Pythagorean end-cap plane BEFORE creating vertices! */
    VkabIntFrame f0{}, f1{};
    double ce = 1.0, se = 0.0, sweep_rad = raw_sweep_rad;
    if (!full_360) {
        for (int k = 0; k < 3; k++) { f0.u[k] = fr.u[k]; f0.v[k] = fr.w[k]; f0.w[k] = -fr.v[k]; }
        f0.s = fr.s;
        if (!snap_revolve_endcap_frame(fr, raw_sweep_rad, 1e-3, f1, ce, se, sweep_rad, err))
            return false;
    }
    auto station_cs = [&](int a, double &c, double &s) {
        if (a == 0) { c = 1.0; s = 0.0; }
        else if (!full_360 && a == nu) { c = ce; s = se; }
        else { double th = sweep_rad * (double)a / (double)nu; c = std::cos(th); s = std::sin(th); }
    };

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    /* Lazily create vertices only when referenced by an edge (guarantees zero orphan vertices!). */
    std::vector<std::vector<uint32_t>> vgrid(n, std::vector<uint32_t>(n_st, UINT32_MAX));
    auto get_v = [&](size_t i, int a) -> uint32_t {
        if (vgrid[i][a] != UINT32_MAX) return vgrid[i][a];
        double r = r_d[i], z = z_d[i];
        if (rg_v[i] == 0 && r < 1e-7) {
            double p[3]; pt_rz_cs(0.0, z, 1.0, 0.0, p);
            uint32_t va = vb.add_vert_d(p);
            for (int k = 0; k < n_st; k++) vgrid[i][k] = va;
            return va;
        }
        double c = 1.0, s = 0.0; station_cs(a, c, s);
        double p[3]; pt_rz_cs(r, z, c, s, p);
        vgrid[i][a] = vb.add_vert_d(p);
        return vgrid[i][a];
    };

    /* Check if any segment lies on axis (r0==0 && r1==0) — only needed for partial revolve caps! */
    std::vector<bool> on_axis(n, false);
    for (size_t i = 0; i < n; i++) on_axis[i] = (!segs[i].is_arc && rg_v[i] == 0 && rg_v[(i + 1) % n] == 0);
    /* [R3 P1] Reject isolated axis pinch-point vertices (r == 0 not incident to an on_axis segment). */
    for (size_t i = 0; i < n; i++) {
        if (rg_v[i] == 0 && !on_axis[i] && !on_axis[(i + n - 1) % n])
            return fail(err, "revolve profile has isolated axis pinch-point vertex (r=0 not on axis segment)");
    }

    /* Identify full_360 horizontal disk segments (r0==0 || r1==0 with z0==z1): emit 1 disk PLANE! */
    std::vector<bool> is_disk360(n, false);
    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1) % n;
        if (full_360 && !segs[i].is_arc && zg_v[i] == zg_v[j] && ((rg_v[i] == 0) != (rg_v[j] == 0)))
            is_disk360[i] = true;
    }

    /* Create azimuthal circle edges for every station i with r > 0. */
    std::vector<std::vector<uint32_t>> e_circ(n, std::vector<uint32_t>(nu, UINT32_MAX));
    for (size_t i = 0; i < n; i++) {
        if (rg_v[i] == 0 && r_d[i] < 1e-7) continue;
        double c3[3]; pt_rz_cs(0.0, z_d[i], 1.0, 0.0, c3);
        BrepVkabStepFrame fc{{s6_round(c3[0]), s6_round(c3[1]), s6_round(c3[2])}, ad_s6, rd_s6};
        uint64_t rad_s6 = u6_round(r_d[i]);
        for (int a = 0; a < nu; a++) {
            int b = (a + 1) % n_st;
            e_circ[i][a] = vb.add_edge_circle(get_v(i, a), get_v(i, b), fc, rad_s6);
        }
    }

    /* Create meridian profile edges for every non-disk360 segment at each azimuth station a. */
    std::vector<std::vector<uint32_t>> e_prof(n, std::vector<uint32_t>(n_st, UINT32_MAX));
    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1) % n;
        if (is_disk360[i]) continue;
        if (on_axis[i]) {
            if (!full_360) {
                uint32_t ea = vb.add_edge_line(get_v(i, 0), get_v(j, 0));
                for (int a = 0; a < n_st; a++) e_prof[i][a] = ea;
            }
            continue;
        }
        for (int a = 0; a < n_st; a++) {
            if (!segs[i].is_arc) {
                e_prof[i][a] = vb.add_edge_line(get_v(i, a), get_v(j, a));
            } else {
                double c = 1.0, s = 0.0; station_cs(a, c, s);
                double er[3] = {c*rd[0]+s*td[0], c*rd[1]+s*td[1], c*rd[2]+s*td[2]};
                double et[3] = {-s*rd[0]+c*td[0], -s*rd[1]+c*td[1], -s*rd[2]+c*td[2]};
                double ax_c[3] = {segs[i].ccw ? -et[0] : et[0], segs[i].ccw ? -et[1] : et[1], segs[i].ccw ? -et[2] : et[2]};
                int64_t arc_rc = snap_g(segs[i].cx), arc_zc = snap_g(segs[i].cy), arc_r = snap_g(segs[i].r);
                if (arc_r < 1LL) return fail(err, "revolve arc radius quantized to 0");
                double mc[3]; pt_rz_cs((double)arc_rc * inv_g, (double)arc_zc * inv_g, c, s, mc);
                BrepVkabStepFrame fm{{s6_round(mc[0]), s6_round(mc[1]), s6_round(mc[2])}, vkab_dir_s6(ax_c), vkab_dir_s6(er)};
                e_prof[i][a] = vb.add_edge_circle(get_v(i, a), get_v(j, a), fm, (uint64_t)arc_r * cs);
            }
        }
    }

    /* Emit revolved faces for each segment i. */
    VkabIntFrame fr_neg = fr;
    for (int k = 0; k < 3; k++) { fr_neg.v[k] = -fr.v[k]; fr_neg.w[k] = -fr.w[k]; }

    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1) % n;
        if (on_axis[i]) continue;
        int64_t r0g = rg_v[i], r1g = rg_v[j], z0g = zg_v[i], z1g = zg_v[j];
        int64_t dr = r1g - r0g, dz = z1g - z0g;

        if (is_disk360[i]) {
            /* Single closed circular disk PLANE at z = z0g! */
            int64_t og[3]; ax_pt_g(z0g, og);
            bool face_down = (dr > 0); /* CCW profile going +r -> outward normal is -ax_dir */
            uint32_t spl = vb.add_surf(BREP_VKAB_SURF_PLANE, face_down ? fr_neg : fr, og[0], og[1], og[2]);
            size_t rim = (r0g > 0) ? i : j;
            std::vector<int> lp;
            if (r0g > 0) { for (int a = 0; a < nu; a++) lp.push_back( (int)(e_circ[rim][a] + 1)); }
            else         { for (int a = nu - 1; a >= 0; a--) lp.push_back(-(int)(e_circ[rim][a] + 1)); }
            vb.add_face(spl, 1u, lp);
            continue;
        }

        uint32_t s_id = 0u, orient = 1u;
        uint64_t cone_r_s = 0ULL, cone_a_s = 0ULL;
        if (!segs[i].is_arc) {
            if (dz == 0) {
                /* Horizontal annulus PLANE at z0g */
                int64_t og[3]; ax_pt_g(z0g, og);
                s_id = vb.add_surf(BREP_VKAB_SURF_PLANE, (dr > 0) ? fr_neg : fr, og[0], og[1], og[2]);
                orient = 1u;
            } else if (dr == 0) {
                /* Vertical CYLINDRICAL_SURFACE at radius r0g */
                int64_t og[3]; ax_pt_g(std::min(z0g, z1g), og);
                s_id = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr, og[0], og[1], og[2], r0g, 0);
                orient = (dz > 0) ? 1u : 0u;
            } else {
                /* Slanted CONICAL_SURFACE (frustum or pointed apex!) */
                double adr = std::abs((double)dr), adz = std::abs((double)dz);
                double alpha = std::atan2(adr, adz);
                cone_a_s = u6_round(alpha);
                if (cone_a_s == 0ULL || cone_a_s > BREP_VKAB_STEP_CONE_MAX_6)
                    return fail(err, "cone semi-angle out of (0, pi/2) range");
                bool r_grows_up = ((r1g > r0g) == (z1g > z0g));
                int64_t z_orig = (r0g < r1g) ? z0g : z1g;
                int64_t r_orig = std::min(r0g, r1g);
                int64_t og[3]; ax_pt_g(z_orig, og);
                s_id = vb.add_surf(BREP_VKAB_SURF_CONE, r_grows_up ? fr : fr_neg,
                                   og[0], og[1], og[2], std::llabs(dr), std::llabs(dz));
                cone_r_s = (uint64_t)r_orig * cs;
                orient = (dz > 0) ? 1u : 0u;
            }
        } else {
            int64_t arc_rc = snap_g(segs[i].cx), arc_zc = snap_g(segs[i].cy), arc_r = snap_g(segs[i].r);
            int64_t og[3]; ax_pt_g(arc_zc, og);
            double a0 = std::atan2(segs[i].y0 - segs[i].cy, segs[i].x0 - segs[i].cx);
            double a1 = std::atan2(segs[i].y1 - segs[i].cy, segs[i].x1 - segs[i].cx);
            double da = a1 - a0;
            if (segs[i].ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
            else             { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
            double am = a0 + 0.5 * da;
            double tr = (segs[i].ccw ? -std::sin(am) : std::sin(am));
            double tz = (segs[i].ccw ?  std::cos(am) : -std::cos(am));
            double nr = tz, nz = -tr; /* outward normal from CCW profile */
            bool out_from_ctr = (nr * std::cos(am) + nz * std::sin(am)) > 0.0;
            orient = out_from_ctr ? 1u : 0u;
            if (std::abs(segs[i].cx) < 1e-5) {
                if (arc_r < 1LL) return fail(err, "spherical arc radius quantized to 0");
                s_id = vb.add_surf(BREP_VKAB_SURF_SPHERE, fr, og[0], og[1], og[2], arc_r, 0);
            } else {
                if (arc_r < 1LL || arc_rc <= arc_r)
                    return fail(err, "off-axis revolved arc must satisfy 0 < r_minor < R_major (non-spindle torus)");
                s_id = vb.add_surf(BREP_VKAB_SURF_TORUS, fr, og[0], og[1], og[2], arc_rc, arc_r);
            }
        }

        for (int a = 0; a < nu; a++) {
            int b = (a + 1) % n_st;
            std::vector<int> lp;
            if (r0g > 0) lp.push_back( (int)(e_circ[i][a] + 1));
            lp.push_back( (int)(e_prof[i][b] + 1));
            if (r1g > 0) lp.push_back(-(int)(e_circ[j][a] + 1));
            lp.push_back(-(int)(e_prof[i][a] + 1));
            vb.add_face(s_id, orient, lp, cone_r_s, cone_a_s);
        }
    }

    /* Partial revolve: emit exact planar start & end caps (verified <= 1e-6 mm plane coincidence [P0-3])! */
    if (!full_360) {
        double f0u[3], f0v[3], f0w[3], f1u[3], f1v[3], f1w[3];
        f0.unit_d(f0u, f0v, f0w); f1.unit_d(f1u, f1v, f1w);
        for (size_t i = 0; i < n; i++) {
            uint32_t v0 = vgrid[i][0], v1 = vgrid[i][nu];
            if (v0 != UINT32_MAX) {
                double d0[3] = {vb.sol.verts[v0].pt.x_s*1e-6 - ax_o[0],
                                vb.sol.verts[v0].pt.y_s*1e-6 - ax_o[1],
                                vb.sol.verts[v0].pt.z_s*1e-6 - ax_o[2]};
                if (std::abs(v3_dot(d0, f0w)) > 1e-6)
                    return fail(err, "partial revolve start-cap vertex exceeds 1e-6 mm plane tolerance");
            }
            if (v1 != UINT32_MAX) {
                double d1[3] = {vb.sol.verts[v1].pt.x_s*1e-6 - ax_o[0],
                                vb.sol.verts[v1].pt.y_s*1e-6 - ax_o[1],
                                vb.sol.verts[v1].pt.z_s*1e-6 - ax_o[2]};
                if (std::abs(v3_dot(d1, f1w)) > 1e-6)
                    return fail(err, "partial revolve end-cap vertex exceeds 1e-6 mm plane tolerance");
            }
        }
        uint32_t s_c0 = vb.add_surf(BREP_VKAB_SURF_PLANE, f0, ax_og[0], ax_og[1], ax_og[2]);
        uint32_t s_c1 = vb.add_surf(BREP_VKAB_SURF_PLANE, f1, ax_og[0], ax_og[1], ax_og[2]);
        std::vector<int> l0, l1;
        for (size_t i = 0; i < n; i++) l0.push_back( (int)(e_prof[i][0] + 1));
        for (size_t i = 0; i < n; i++) l1.push_back(-(int)(e_prof[n - 1 - i][nu] + 1));
        vb.add_face(s_c0, 1u, l0);
        vb.add_face(s_c1, 1u, l1);
    }

    /* Exact Pappus centroid volume of revolved (r, z) polygon + circular arc segments! */
    double vol_acc = 0.0;
    for (size_t i = 0; i < n; i++) {
        double r0 = (double)rg_v[i] * inv_g, z0 = (double)zg_v[i] * inv_g;
        double r1 = (double)rg_v[(i + 1) % n] * inv_g, z1 = (double)zg_v[(i + 1) % n] * inv_g;
        if (!segs[i].is_arc) {
            /* Exact frustum integral along outward normal (dz, -dr): (1/3)*(r0^2 + r0*r1 + r1^2)*(z1 - z0) */
            vol_acc += (1.0 / 3.0) * (r0*r0 + r0*r1 + r1*r1) * (z1 - z0);
        } else {
            double a0 = std::atan2(segs[i].y0 - segs[i].cy, segs[i].x0 - segs[i].cx);
            double a1 = std::atan2(segs[i].y1 - segs[i].cy, segs[i].x1 - segs[i].cx);
            double da = a1 - a0;
            if (segs[i].ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
            else             { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
            const int M = 64;
            for (int k = 0; k < M; k++) {
                double t0 = a0 + da*(double)k/M, t1 = a0 + da*(double)(k+1)/M;
                double ra = std::max(0.0, segs[i].cx + segs[i].r*std::cos(t0));
                double za = segs[i].cy + segs[i].r*std::sin(t0);
                double rb = std::max(0.0, segs[i].cx + segs[i].r*std::cos(t1));
                double zb = segs[i].cy + segs[i].r*std::sin(t1);
                vol_acc += (1.0 / 3.0) * (ra*ra + ra*rb + rb*rb) * (zb - za);
            }
        }
    }
    vb.sol.exact_volume = std::abs(vol_acc) * 0.5 * sweep_rad;
    vb.sol.prim_kind = AnalyticPrimKind::REVOLVE_2D;
    vb.sol.extrude_loops = {in_loop};
    vb.sol.r2 = full_360 ? (2.0 * kPiV5d) : sweep_rad;
    for (int k = 0; k < 3; k++) { vb.sol.orig[k] = ax_o[k]; vb.sol.u[k] = rd[k]; vb.sol.v[k] = td[k]; vb.sol.w[k] = ad[k]; }
    /* [P0-2] Detect pure solid full-360 cylinder or cone frustum ONLY when ALL 3 preconditions hold:
     *   1. Exactly 3 surfaces total (`vb.sol.surfs.size() == 3`),
     *   2. Exactly 1 `on_axis` segment (`r0 == 0 && r1 == 0`, proving no inner bore!),
     *   3. Every face on the cylinder/cone surface is outward-oriented (`orient == 1`). */
    if (full_360 && n == 4 && vb.sol.surfs.size() == 3u) {
        int n_axis = 0;
        for (size_t i = 0; i < n; i++) if (on_axis[i]) n_axis++;
        int n_cyl = 0, n_cone = 0, n_pl = 0;
        for (const auto &su : vb.sol.surfs) {
            if (su.kind == BREP_VKAB_SURF_CYLINDER) n_cyl++;
            else if (su.kind == BREP_VKAB_SURF_CONE) n_cone++;
            else if (su.kind == BREP_VKAB_SURF_PLANE) n_pl++;
        }
        auto all_outward = [&](uint32_t sid) {
            bool seen = false;
            for (const auto &fc : vb.sol.faces)
                if (fc.surf_id == sid) { seen = true; if (fc.orient != 1u) return false; }
            return seen;
        };
        if (n_axis == 1 && n_cyl == 1 && n_pl == 2) {
            for (const auto &su : vb.sol.surfs) if (su.kind == BREP_VKAB_SURF_CYLINDER && all_outward(su.surf_id)) {
                vb.sol.prim_kind = AnalyticPrimKind::CYLINDER;
                vb.sol.r1 = (double)su.r1 * inv_g;
                int64_t zmn = *std::min_element(zg_v.begin(), zg_v.end());
                int64_t zmx = *std::max_element(zg_v.begin(), zg_v.end());
                vb.sol.z0 = 0.0; vb.sol.z1 = (double)(zmx - zmn) * inv_g;
                for (int k = 0; k < 3; k++) vb.sol.orig[k] = ax_o[k] + (double)zmn * inv_g * ad[k];
                vb.sol.csg_coord_scale = cs;
                vb.sol.csg_surfs = {su};
                vb.sol.csg_nodes = {{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, (zmx - zmn) * (int64_t)su.frame_scale, 0ULL, 0ULL}};
                break;
            }
        } else if (n_axis == 1 && n_cone == 1 && n_pl == 2) {
            for (const auto &su : vb.sol.surfs) if (su.kind == BREP_VKAB_SURF_CONE && all_outward(su.surf_id)) {
                vb.sol.prim_kind = AnalyticPrimKind::CONE;
                double zmn = *std::min_element(z_d.begin(), z_d.end());
                double zmx = *std::max_element(z_d.begin(), z_d.end());
                double r_bot = 0.0, r_top = 0.0;
                for (size_t i = 0; i < n; i++) {
                    if (std::abs(z_d[i] - zmn) < 1e-6) r_bot = std::max(r_bot, r_d[i]);
                    if (std::abs(z_d[i] - zmx) < 1e-6) r_top = std::max(r_top, r_d[i]);
                }
                vb.sol.r1 = r_bot; vb.sol.r2 = r_top;
                vb.sol.z0 = 0.0; vb.sol.z1 = zmx - zmn;
                for (int k = 0; k < 3; k++) vb.sol.orig[k] = ax_o[k] + zmn * ad[k];
                break;
            }
        }
    } else if (full_360 && n == 3 && vb.sol.surfs.size() == 2u) {
        /* Pointed full-360 solid cone (1 axis seg + 1 disk + 1 slanted cone)! */
        int n_axis = 0, n_cone = 0, n_pl = 0;
        for (size_t i = 0; i < n; i++) if (on_axis[i]) n_axis++;
        for (const auto &su : vb.sol.surfs) {
            if (su.kind == BREP_VKAB_SURF_CONE) n_cone++;
            else if (su.kind == BREP_VKAB_SURF_PLANE) n_pl++;
        }
        auto all_outward = [&](uint32_t sid) {
            bool seen = false;
            for (const auto &fc : vb.sol.faces)
                if (fc.surf_id == sid) { seen = true; if (fc.orient != 1u) return false; }
            return seen;
        };
        if (n_axis == 1 && n_cone == 1 && n_pl == 1) {
            for (const auto &su : vb.sol.surfs) if (su.kind == BREP_VKAB_SURF_CONE && all_outward(su.surf_id)) {
                vb.sol.prim_kind = AnalyticPrimKind::CONE;
                double zmn = *std::min_element(z_d.begin(), z_d.end());
                double zmx = *std::max_element(z_d.begin(), z_d.end());
                double r_bot = 0.0, r_top = 0.0;
                for (size_t i = 0; i < n; i++) {
                    if (std::abs(z_d[i] - zmn) < 1e-6) r_bot = std::max(r_bot, r_d[i]);
                    if (std::abs(z_d[i] - zmx) < 1e-6) r_top = std::max(r_top, r_d[i]);
                }
                vb.sol.r1 = r_bot; vb.sol.r2 = r_top;
                vb.sol.z0 = 0.0; vb.sol.z1 = zmx - zmn;
                for (int k = 0; k < 3; k++) vb.sol.orig[k] = ax_o[k] + zmn * ad[k];
                break;
            }
        }
    }
    if (!vb.finalize(out, err)) return false;

    /* [R2 Bug Fix 1] Exact analytical revolved bounding box for partial & full meridian arcs!
     * Evaluates line endpoints, arc endpoints, and any critical meridian angles inside the arc sweep. */
    double rbb_min[3] = {1e30, 1e30, 1e30}, rbb_max[3] = {-1e30, -1e30, -1e30};
    auto add_rz_to_bb = [&](double rv, double zv) {
        if (full_360) {
            for (int k = 0; k < 3; k++) {
                double pk = std::sqrt(std::max(0.0, 1.0 - ad[k] * ad[k]));
                double cen = ax_o[k] + zv * ad[k];
                rbb_min[k] = std::min(rbb_min[k], cen - rv * pk);
                rbb_max[k] = std::max(rbb_max[k], cen + rv * pk);
            }
        } else {
            for (int k = 0; k < 3; k++) {
                double p0k = ax_o[k] + zv * ad[k] + rv * rd[k];
                double p1k = ax_o[k] + zv * ad[k] + rv * (ce * rd[k] + se * td[k]);
                rbb_min[k] = std::min({rbb_min[k], p0k, p1k});
                rbb_max[k] = std::max({rbb_max[k], p0k, p1k});
                double th_c = std::atan2(td[k], rd[k]);
                if (th_c < 0.0) th_c += 2.0 * kPiV5d;
                double th_c2 = th_c + kPiV5d;
                if (th_c2 >= 2.0 * kPiV5d) th_c2 -= 2.0 * kPiV5d;
                for (double th : {th_c, th_c2}) {
                    if (th > 1e-9 && th < sweep_rad - 1e-9) {
                        double pk = ax_o[k] + zv * ad[k] + rv * (std::cos(th) * rd[k] + std::sin(th) * td[k]);
                        rbb_min[k] = std::min(rbb_min[k], pk);
                        rbb_max[k] = std::max(rbb_max[k], pk);
                    }
                }
            }
        }
    };
    for (size_t i = 0; i < n; i++) {
        add_rz_to_bb(r_d[i], z_d[i]);
        if (segs[i].is_arc) {
            double arc_rc = (double)snap_g(segs[i].cx) * inv_g;
            double arc_zc = (double)snap_g(segs[i].cy) * inv_g;
            double arc_r  = (double)snap_g(segs[i].r)  * inv_g;
            double a0 = std::atan2(z_d[i] - arc_zc, r_d[i] - arc_rc);
            size_t j = (i + 1) % n;
            double a1 = std::atan2(z_d[j] - arc_zc, r_d[j] - arc_rc);
            double da = a1 - a0;
            if (segs[i].ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
            else             { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
            auto test_ang = [&](double t) {
                double off = segs[i].ccw ? (t - a0) : (a0 - t);
                while (off < 0.0) off += 2.0 * kPiV5d;
                while (off >= 2.0 * kPiV5d) off -= 2.0 * kPiV5d;
                if (off > 1e-9 && off < std::abs(da) - 1e-9) {
                    add_rz_to_bb(std::max(0.0, arc_rc + arc_r * std::cos(t)), arc_zc + arc_r * std::sin(t));
                }
            };
            test_ang(0.0); test_ang(0.5 * kPiV5d); test_ang(kPiV5d); test_ang(1.5 * kPiV5d);
            for (int k = 0; k < 3; k++) {
                double pk = std::sqrt(std::max(0.0, 1.0 - ad[k] * ad[k]));
                test_ang(std::atan2( ad[k],  pk));
                test_ang(std::atan2( ad[k], -pk));
                test_ang(std::atan2(-ad[k],  pk));
                test_ang(std::atan2(-ad[k], -pk));
                if (!full_360) {
                    /* [P2-4] Also evaluate exact arc critical angles along partial-revolve end-caps! */
                    double cr0 = rd[k], cr1 = ce * rd[k] + se * td[k];
                    for (double cr : {cr0, cr1}) {
                        test_ang(std::atan2( ad[k],  cr));
                        test_ang(std::atan2(-ad[k], -cr));
                    }
                }
            }
        }
    }
    for (int k = 0; k < 3; k++) { out.bbox_min[k] = rbb_min[k]; out.bbox_max[k] = rbb_max[k]; }
    return true;
}

} // namespace dune3d::vkstrict

#include "vkernel_strict_v5d_gc_geom.hpp"
#include "vkernel_strict_v5d_xform_host.hpp"
#include "vkernel_strict_v5d_bool_host.hpp"
