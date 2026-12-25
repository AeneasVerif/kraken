/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Stage V5d-2 Strict Verified-Only Curved Analytic VKernel Host Layer
 * (`vkernel_strict_analytic.hpp`):
 * Drives live kernel-verified SysV x86-64:
 *   - `NativeBRepVKernelCurvedSsi`  (`leanqbe_brep_vkssi_*`)
 *   - `NativeBRepQuadricCsgProd`    (`leanqbe_brep_qcsg_*`)
 *   - `NativeBRepAnalyticTotal`     (`leanqbe_brep_atotal_*`)
 *   - `NativeBRepVKernelAnalyticBool` (`leanqbe_brep_vkab_*`)
 *   - `NativeBRepStepExportV3`      (`leanqbe_brep_stepv3_*`)
 *   - `NativeBRepStepVerify`        (`leanqbe_brep_step_verify_bytes --strict`)
 * Zero `brep_exact_core.c`, zero `src/srf/`, zero OpenCASCADE.
 */
#ifndef SOLVESPACE_VKERNEL_STRICT_ANALYTIC_HPP
#define SOLVESPACE_VKERNEL_STRICT_ANALYTIC_HPP

#include "vkernel_strict_core.hpp"

#include <array>
#include <map>
#include <tuple>

namespace slvs_vkstrict {

struct Vec3d {
    double x = 0.0, y = 0.0, z = 0.0;
    Vec3d operator+(const Vec3d &o) const { return {x + o.x, y + o.y, z + o.z}; }
    Vec3d operator-(const Vec3d &o) const { return {x - o.x, y - o.y, z - o.z}; }
    Vec3d operator*(double s) const { return {x * s, y * s, z * s}; }
    double dot(const Vec3d &o) const { return x * o.x + y * o.y + z * o.z; }
    Vec3d cross(const Vec3d &o) const {
        return {y * o.z - z * o.y, z * o.x - x * o.z, x * o.y - y * o.x};
    }
    double norm() const { return std::sqrt(x * x + y * y + z * z); }
    Vec3d unit() const {
        double n = norm();
        return (n > 1e-15) ? Vec3d{x / n, y / n, z / n} : Vec3d{0.0, 0.0, 0.0};
    }
};

inline int64_t s6_i64(double v) {
    if (!std::isfinite(v)) return 0LL;
    double sv = v * 1000000.0;
    if (!std::isfinite(sv) || std::fabs(sv) > 4.0e15) return 0LL;
    return static_cast<int64_t>(std::llround(sv));
}
inline uint64_t u6_u64(double v) {
    if (!std::isfinite(v) || v <= 0.0) return 0ULL;
    double sv = v * 1000000.0;
    if (!std::isfinite(sv) || sv > 4.0e15) return 0ULL;
    return static_cast<uint64_t>(std::llround(sv));
}
inline bool finite_v3d(const Vec3d &v) {
    return std::isfinite(v.x) && std::isfinite(v.y) && std::isfinite(v.z);
}
inline BrepStepV3Vec3 to_s6_vec3(const Vec3d &v) { return {s6_i64(v.x), s6_i64(v.y), s6_i64(v.z)}; }
inline Vec3d from_s6_vec3(const BrepStepV3Vec3 &v) {
    return {static_cast<double>(v.x_s) * 1e-6,
            static_cast<double>(v.y_s) * 1e-6,
            static_cast<double>(v.z_s) * 1e-6};
}

inline BrepStepV3Frame make_s6_frame(const Vec3d &orig, const Vec3d &ax, const Vec3d &ref_in) {
    Vec3d z = ax.unit();
    Vec3d r = ref_in - z * ref_in.dot(z);
    if (r.norm() < 1e-9) {
        Vec3d fb = (std::fabs(z.x) < 0.9) ? Vec3d{1.0, 0.0, 0.0} : Vec3d{0.0, 1.0, 0.0};
        r = z.cross(fb);
    }
    r = r.unit();
    return {to_s6_vec3(orig), to_s6_vec3(z), to_s6_vec3(r)};
}

/* 2D profile segment (exact line or circular arc) for analytic extrusion. */
struct AnalyticSeg2D {
    bool     is_arc = false;
    double   x0 = 0.0, y0 = 0.0;
    double   x1 = 0.0, y1 = 0.0;
    double   cx = 0.0, cy = 0.0;
    double   radius = 0.0;
    bool     ccw = true; /* arc sweep sense in 2D workplane (+u x +v) */
    uint32_t entity_id = 0u;
};

struct AnalyticLoop2D {
    bool                       is_hole = false;
    std::vector<AnalyticSeg2D> segs;
};

enum class AnalyticPrimKind : uint32_t {
    GENERAL = 0,
    BOX,
    CYLINDER,
    CONE_FRUSTUM,
    SPHERE,
    TORUS,
    EXTRUDE_2D
};

struct PocketOcc {
    AnalyticLoop2D loop;
    double         z0 = 0.0, z1 = 0.0;
};

struct AnalyticPrimMeta {
    AnalyticPrimKind            kind = AnalyticPrimKind::GENERAL;
    Vec3d                       orig{}, u_ax{1,0,0}, v_ax{0,1,0}, w_ax{0,0,1};
    double                      r1 = 0.0, r2 = 0.0;
    double                      z0 = 0.0, z1 = 0.0;
    double                      bmin[3] = {0,0,0}, bmax[3] = {0,0,0};
    std::vector<AnalyticLoop2D> profile_loops;
    /* Track 3D cap features & pocket z-intervals separately from 2D through-profile loops (P0-1, P0-A)! */
    bool                        has_3d_features = false;
    std::vector<AnalyticLoop2D> occupied_top;
    std::vector<AnalyticLoop2D> occupied_bot;
    std::vector<PocketOcc>      pockets_top;
    std::vector<PocketOcc>      pockets_bot;
    uint32_t                    top_entity = 0u, bot_entity = 0u;
};

struct AnalyticFaceMeta {
    uint32_t entity_id = 0u;
    uint32_t color_rgba = 0xFF80A0C0u;
};

/* Complete verified curved analytic solid backed by Stage V4b `BrepStepV3Desc` + V4a `VKernelAnalyticBool`. */
struct StrictAnalyticSolid {
    std::vector<BrepStepV3Vert>   verts;
    std::vector<BrepStepV3CtrlPt> ctrl_pts;
    std::vector<BrepStepV3Knot>   knots;
    std::vector<BrepStepV3Pt2>    pcurve_pts;
    std::vector<BrepStepV3Pcurve> pcurves;
    std::vector<BrepStepV3Edge>   edges;
    std::vector<BrepStepV3He>     hes;
    std::vector<BrepStepV3Loop>   loops;
    std::vector<BrepStepV3Face>   faces;
    std::vector<BrepStepV3Shell>  shells;
    std::vector<BrepStepV3Solid>  solids;
    std::vector<AnalyticFaceMeta> face_meta;
    AnalyticPrimMeta              meta{};
    double                        exact_volume = 0.0;
    uint32_t                      default_color_rgba = 0xFF80A0C0u;

    /* Optional verified VKernelAnalyticBool integer-grid backing (when surfaces fit |c| <= 16384). */
    bool                      has_vkab_grid = false;
    uint64_t                  vkab_coord_scale = 1000000ULL;
    std::vector<BrepVkabSurf> vkab_surfs;
    std::vector<BrepVkabFace> vkab_faces;

    bool valid() const {
        return !verts.empty() && !edges.empty() && !hes.empty()
            && !loops.empty() && !faces.empty() && !shells.empty() && !solids.empty();
    }

    void clear() {
        verts.clear(); ctrl_pts.clear(); knots.clear(); pcurve_pts.clear(); pcurves.clear();
        edges.clear(); hes.clear(); loops.clear(); faces.clear(); shells.clear(); solids.clear();
        face_meta.clear(); vkab_surfs.clear(); vkab_faces.clear();
        meta = {}; exact_volume = 0.0; has_vkab_grid = false;
    }

    uint32_t add_vert(const Vec3d &p) {
        uint32_t id = static_cast<uint32_t>(verts.size());
        verts.push_back({id, to_s6_vec3(p)});
        return id;
    }
    uint32_t add_vert_s6(int64_t x, int64_t y, int64_t z) {
        uint32_t id = static_cast<uint32_t>(verts.size());
        verts.push_back({id, {x, y, z}});
        return id;
    }

    uint32_t add_edge_line(uint32_t vs, uint32_t ve) {
        uint32_t id = static_cast<uint32_t>(edges.size());
        BrepStepV3Edge e{};
        e.geom_edge_id = id;
        e.curve_kind = BREP_STEPV3_CURVE_LINE;
        e.v_start = vs;
        e.v_end = ve;
        e.he_pos = 0xFFFFFFFFu;
        e.he_neg = 0xFFFFFFFFu;
        int64_t dx = verts[ve].pt.x_s - verts[vs].pt.x_s;
        int64_t dy = verts[ve].pt.y_s - verts[vs].pt.y_s;
        int64_t dz = verts[ve].pt.z_s - verts[vs].pt.z_s;
        int64_t mx = std::max({std::llabs(dx), std::llabs(dy), std::llabs(dz)});
        while (mx > BREP_STEPV3_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; mx /= 2; }
        if (dx == 0 && dy == 0 && dz == 0) dx = 1;
        e.frame.orig = verts[vs].pt;
        e.frame.ax = {dx, dy, dz};
        e.frame.ref_dir = {0, 0, 0};
        e.param0_s = 1000000ULL;
        edges.push_back(e);
        return id;
    }

    uint32_t add_edge_circle(uint32_t vs, uint32_t ve, const BrepStepV3Frame &fr, uint64_t rad_s6) {
        uint32_t id = static_cast<uint32_t>(edges.size());
        BrepStepV3Edge e{};
        e.geom_edge_id = id;
        e.curve_kind = BREP_STEPV3_CURVE_CIRCLE;
        e.v_start = vs;
        e.v_end = ve;
        e.he_pos = 0xFFFFFFFFu;
        e.he_neg = 0xFFFFFFFFu;
        e.frame = fr;
        e.param0_s = std::max<uint64_t>(rad_s6, 1ULL);
        edges.push_back(e);
        return id;
    }

    uint32_t add_edge_ellipse(uint32_t vs, uint32_t ve, const BrepStepV3Frame &fr,
                              uint64_t a_s6, uint64_t b_s6) {
        uint32_t id = static_cast<uint32_t>(edges.size());
        BrepStepV3Edge e{};
        e.geom_edge_id = id;
        e.curve_kind = BREP_STEPV3_CURVE_ELLIPSE;
        e.v_start = vs;
        e.v_end = ve;
        e.he_pos = 0xFFFFFFFFu;
        e.he_neg = 0xFFFFFFFFu;
        e.frame = fr;
        e.param0_s = a_s6;
        e.param1_s = b_s6;
        edges.push_back(e);
        return id;
    }

    uint32_t add_edge_bspline(uint32_t vs, uint32_t ve, uint32_t kind, uint32_t deg,
                              const BrepStepV3CtrlPt *cpts, uint32_t nc,
                              const BrepStepV3Knot *kns, uint32_t nk) {
        uint32_t id = static_cast<uint32_t>(edges.size());
        BrepStepV3Edge e{};
        e.geom_edge_id = id;
        e.curve_kind = kind;
        e.v_start = vs;
        e.v_end = ve;
        e.he_pos = 0xFFFFFFFFu;
        e.he_neg = 0xFFFFFFFFu;
        e.bs_deg = deg;
        e.bs_ctrl_st = static_cast<uint32_t>(ctrl_pts.size());
        e.bs_ctrl_cnt = nc;
        e.bs_knot_st = static_cast<uint32_t>(knots.size());
        e.bs_knot_cnt = nk;
        for (uint32_t i = 0; i < nc; i++) ctrl_pts.push_back(cpts[i]);
        for (uint32_t i = 0; i < nk; i++) knots.push_back(kns[i]);
        edges.push_back(e);
        return id;
    }

    void add_edge_pcurve(uint32_t eid, uint32_t fid, uint32_t deg,
                         const BrepStepV3Pt2 *pts, uint32_t np,
                         const BrepStepV3Knot *kns, uint32_t nk) {
        BrepStepV3Edge &e = edges[eid];
        uint32_t pid = static_cast<uint32_t>(pcurves.size());
        if (e.pc_cnt == 0u) e.pc_start = pid;
        e.pc_cnt++;
        BrepStepV3Pcurve pc{};
        pc.face_id = fid;
        pc.deg = deg;
        pc.pt_start = static_cast<uint32_t>(pcurve_pts.size());
        pc.pt_cnt = np;
        pc.knot_start = static_cast<uint32_t>(knots.size());
        pc.knot_cnt = nk;
        for (uint32_t i = 0; i < np; i++) pcurve_pts.push_back(pts[i]);
        for (uint32_t i = 0; i < nk; i++) knots.push_back(kns[i]);
        pcurves.push_back(pc);
    }

    uint32_t begin_solid() {
        uint32_t sid = static_cast<uint32_t>(solids.size());
        solids.push_back({sid, static_cast<uint32_t>(shells.size()), 0u, 0u});
        return sid;
    }

    uint32_t begin_shell(uint32_t is_void = 0u) {
        uint32_t sol_id = static_cast<uint32_t>(solids.size() - 1u);
        uint32_t sh_id = static_cast<uint32_t>(shells.size());
        shells.push_back({sh_id, sol_id, is_void, static_cast<uint32_t>(faces.size()), 0u, 0u, 0ULL});
        solids[sol_id].shell_cnt++;
        return sh_id;
    }

    /* Multi-loop face builder: loops_signed[0] is outer loop (is_outer=1), loops_signed[1..] are inner holes.
     * Signed edge encoding: +(eid+1) -> sense=1 (.T.), -(eid+1) -> sense=0 (.F.). */
    uint32_t add_face_loops(uint32_t surf_kind, uint32_t orient,
                            const BrepStepV3Frame &fr, uint64_t r_maj_s, uint64_t r_min_s,
                            const std::vector<std::vector<int>> &loops_signed,
                            uint32_t entity_id = 0u, uint32_t color_rgba = 0u) {
        uint32_t sh_id = static_cast<uint32_t>(shells.size() - 1u);
        uint32_t fid = static_cast<uint32_t>(faces.size());
        BrepStepV3Face f{};
        f.face_id = fid;
        f.shell_id = sh_id;
        f.surf_kind = surf_kind;
        f.orient = orient;
        f.loop_start = static_cast<uint32_t>(loops.size());
        f.loop_cnt = static_cast<uint32_t>(loops_signed.size());
        f.frame = fr;
        f.r_major_s = r_maj_s;
        f.r_minor_s = r_min_s;
        faces.push_back(f);
        face_meta.push_back({entity_id, color_rgba ? color_rgba : default_color_rgba});
        shells[sh_id].face_cnt++;

        for (size_t li = 0; li < loops_signed.size(); li++) {
            const auto &se_vec = loops_signed[li];
            uint32_t lid = static_cast<uint32_t>(loops.size());
            uint32_t he_st = static_cast<uint32_t>(hes.size());
            uint32_t n_se = static_cast<uint32_t>(se_vec.size());
            loops.push_back({he_st, n_se, (li == 0) ? 1u : 0u, fid});
            for (uint32_t k = 0; k < n_se; k++) {
                int se = se_vec[k];
                uint32_t eid = static_cast<uint32_t>((se > 0 ? se : -se) - 1);
                uint32_t sense = (se > 0) ? 1u : 0u;
                BrepStepV3He h{};
                h.geom_edge_id = eid;
                h.sense = sense;
                h.loop_id = lid;
                h.twin = 0xFFFFFFFFu;
                h.next = he_st + ((k + 1u < n_se) ? (k + 1u) : 0u);
                h.prev = he_st + ((k == 0u) ? (n_se - 1u) : (k - 1u));
                h.shell_id = sh_id;
                hes.push_back(h);
            }
        }
        return fid;
    }

    uint32_t add_face_1loop(uint32_t surf_kind, uint32_t orient,
                            const BrepStepV3Frame &fr, uint64_t r_maj_s, uint64_t r_min_s,
                            const std::vector<int> &signed_edges,
                            uint32_t entity_id = 0u, uint32_t color_rgba = 0u) {
        return add_face_loops(surf_kind, orient, fr, r_maj_s, r_min_s,
                              {signed_edges}, entity_id, color_rgba);
    }

    bool finalize_twins(std::string &err) {
        for (auto &e : edges) { e.he_pos = 0xFFFFFFFFu; e.he_neg = 0xFFFFFFFFu; }
        for (uint32_t h = 0; h < static_cast<uint32_t>(hes.size()); h++) {
            uint32_t eid = hes[h].geom_edge_id;
            if (eid >= edges.size()) return fail(err, "invalid edge_id in HE");
            if (hes[h].sense == 1u) {
                if (edges[eid].he_pos != 0xFFFFFFFFu) return fail(err, "duplicate +HE on edge");
                edges[eid].he_pos = h;
            } else {
                if (edges[eid].he_neg != 0xFFFFFFFFu) return fail(err, "duplicate -HE on edge");
                edges[eid].he_neg = h;
            }
        }
        for (uint32_t e = 0; e < static_cast<uint32_t>(edges.size()); e++) {
            uint32_t hp = edges[e].he_pos, hn = edges[e].he_neg;
            if (hp >= hes.size() || hn >= hes.size()) {
                return fail(err, "unpaired naked edge " + std::to_string(e));
            }
            hes[hp].twin = hn;
            hes[hn].twin = hp;
        }
        if (face_meta.size() < faces.size()) {
            face_meta.resize(faces.size(), {0u, default_color_rgba});
        }
        return true;
    }

    BrepStepV3Desc make_desc(uint64_t flags) const {
        BrepStepV3Desc d{};
        d.verts = verts.empty() ? nullptr : verts.data();
        d.n_verts = verts.size();
        d.ctrl_pts = ctrl_pts.empty() ? nullptr : ctrl_pts.data();
        d.n_ctrl_pts = ctrl_pts.size();
        d.knots = knots.empty() ? nullptr : knots.data();
        d.n_knots = knots.size();
        d.pcurve_pts = pcurve_pts.empty() ? nullptr : pcurve_pts.data();
        d.n_pcurve_pts = pcurve_pts.size();
        d.pcurves = pcurves.empty() ? nullptr : pcurves.data();
        d.n_pcurves = pcurves.size();
        d.edges = edges.empty() ? nullptr : edges.data();
        d.n_edges = edges.size();
        d.hes = hes.empty() ? nullptr : hes.data();
        d.n_hes = hes.size();
        d.loops = loops.empty() ? nullptr : loops.data();
        d.n_loops = loops.size();
        d.faces = faces.empty() ? nullptr : faces.data();
        d.n_faces = faces.size();
        d.shells = shells.empty() ? nullptr : shells.data();
        d.n_shells = shells.size();
        d.solids = solids.empty() ? nullptr : solids.data();
        d.n_solids = solids.size();
        d.flags = flags;
        return d;
    }

    void recompute_bbox() {
        if (verts.empty()) return;
        Vec3d p0 = from_s6_vec3(verts[0].pt);
        meta.bmin[0] = meta.bmax[0] = p0.x;
        meta.bmin[1] = meta.bmax[1] = p0.y;
        meta.bmin[2] = meta.bmax[2] = p0.z;
        for (const auto &v : verts) {
            Vec3d p = from_s6_vec3(v.pt);
            meta.bmin[0] = std::min(meta.bmin[0], p.x); meta.bmax[0] = std::max(meta.bmax[0], p.x);
            meta.bmin[1] = std::min(meta.bmin[1], p.y); meta.bmax[1] = std::max(meta.bmax[1], p.y);
            meta.bmin[2] = std::min(meta.bmin[2], p.z); meta.bmax[2] = std::max(meta.bmax[2], p.z);
        }
        /* Expand conservatively for curved circle/ellipse bulges ONLY perpendicular to axis (P0-2),
         * plus sphere/torus extents. */
        for (const auto &e : edges) {
            if (e.curve_kind == BREP_STEPV3_CURVE_CIRCLE || e.curve_kind == BREP_STEPV3_CURVE_ELLIPSE) {
                Vec3d o = from_s6_vec3(e.frame.orig);
                Vec3d ax = from_s6_vec3(e.frame.ax).unit();
                double rad = static_cast<double>(std::max(e.param0_s, e.param1_s)) * 1e-6;
                double ex = rad * std::sqrt(std::max(0.0, 1.0 - ax.x * ax.x));
                double ey = rad * std::sqrt(std::max(0.0, 1.0 - ax.y * ax.y));
                double ez = rad * std::sqrt(std::max(0.0, 1.0 - ax.z * ax.z));
                meta.bmin[0] = std::min(meta.bmin[0], o.x - ex);
                meta.bmax[0] = std::max(meta.bmax[0], o.x + ex);
                meta.bmin[1] = std::min(meta.bmin[1], o.y - ey);
                meta.bmax[1] = std::max(meta.bmax[1], o.y + ey);
                meta.bmin[2] = std::min(meta.bmin[2], o.z - ez);
                meta.bmax[2] = std::max(meta.bmax[2], o.z + ez);
            }
        }
        for (const auto &f : faces) {
            if (f.surf_kind == BREP_STEPV3_SURF_SPHERE || f.surf_kind == BREP_STEPV3_SURF_TORUS) {
                Vec3d o = from_s6_vec3(f.frame.orig);
                double rad = static_cast<double>(f.r_major_s + f.r_minor_s) * 1e-6;
                meta.bmin[0] = std::min(meta.bmin[0], o.x - rad);
                meta.bmax[0] = std::max(meta.bmax[0], o.x + rad);
                meta.bmin[1] = std::min(meta.bmin[1], o.y - rad);
                meta.bmax[1] = std::max(meta.bmax[1], o.y + rad);
                meta.bmin[2] = std::min(meta.bmin[2], o.z - rad);
                meta.bmax[2] = std::max(meta.bmax[2], o.z + rad);
            }
        }
    }
};

/* Validate StrictAnalyticSolid via all 6 verified Stage V4b StepExportV3 validators on x86-64 silicon. */
inline bool validate_analytic_solid_x64(const StrictAnalyticSolid &sol, uint64_t step_flags,
                                        std::string &err) {
    if (!sol.valid()) return fail(err, "empty analytic solid");
    BrepStepV3Desc desc = sol.make_desc(step_flags);
    count_x64(6ULL);
    if (leanqbe_brep_stepv3_validate_counts_verts(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_counts_verts failed");
    if (leanqbe_brep_stepv3_validate_edges_pcurves(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_edges_pcurves failed");
    if (leanqbe_brep_stepv3_validate_faces(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_faces failed");
    if (leanqbe_brep_stepv3_validate_shells_solids(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_shells_solids failed");
    if (leanqbe_brep_stepv3_validate_loops(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_loops failed");
    if (leanqbe_brep_stepv3_validate_twins(&desc) != BREP_STEPV3_OK)
        return fail(err, "StepExportV3 validate_twins failed");
    if (sol.has_vkab_grid && !sol.vkab_surfs.empty() && sol.vkab_faces.size() == sol.faces.size()) {
        BrepVkabShellHdr hdr{
            sol.verts.size(), sol.vkab_surfs.size(), sol.ctrl_pts.size(), sol.knots.size(),
            sol.pcurve_pts.size(), sol.pcurves.size(), sol.edges.size(), sol.hes.size(),
            sol.loops.size(), sol.vkab_faces.size(), sol.shells.size(), sol.solids.size(),
            sol.vkab_coord_scale, 0ULL
        };
        BrepVkabShellBufs bufs{
            sol.verts.data(), sol.verts.size(),
            sol.vkab_surfs.data(), sol.vkab_surfs.size(),
            sol.ctrl_pts.empty() ? nullptr : sol.ctrl_pts.data(), sol.ctrl_pts.size(),
            sol.knots.empty() ? nullptr : sol.knots.data(), sol.knots.size(),
            sol.pcurve_pts.empty() ? nullptr : sol.pcurve_pts.data(), sol.pcurve_pts.size(),
            sol.pcurves.empty() ? nullptr : sol.pcurves.data(), sol.pcurves.size(),
            sol.edges.data(), sol.edges.size(),
            sol.hes.data(), sol.hes.size(),
            sol.loops.data(), sol.loops.size(),
            sol.vkab_faces.data(), sol.vkab_faces.size(),
            sol.shells.data(), sol.shells.size(),
            sol.solids.data(), sol.solids.size()
        };
        count_x64();
        if (leanqbe_brep_vkab_check_shell_watertight(&hdr, &bufs) != BREP_VKAB_OK) {
            return fail(err, "VKernelAnalyticBool check_shell_watertight failed");
        }
    }
    return true;
}

inline bool export_analytic_step_v3_bytes(const StrictAnalyticSolid &sol, uint64_t step_flags,
                                          std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!validate_analytic_solid_x64(sol, step_flags, err)) return false;
    BrepStepV3Desc desc = sol.make_desc(step_flags);
    size_t cap = std::max<size_t>(sol.hes.size() * 512 + sol.ctrl_pts.size() * 128 + 32768, 131072);
    uint64_t out_len = 0ULL;
    for (int att = 0; att < 8; att++, cap *= 2, out_len = 0ULL) {
        out_bytes.resize(cap);
        count_x64();
        uint64_t rc = leanqbe_brep_stepv3_export(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_STEPV3_OK && out_len > 100ULL && out_len <= cap) {
            out_bytes.resize(static_cast<size_t>(out_len));
            break;
        }
        if (rc != BREP_STEPV3_ERR_CAPACITY) {
            return fail(err, "StepExportV3 export failed (rc=" + std::to_string(rc) + ")");
        }
    }
    if (!out_len) return fail(err, "StepExportV3 buffer exhausted");
    uint64_t v_err = 999ULL;
    return verify_step_bytes_strict(out_bytes.data(), out_bytes.size(), v_err, err);
}

inline bool export_analytic_step_v3_file(const StrictAnalyticSolid &sol,
                                         const std::filesystem::path &path,
                                         uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_analytic_step_v3_bytes(sol, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

inline bool build_analytic_extrude_2d(const Vec3d &orig, const Vec3d &u_ax, const Vec3d &v_ax,
                                      const Vec3d &n_ax, double z0_in, double z1_in,
                                      const std::vector<AnalyticLoop2D> &raw_loops,
                                      uint32_t bot_entity, uint32_t top_entity,
                                      uint32_t color_rgba,
                                      StrictAnalyticSolid &out, std::string &err);

/* Convert a verified StrictPolyShell into a StrictAnalyticSolid (exact planar StepExportV3 + VKernelAnalyticBool). */
inline bool poly_shell_to_analytic_solid(const StrictPolyShell &sh,
                                         uint32_t default_color,
                                         StrictAnalyticSolid &out,
                                         std::string &err) {
    if (!check_shell_wf(sh)) return fail(err, "cannot convert invalid poly shell to analytic solid");
    out.clear();
    out.default_color_rgba = default_color;
    std::vector<StrictPolyShell> comps;
    if (!split_shell_components(sh, comps, err)) return false;

    for (const auto &comp : comps) {
        out.begin_solid();
        out.begin_shell(0u);
        uint32_t vbase = static_cast<uint32_t>(out.verts.size());
        for (uint64_t i = 0; i < comp.hdr.n_verts; i++) {
            double x = 0.0, y = 0.0, z = 0.0;
            vert_to_double(comp, i, x, y, z);
            out.add_vert({x, y, z});
        }
        /* Deduplicate undirected edges by half-edge pair min(h, twin). */
        std::vector<int> he_signed(static_cast<size_t>(comp.hdr.n_hes), 0);
        for (uint64_t h = 0; h < comp.hdr.n_hes; h++) {
            uint64_t tw = comp.hes[static_cast<size_t>(h)].twin;
            if (h < tw) {
                uint32_t vs = vbase + static_cast<uint32_t>(comp.hes[static_cast<size_t>(h)].v0);
                uint32_t ve = vbase + static_cast<uint32_t>(comp.hes[static_cast<size_t>(h)].v1);
                if (vs == ve) return fail(err, "degenerate zero-length edge in poly->analytic");
                uint32_t eid = out.add_edge_line(vs, ve);
                he_signed[static_cast<size_t>(h)]  =  static_cast<int>(eid + 1u);
                he_signed[static_cast<size_t>(tw)] = -static_cast<int>(eid + 1u);
            }
        }
        for (uint64_t f = 0; f < comp.hdr.n_faces; f++) {
            const VkPolyFace &fc = comp.faces[static_cast<size_t>(f)];
            const VkPolySurf &sf = comp.surfs[static_cast<size_t>(fc.surf_id)];
            Vec3d n{static_cast<double>(sf.p0), static_cast<double>(sf.p1), static_cast<double>(sf.p2)};
            if (sf.orient < 0LL) n = n * -1.0;
            n = n.unit();
            const VkPolyLoop &outer_lp = comp.loops[static_cast<size_t>(fc.first_loop)];
            Vec3d p0 = from_s6_vec3(out.verts[vbase + static_cast<size_t>(comp.hes[static_cast<size_t>(outer_lp.first_he)].v0)].pt);
            Vec3d p1 = from_s6_vec3(out.verts[vbase + static_cast<size_t>(comp.hes[static_cast<size_t>(outer_lp.first_he)].v1)].pt);
            BrepStepV3Frame fr = make_s6_frame(p0, n, p1 - p0);
            std::vector<std::vector<int>> lps;
            for (uint64_t lk = 0; lk < fc.n_loops; lk++) {
                const VkPolyLoop &lp = comp.loops[static_cast<size_t>(fc.first_loop + lk)];
                std::vector<int> se;
                se.reserve(static_cast<size_t>(lp.n_hes));
                uint64_t cur = lp.first_he;
                for (uint64_t hk = 0; hk < lp.n_hes; hk++, cur = comp.hes[static_cast<size_t>(cur)].next) {
                    se.push_back(he_signed[static_cast<size_t>(cur)]);
                }
                lps.push_back(std::move(se));
            }
            out.add_face_loops(BREP_STEPV3_SURF_PLANE, 1u, fr, 0ULL, 0ULL,
                               lps, static_cast<uint32_t>(fc.topo_tag), default_color);
        }
    }
    if (!out.finalize_twins(err)) return false;
    out.exact_volume = poly_shell_signed_volume(sh);
    out.recompute_bbox();
    /* Tag certified axis-aligned boxes so BOX - SPHERE BREP_WITH_VOIDS stays geometrically certified! */
    if (comps.size() == 1u && comps[0].hdr.n_faces == 6ULL && comps[0].hdr.n_verts == 8ULL) {
        bool all_axis_planes = true;
        for (uint64_t f = 0; f < comps[0].hdr.n_faces; f++) {
            const VkPolySurf &sf = comps[0].surfs[static_cast<size_t>(comps[0].faces[static_cast<size_t>(f)].surf_id)];
            int nz = (sf.p0 != 0) + (sf.p1 != 0) + (sf.p2 != 0);
            if (nz != 1) { all_axis_planes = false; break; }
        }
        double box_v = (out.meta.bmax[0] - out.meta.bmin[0])
                     * (out.meta.bmax[1] - out.meta.bmin[1])
                     * (out.meta.bmax[2] - out.meta.bmin[2]);
        if (all_axis_planes && box_v > 1e-9 && std::fabs(out.exact_volume - box_v) / box_v < 1e-5) {
            /* Rebuild as canonical axis-aligned BOX with face 0=-Z, face 1=+Z and exact profile_loops! */
            double x0 = out.meta.bmin[0], y0 = out.meta.bmin[1], z0 = out.meta.bmin[2];
            double x1 = out.meta.bmax[0], y1 = out.meta.bmax[1], z1 = out.meta.bmax[2];
            AnalyticLoop2D blp;
            blp.is_hole = false;
            blp.segs = {
                {false, x0, y0, x1, y0, 0, 0, 0, true, 0u},
                {false, x1, y0, x1, y1, 0, 0, 0, true, 0u},
                {false, x1, y1, x0, y1, 0, 0, 0, true, 0u},
                {false, x0, y1, x0, y0, 0, 0, 0, true, 0u}
            };
            StrictAnalyticSolid canon_box;
            std::string berr;
            if (build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, z0, z1, {blp},
                                          0u, 0u, default_color, canon_box, berr)) {
                canon_box.meta.kind = AnalyticPrimKind::BOX;
                out = std::move(canon_box);
                return true;
            }
            out.meta.kind = AnalyticPrimKind::BOX;
        }
    }
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* Merge disjoint analytic solid B into A (multi-solid ABSR) or as inner void cavity (is_void_into_solid0=true). */
inline bool merge_analytic_solids(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                  bool as_void_cavity, StrictAnalyticSolid &out, std::string &err) {
    if (!a.valid() || !b.valid()) return fail(err, "cannot merge empty analytic solid");
    if (as_void_cavity && (a.solids.size() != 1u || b.shells.size() != 1u)) {
        return fail(err, "void cavity merge requires 1 host solid and 1 cavity shell");
    }
    out = a;
    out.has_vkab_grid = false;
    out.meta.kind = AnalyticPrimKind::GENERAL;
    const uint32_t v_off  = static_cast<uint32_t>(out.verts.size());
    const uint32_t c_off  = static_cast<uint32_t>(out.ctrl_pts.size());
    const uint32_t k_off  = static_cast<uint32_t>(out.knots.size());
    const uint32_t p2_off = static_cast<uint32_t>(out.pcurve_pts.size());
    const uint32_t pc_off = static_cast<uint32_t>(out.pcurves.size());
    const uint32_t e_off  = static_cast<uint32_t>(out.edges.size());
    const uint32_t h_off  = static_cast<uint32_t>(out.hes.size());
    const uint32_t l_off  = static_cast<uint32_t>(out.loops.size());
    const uint32_t f_off  = static_cast<uint32_t>(out.faces.size());
    const uint32_t sh_off = static_cast<uint32_t>(out.shells.size());
    const uint32_t so_off = static_cast<uint32_t>(out.solids.size());

    for (auto v : b.verts) { v.geom_vert_id += v_off; out.verts.push_back(v); }
    for (auto c : b.ctrl_pts) out.ctrl_pts.push_back(c);
    for (auto k : b.knots) out.knots.push_back(k);
    for (auto p : b.pcurve_pts) out.pcurve_pts.push_back(p);
    for (auto pc : b.pcurves) {
        pc.face_id += f_off; pc.pt_start += p2_off; pc.knot_start += k_off;
        out.pcurves.push_back(pc);
    }
    for (auto e : b.edges) {
        e.geom_edge_id += e_off; e.v_start += v_off; e.v_end += v_off;
        e.he_pos += h_off; e.he_neg += h_off;
        if (e.bs_ctrl_cnt > 0u) e.bs_ctrl_st += c_off;
        if (e.bs_knot_cnt > 0u) e.bs_knot_st += k_off;
        if (e.pc_cnt > 0u) e.pc_start += pc_off;
        out.edges.push_back(e);
    }
    for (auto h : b.hes) {
        h.geom_edge_id += e_off; h.loop_id += l_off;
        h.twin += h_off; h.next += h_off; h.prev += h_off; h.shell_id += sh_off;
        out.hes.push_back(h);
    }
    for (auto l : b.loops) { l.he_start += h_off; l.face_id += f_off; out.loops.push_back(l); }
    for (auto f : b.faces) { f.face_id += f_off; f.shell_id += sh_off; f.loop_start += l_off; out.faces.push_back(f); }
    for (auto fm : b.face_meta) out.face_meta.push_back(fm);
    if (as_void_cavity) {
        BrepStepV3Shell sh = b.shells[0];
        sh.shell_id = sh_off;
        sh.solid_id = 0u;
        sh.is_void = 1u; /* AIC 514 WR5 ORIENTED_CLOSED_SHELL('',*,#c,.F.)! */
        sh.face_start += f_off;
        out.shells.push_back(sh);
        out.solids[0].shell_cnt++;
        out.exact_volume = std::max(0.0, a.exact_volume - b.exact_volume);
    } else {
        for (auto sh : b.shells) {
            sh.shell_id += sh_off; sh.solid_id += so_off; sh.face_start += f_off;
            out.shells.push_back(sh);
        }
        for (auto so : b.solids) {
            so.solid_id += so_off; so.shell_start += sh_off;
            out.solids.push_back(so);
        }
        out.exact_volume = a.exact_volume + b.exact_volume;
    }
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* Rigid-transform a StrictAnalyticSolid (for linear/polar step-and-repeat of curved solids!). */
inline bool transform_analytic_solid(const StrictAnalyticSolid &src,
                                     const double R[3][3], const Vec3d &t,
                                     StrictAnalyticSolid &out, std::string &err) {
    if (!src.valid()) return fail(err, "cannot transform invalid analytic solid");
    auto xpt = [&](const BrepStepV3Vec3 &p) -> BrepStepV3Vec3 {
        Vec3d v = from_s6_vec3(p);
        Vec3d q{R[0][0]*v.x + R[0][1]*v.y + R[0][2]*v.z + t.x,
                R[1][0]*v.x + R[1][1]*v.y + R[1][2]*v.z + t.y,
                R[2][0]*v.x + R[2][1]*v.y + R[2][2]*v.z + t.z};
        return to_s6_vec3(q);
    };
    auto xdir = [&](const BrepStepV3Vec3 &d) -> BrepStepV3Vec3 {
        Vec3d v = from_s6_vec3(d);
        Vec3d q{R[0][0]*v.x + R[0][1]*v.y + R[0][2]*v.z,
                R[1][0]*v.x + R[1][1]*v.y + R[1][2]*v.z,
                R[2][0]*v.x + R[2][1]*v.y + R[2][2]*v.z};
        return to_s6_vec3(q);
    };
    out = src;
    out.has_vkab_grid = false;
    out.meta.kind = AnalyticPrimKind::GENERAL;
    for (auto &v : out.verts) v.pt = xpt(v.pt);
    for (auto &c : out.ctrl_pts) c.pt = xpt(c.pt);
    for (auto &e : out.edges) {
        if (e.curve_kind == BREP_STEPV3_CURVE_LINE) {
            e.frame.orig = out.verts[e.v_start].pt;
            int64_t dx = out.verts[e.v_end].pt.x_s - out.verts[e.v_start].pt.x_s;
            int64_t dy = out.verts[e.v_end].pt.y_s - out.verts[e.v_start].pt.y_s;
            int64_t dz = out.verts[e.v_end].pt.z_s - out.verts[e.v_start].pt.z_s;
            int64_t mx = std::max({std::llabs(dx), std::llabs(dy), std::llabs(dz)});
            while (mx > BREP_STEPV3_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; mx /= 2; }
            e.frame.ax = {dx, dy, dz};
        } else if (e.curve_kind == BREP_STEPV3_CURVE_CIRCLE || e.curve_kind == BREP_STEPV3_CURVE_ELLIPSE) {
            e.frame.orig = xpt(e.frame.orig);
            e.frame.ax = xdir(e.frame.ax);
            e.frame.ref_dir = xdir(e.frame.ref_dir);
        }
    }
    for (auto &f : out.faces) {
        f.frame.orig = xpt(f.frame.orig);
        f.frame.ax = xdir(f.frame.ax);
        f.frame.ref_dir = xdir(f.frame.ref_dir);
    }
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* ============================================================================
 * 2. Exact Analytic Extrusion (Multi-Loop LINE + Circular ARC/CIRCLE)
 * ============================================================================ */

inline double compute_analytic_loop_signed_area(const AnalyticLoop2D &lp) {
    double area = 0.0;
    for (const auto &s : lp.segs) {
        if (!s.is_arc) {
            area += 0.5 * (s.x0 * s.y1 - s.x1 * s.y0);
        } else {
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double da = a1 - a0;
            if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
            else       { while (da >= -1e-12) da -= 2.0 * kPi; }
            /* Chord trapezoid + signed circular segment area. */
            area += 0.5 * (s.x0 * s.y1 - s.x1 * s.y0);
            area += 0.5 * s.radius * s.radius * (da - std::sin(da));
        }
    }
    return area;
}

/* Split any arc with |sweep| >= pi - 0.05 rad into 2 arcs so every STEP CIRCLE edge is strictly < pi. */
inline std::vector<AnalyticSeg2D> split_large_arcs(const std::vector<AnalyticSeg2D> &in_segs) {
    std::vector<AnalyticSeg2D> out;
    out.reserve(in_segs.size() * 2);
    for (const auto &s : in_segs) {
        if (!s.is_arc) {
            out.push_back(s);
            continue;
        }
        double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
        double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
        double da = a1 - a0;
        if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
        else       { while (da >= -1e-12) da -= 2.0 * kPi; }
        int n_sub = (std::fabs(da) > kPi - 0.05) ? 2 : 1;
        if (std::fabs(da) > 1.9 * kPi) n_sub = 4;
        for (int k = 0; k < n_sub; k++) {
            double t0 = a0 + da * (static_cast<double>(k) / n_sub);
            double t1 = a0 + da * (static_cast<double>(k + 1) / n_sub);
            AnalyticSeg2D sub = s;
            sub.x0 = (k == 0) ? s.x0 : (s.cx + s.radius * std::cos(t0));
            sub.y0 = (k == 0) ? s.y0 : (s.cy + s.radius * std::sin(t0));
            sub.x1 = (k + 1 == n_sub) ? s.x1 : (s.cx + s.radius * std::cos(t1));
            sub.y1 = (k + 1 == n_sub) ? s.y1 : (s.cy + s.radius * std::sin(t1));
            out.push_back(sub);
        }
    }
    return out;
}

/* Exact 2D segment/arc distance and verified earclip_face_2d cap validation helpers (P0-B, P1-5, P2-A). */
inline double pt_seg_dist_2d(double px, double py, double ax, double ay, double bx, double by) {
    double dx = bx - ax, dy = by - ay, l2 = dx * dx + dy * dy;
    double t = (l2 > 1e-18) ? std::clamp(((px - ax) * dx + (py - ay) * dy) / l2, 0.0, 1.0) : 0.0;
    return std::hypot(px - (ax + t * dx), py - (ay + t * dy));
}

inline double seg_seg_dist_2d(double ax, double ay, double bx, double by,
                              double cx, double cy, double dx, double dy) {
    auto cr = [](double ux, double uy, double vx, double vy) { return ux * vy - uy * vx; };
    double o1 = cr(bx - ax, by - ay, cx - ax, cy - ay);
    double o2 = cr(bx - ax, by - ay, dx - ax, dy - ay);
    double o3 = cr(dx - cx, dy - cy, ax - cx, ay - cy);
    double o4 = cr(dx - cx, dy - cy, bx - cx, by - cy);
    if (o1 * o2 < 0.0 && o3 * o4 < 0.0) return 0.0;
    return std::min({pt_seg_dist_2d(ax, ay, cx, cy, dx, dy),
                     pt_seg_dist_2d(bx, by, cx, cy, dx, dy),
                     pt_seg_dist_2d(cx, cy, ax, ay, bx, by),
                     pt_seg_dist_2d(dx, dy, ax, ay, bx, by)});
}

inline double seg_arc_dist_2d(double ax, double ay, double bx, double by, const AnalyticSeg2D &s) {
    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
    double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
    double da = a1 - a0;
    if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
    else       { while (da >= -1e-12) da -= 2.0 * kPi; }
    auto ang_on_arc = [&](double ang) -> bool {
        double d = s.ccw ? (ang - a0) : (a0 - ang);
        while (d < 0.0) d += 2.0 * kPi;
        while (d >= 2.0 * kPi) d -= 2.0 * kPi;
        double span = std::fabs(da);
        return (d <= span + 1e-9) || (2.0 * kPi - d <= 1e-9);
    };
    double ux = bx - ax, uy = by - ay, fx = ax - s.cx, fy = ay - s.cy;
    double qa = ux * ux + uy * uy;
    if (qa > 1e-18) {
        double qb = 2.0 * (fx * ux + fy * uy);
        double qc = fx * fx + fy * fy - s.radius * s.radius;
        double disc = qb * qb - 4.0 * qa * qc;
        if (disc >= -1e-12) {
            double sq = std::sqrt(std::max(0.0, disc));
            double ts[2] = {(-qb - sq) / (2.0 * qa), (-qb + sq) / (2.0 * qa)};
            for (double t : ts) {
                if (t >= -1e-9 && t <= 1.0 + 1e-9) {
                    double tc = std::clamp(t, 0.0, 1.0);
                    double px = ax + tc * ux, py = ay + tc * uy;
                    if (ang_on_arc(std::atan2(py - s.cy, px - s.cx))) return 0.0;
                }
            }
        }
    }
    double best = std::min(pt_seg_dist_2d(s.x0, s.y0, ax, ay, bx, by),
                           pt_seg_dist_2d(s.x1, s.y1, ax, ay, bx, by));
    auto check_pt = [&](double px, double py) {
        double d = std::hypot(px - s.cx, py - s.cy);
        if (d > 1e-12 && ang_on_arc(std::atan2(py - s.cy, px - s.cx))) {
            best = std::min(best, std::fabs(d - s.radius));
        }
    };
    check_pt(ax, ay);
    check_pt(bx, by);
    if (qa > 1e-18) {
        double tq = std::clamp(((s.cx - ax) * ux + (s.cy - ay) * uy) / qa, 0.0, 1.0);
        check_pt(ax + tq * ux, ay + tq * uy);
    }
    return best;
}

inline double seg_to_analytic_seg_dist_2d(double ax, double ay, double bx, double by,
                                          const AnalyticSeg2D &s) {
    return s.is_arc ? seg_arc_dist_2d(ax, ay, bx, by, s)
                    : seg_seg_dist_2d(ax, ay, bx, by, s.x0, s.y0, s.x1, s.y1);
}

inline bool validate_analytic_cap_loops(const std::vector<AnalyticLoop2D> &raw_loops, std::string &err) {
    if (raw_loops.empty()) return fail(err, "empty cap loop list");
    std::vector<std::pair<double, double>> cap_uv;
    std::vector<VkPolyLoop2> cap_lps;
    double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
    for (size_t li = 0; li < raw_loops.size(); li++) {
        AnalyticLoop2D lp = raw_loops[li];
        if (lp.segs.size() < 2) return fail(err, "cap loop has < 2 segments");
        for (const auto &s : lp.segs) {
            if (!std::isfinite(s.x0) || !std::isfinite(s.y0) || !std::isfinite(s.x1) || !std::isfinite(s.y1)) {
                return fail(err, "non-finite 2D segment in analytic cap");
            }
            if (s.is_arc && (!std::isfinite(s.cx) || !std::isfinite(s.cy)
                             || !std::isfinite(s.radius) || !(s.radius > 1e-9))) {
                return fail(err, "non-finite or non-positive arc radius in analytic cap");
            }
        }
        double area = compute_analytic_loop_signed_area(lp);
        bool want_ccw = (li == 0);
        if ((want_ccw && area < 0.0) || (!want_ccw && area > 0.0)) {
            std::reverse(lp.segs.begin(), lp.segs.end());
            for (auto &s : lp.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); s.ccw = !s.ccw; }
        }
        size_t st = cap_uv.size();
        for (const auto &s : lp.segs) {
            if (!s.is_arc) {
                cap_uv.push_back({s.x0, s.y0});
            } else {
                double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
                double da = a1 - a0;
                if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
                else       { while (da >= -1e-12) da -= 2.0 * kPi; }
                constexpr int kArcDiv = 4;
                for (int k = 0; k < kArcDiv; k++) {
                    double th = a0 + da * (static_cast<double>(k) / kArcDiv);
                    double px = (k == 0) ? s.x0 : (s.cx + s.radius * std::cos(th));
                    double py = (k == 0) ? s.y0 : (s.cy + s.radius * std::sin(th));
                    cap_uv.push_back({px, py});
                }
            }
        }
        if (cap_uv.size() - st < 3) return fail(err, "degenerate cap loop in analytic extrude");
        cap_lps.push_back({st, cap_uv.size() - st});
    }
    for (const auto &p : cap_uv) {
        umin = std::min(umin, p.first); umax = std::max(umax, p.first);
        vmin = std::min(vmin, p.second); vmax = std::max(vmax, p.second);
    }
    double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9});
    double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
    std::vector<VkPolyPt2> pts2(cap_uv.size());
    for (size_t i = 0; i < cap_uv.size(); i++) {
        pts2[i] = {static_cast<int64_t>(std::llround((cap_uv[i].first - uc) * sc)),
                   static_cast<int64_t>(std::llround((cap_uv[i].second - vc) * sc))};
    }
    /* Wave G5: Verify 2D cap loop simplicity, orientation, & hole nesting LIVE via kernel-verified
     * `leanqbe_brep_vkcad3d_check_2d_loop_simple` (fail-closed on any self-intersection or escaped hole!). */
    if (cap_lps.size() <= BREP_VKCAD3D_MAX_LOOPS2D && cap_uv.size() <= BREP_VKCAD3D_MAX_SEGS2D) {
        double psc = 8192.0 / std::max({umax - umin, vmax - vmin, 1e-9});
        std::vector<BrepVkcad3dLoop2D> clps;
        std::vector<BrepVkcad3dSeg2D>  csegs;
        bool quant_ok = true;
        for (size_t li = 0; li < cap_lps.size() && quant_ok; li++) {
            const uint64_t st = cap_lps[li].start, cnt = cap_lps[li].count;
            uint64_t seg_st = csegs.size();
            for (uint64_t k = 0; k < cnt; k++) {
                uint64_t i0 = st + k, i1 = st + ((k + 1ULL) % cnt);
                int64_t x0 = static_cast<int64_t>(std::llround((cap_uv[static_cast<size_t>(i0)].first - uc) * psc));
                int64_t y0 = static_cast<int64_t>(std::llround((cap_uv[static_cast<size_t>(i0)].second - vc) * psc));
                int64_t x1 = static_cast<int64_t>(std::llround((cap_uv[static_cast<size_t>(i1)].first - uc) * psc));
                int64_t y1 = static_cast<int64_t>(std::llround((cap_uv[static_cast<size_t>(i1)].second - vc) * psc));
                if (x0 == x1 && y0 == y1) { quant_ok = false; break; }
                csegs.push_back({BREP_VKCAD3D_SEG_LINE, li, x0, y0, x1, y1, 0, 0, 0, 1ULL});
            }
            clps.push_back({seg_st, cnt, (li > 0) ? 1ULL : 0ULL, 0ULL});
        }
        if (quant_ok) {
            count_x64();
            if (leanqbe_brep_vkcad3d_check_2d_loop_simple(
                    clps.data(), clps.size(), csegs.data(), csegs.size(), 1ULL) != BREP_VKCAD3D_OK) {
                return fail(err, "analytic cap rejected fail-closed by verified vkcad3d_check_2d_loop_simple");
            }
        }
    }
    std::vector<VkPolyTri2> cap_tris;
    int64_t cap_a2 = 0;
    if (!earclip_face_2d(pts2, cap_lps, cap_tris, cap_a2) || cap_a2 <= 0) {
        return fail(err, "analytic cap failed verified earclip_face_2d (self-intersecting or invalid hole)");
    }
    return true;
}

inline bool build_analytic_extrude_2d(const Vec3d &orig, const Vec3d &u_ax, const Vec3d &v_ax,
                                      const Vec3d &n_ax, double z0_in, double z1_in,
                                      const std::vector<AnalyticLoop2D> &raw_loops,
                                      uint32_t bot_entity, uint32_t top_entity,
                                      uint32_t color_rgba,
                                      StrictAnalyticSolid &out, std::string &err) {
    if (raw_loops.empty() || !std::isfinite(z0_in) || !std::isfinite(z1_in)
        || std::fabs(z1_in - z0_in) < 1e-7
        || !finite_v3d(orig) || !finite_v3d(u_ax) || !finite_v3d(v_ax) || !finite_v3d(n_ax)) {
        return fail(err, "degenerate or non-finite analytic extrude inputs");
    }
    double z0 = z0_in, z1 = z1_in;
    if (z1 < z0) std::swap(z0, z1);
    const double depth = z1 - z0;
    Vec3d u = u_ax.unit(), v = v_ax.unit(), n = u.cross(v).unit();
    if (u.norm() < 0.5 || v.norm() < 0.5 || n.norm() < 0.5 || std::fabs(u.dot(v)) > 1e-3) {
        return fail(err, "degenerate or non-orthogonal workplane basis for analytic extrude");
    }
    /* Fail closed on left-handed (u, v, n_ax) frames instead of silently flipping v (P2-4)! */
    if (n.dot(n_ax.unit()) < 0.5) {
        return fail(err, "left-handed workplane basis rejected in analytic extrude");
    }

    auto to_3d = [&](double x2, double y2, double zz) -> Vec3d {
        return orig + u * x2 + v * y2 + n * zz;
    };

    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);

    std::vector<AnalyticLoop2D> norm_loops;
    std::vector<std::vector<int>> bot_loops_se, top_loops_se;
    struct SideSpec {
        AnalyticSeg2D seg;
        uint32_t eb, et, ev0, ev1;
        bool is_hole;
    };
    std::vector<SideSpec> sides;
    double total_area = 0.0;

    for (size_t li = 0; li < raw_loops.size(); li++) {
        /* P2-A: validate ALL segment endpoints & arc center/radius BEFORE split_large_arcs or s6_i64! */
        for (const auto &s : raw_loops[li].segs) {
            if (!std::isfinite(s.x0) || !std::isfinite(s.y0) || !std::isfinite(s.x1) || !std::isfinite(s.y1)) {
                return fail(err, "non-finite 2D segment in analytic extrude");
            }
            if (s.is_arc && (!std::isfinite(s.cx) || !std::isfinite(s.cy)
                             || !std::isfinite(s.radius) || !(s.radius > 1e-9))) {
                return fail(err, "non-finite or non-positive arc radius in analytic extrude");
            }
        }
        AnalyticLoop2D lp = raw_loops[li];
        lp.segs = split_large_arcs(lp.segs);
        if (lp.segs.size() < 2) return fail(err, "analytic loop has < 2 segments after split");
        double area = compute_analytic_loop_signed_area(lp);
        if (std::fabs(area) < 1e-9) return fail(err, "zero-area loop in analytic extrude");
        bool want_ccw = !lp.is_hole;
        if ((want_ccw && area < 0.0) || (!want_ccw && area > 0.0)) {
            std::reverse(lp.segs.begin(), lp.segs.end());
            for (auto &s : lp.segs) {
                std::swap(s.x0, s.x1);
                std::swap(s.y0, s.y1);
                s.ccw = !s.ccw;
            }
            area = -area;
        }
        total_area += area;
        norm_loops.push_back(lp);

        const size_t ns = lp.segs.size();
        std::vector<uint32_t> vb(ns), vt(ns), ev(ns), eb(ns), et(ns);
        for (size_t k = 0; k < ns; k++) {
            vb[k] = out.add_vert(to_3d(lp.segs[k].x0, lp.segs[k].y0, z0));
            vt[k] = out.add_vert(to_3d(lp.segs[k].x0, lp.segs[k].y0, z1));
            ev[k] = out.add_edge_line(vb[k], vt[k]);
        }
        for (size_t k = 0; k < ns; k++) {
            size_t kn = (k + 1) % ns;
            const auto &s = lp.segs[k];
            if (!s.is_arc) {
                eb[k] = out.add_edge_line(vb[k], vb[kn]);
                et[k] = out.add_edge_line(vt[k], vt[kn]);
            } else {
                Vec3d cb = to_3d(s.cx, s.cy, z0);
                Vec3d ct = to_3d(s.cx, s.cy, z1);
                Vec3d arc_ax = s.ccw ? n : (n * -1.0);
                Vec3d ref0 = to_3d(s.x0, s.y0, z0) - cb;
                eb[k] = out.add_edge_circle(vb[k], vb[kn], make_s6_frame(cb, arc_ax, ref0), u6_u64(s.radius));
                et[k] = out.add_edge_circle(vt[k], vt[kn], make_s6_frame(ct, arc_ax, ref0), u6_u64(s.radius));
            }
            sides.push_back({s, eb[k], et[k], ev[k], ev[kn], lp.is_hole});
        }
        std::vector<int> l_bot(ns), l_top(ns);
        for (size_t k = 0; k < ns; k++) {
            l_top[k] = static_cast<int>(et[k] + 1u);
            l_bot[k] = -static_cast<int>(eb[ns - 1 - k] + 1u);
        }
        bot_loops_se.push_back(std::move(l_bot));
        top_loops_se.push_back(std::move(l_top));
    }
    if (total_area <= 1e-9) return fail(err, "non-positive net profile area in analytic extrude");

    /* Validate planar cap topology (no self-intersections, valid nested holes) via verified earclip_face_2d (P1-5)! */
    if (!validate_analytic_cap_loops(norm_loops, err)) return false;

    /* Bottom cap (-n) and Top cap (+n), both supporting arbitrary inner hole loops! */
    out.add_face_loops(BREP_STEPV3_SURF_PLANE, 1u,
                       make_s6_frame(to_3d(0.0, 0.0, z0), n * -1.0, u),
                       0ULL, 0ULL, bot_loops_se, bot_entity, color_rgba);
    out.add_face_loops(BREP_STEPV3_SURF_PLANE, 1u,
                       make_s6_frame(to_3d(0.0, 0.0, z1), n, u),
                       0ULL, 0ULL, top_loops_se, top_entity, color_rgba);

    /* Side walls: exact PLANE for line segments, exact seam-free CYLINDRICAL_SURFACE for circular arcs! */
    for (const auto &sd : sides) {
        std::vector<int> lw = {
            static_cast<int>(sd.eb + 1u),
            static_cast<int>(sd.ev1 + 1u),
            -static_cast<int>(sd.et + 1u),
            -static_cast<int>(sd.ev0 + 1u)
        };
        if (!sd.seg.is_arc) {
            Vec3d p0 = to_3d(sd.seg.x0, sd.seg.y0, z0);
            Vec3d p1 = to_3d(sd.seg.x1, sd.seg.y1, z0);
            Vec3d ed = (p1 - p0).unit();
            Vec3d wn = ed.cross(n).unit(); /* outward for both CCW outer and CW hole! */
            out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u, make_s6_frame(p0, wn, ed),
                               0ULL, 0ULL, lw, sd.seg.entity_id, color_rgba);
        } else {
            Vec3d cb = to_3d(sd.seg.cx, sd.seg.cy, z0);
            double a0 = std::atan2(sd.seg.y0 - sd.seg.cy, sd.seg.x0 - sd.seg.cx);
            double a1 = std::atan2(sd.seg.y1 - sd.seg.cy, sd.seg.x1 - sd.seg.cx);
            double da = a1 - a0;
            if (sd.seg.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
            else            { while (da >= -1e-12) da -= 2.0 * kPi; }
            double amid = a0 + 0.5 * da;
            /* Place cylinder seam strictly opposite arc midpoint so u=0 never hits face interior! */
            Vec3d opp_ref = (u * (-std::cos(amid)) + v * (-std::sin(amid))).unit();
            uint32_t orient = sd.seg.ccw ? 1u : 0u;
            out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, orient, make_s6_frame(cb, n, opp_ref),
                               u6_u64(sd.seg.radius), 0ULL, lw, sd.seg.entity_id, color_rgba);
        }
    }

    if (!out.finalize_twins(err)) return false;
    out.exact_volume = total_area * depth;
    out.meta.kind = AnalyticPrimKind::EXTRUDE_2D;
    out.meta.orig = orig; out.meta.u_ax = u; out.meta.v_ax = v; out.meta.w_ax = n;
    out.meta.z0 = z0; out.meta.z1 = z1;
    out.meta.profile_loops = std::move(norm_loops);
    out.meta.bot_entity = bot_entity; out.meta.top_entity = top_entity;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* ============================================================================
 * 3. Exact Analytic Quadric & Torus Primitives (Cylinder, Cone, Sphere, Torus)
 * ============================================================================ */

inline bool build_analytic_cylinder(const Vec3d &center_base, const Vec3d &axis_in,
                                    double radius, double height, uint32_t color_rgba,
                                    StrictAnalyticSolid &out, std::string &err) {
    if (!(radius > 1e-6) || !(std::fabs(height) > 1e-6)) {
        return fail(err, "invalid analytic cylinder radius/height");
    }
    Vec3d n = axis_in.unit();
    Vec3d orig = center_base;
    double h = height;
    if (h < 0.0) { orig = orig + n * h; h = -h; }
    Vec3d fb = (std::fabs(n.x) < 0.9) ? Vec3d{1,0,0} : Vec3d{0,1,0};
    Vec3d u = fb.cross(n).unit();
    Vec3d v = n.cross(u).unit();

    AnalyticLoop2D clp;
    clp.is_hole = false;
    double cx[4] = {radius, 0.0, -radius, 0.0};
    double cy[4] = {0.0, radius, 0.0, -radius};
    for (int k = 0; k < 4; k++) {
        int kn = (k + 1) & 3;
        clp.segs.push_back({true, cx[k], cy[k], cx[kn], cy[kn], 0.0, 0.0, radius, true, 0u});
    }
    if (!build_analytic_extrude_2d(orig, u, v, n, 0.0, h, {clp}, 0u, 0u, color_rgba, out, err)) {
        return false;
    }
    out.meta.kind = AnalyticPrimKind::CYLINDER;
    out.meta.r1 = radius;
    out.meta.z0 = 0.0;
    out.meta.z1 = h;
    return true;
}

inline bool build_analytic_hollow_cylinder(const Vec3d &center_base, const Vec3d &axis_in,
                                           double r_out, double r_in, double height,
                                           uint32_t color_rgba,
                                           StrictAnalyticSolid &out, std::string &err) {
    if (!(r_in > 1e-6) || !(r_out > r_in + 1e-6) || !(std::fabs(height) > 1e-6)) {
        return fail(err, "invalid hollow cylinder radii/height");
    }
    Vec3d n = axis_in.unit();
    Vec3d orig = center_base;
    double h = height;
    if (h < 0.0) { orig = orig + n * h; h = -h; }
    Vec3d fb = (std::fabs(n.x) < 0.9) ? Vec3d{1,0,0} : Vec3d{0,1,0};
    Vec3d u = fb.cross(n).unit();
    Vec3d v = n.cross(u).unit();

    AnalyticLoop2D outer_lp, inner_lp;
    outer_lp.is_hole = false;
    inner_lp.is_hole = true;
    double ox[4] = {r_out, 0.0, -r_out, 0.0}, oy[4] = {0.0, r_out, 0.0, -r_out};
    double ix[4] = {r_in, 0.0, -r_in, 0.0},   iy[4] = {0.0, -r_in, 0.0, r_in};
    for (int k = 0; k < 4; k++) {
        int kn = (k + 1) & 3;
        outer_lp.segs.push_back({true, ox[k], oy[k], ox[kn], oy[kn], 0.0, 0.0, r_out, true, 0u});
        inner_lp.segs.push_back({true, ix[k], iy[k], ix[kn], iy[kn], 0.0, 0.0, r_in, false, 0u});
    }
    return build_analytic_extrude_2d(orig, u, v, n, 0.0, h, {outer_lp, inner_lp},
                                     0u, 0u, color_rgba, out, err);
}

inline bool build_analytic_cone_frustum(const Vec3d &center_base, const Vec3d &axis_in,
                                        double r_bot, double r_top, double height,
                                        uint32_t color_rgba,
                                        StrictAnalyticSolid &out, std::string &err) {
    if (r_bot < 0.0 || r_top < 0.0 || (r_bot < 1e-6 && r_top < 1e-6) || !(std::fabs(height) > 1e-6)) {
        return fail(err, "invalid cone/frustum radii or height");
    }
    if (std::fabs(r_bot - r_top) < 1e-7) {
        return build_analytic_cylinder(center_base, axis_in, r_bot, height, color_rgba, out, err);
    }
    Vec3d n = axis_in.unit();
    Vec3d orig = center_base;
    double h = height;
    if (h < 0.0) { orig = orig + n * h; h = -h; std::swap(r_bot, r_top); }
    /* Normalize so r_bot > r_top >= 0 (if r_top > r_bot, flip axis). */
    if (r_top > r_bot) {
        orig = orig + n * h;
        n = n * -1.0;
        std::swap(r_bot, r_top);
    }
    Vec3d fb = (std::fabs(n.x) < 0.9) ? Vec3d{1,0,0} : Vec3d{0,1,0};
    Vec3d u = fb.cross(n).unit();
    Vec3d v = n.cross(u).unit();
    auto pt = [&](double x, double y, double z) -> Vec3d { return orig + u * x + v * y + n * z; };

    double semi_rad = std::atan2(r_bot - r_top, h);
    uint64_t semi_s6 = u6_u64(semi_rad);
    if (semi_s6 == 0ULL || semi_s6 > BREP_STEPV3_CONE_MAX_6) {
        return fail(err, "cone semi-angle out of STEP bounds");
    }

    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);

    const double c4[4] = {1.0, 0.0, -1.0, 0.0};
    const double s4[4] = {0.0, 1.0, 0.0, -1.0};
    uint32_t vb[4], eb[4];
    BrepStepV3Frame fr_bot = make_s6_frame(orig, n, u);
    for (int k = 0; k < 4; k++) vb[k] = out.add_vert(pt(r_bot * c4[k], r_bot * s4[k], 0.0));
    for (int k = 0; k < 4; k++) eb[k] = out.add_edge_circle(vb[k], vb[(k + 1) & 3], fr_bot, u6_u64(r_bot));

    /* Bottom planar cap (-n). */
    out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u, make_s6_frame(orig, n * -1.0, u), 0ULL, 0ULL,
                       {-static_cast<int>(eb[3] + 1u), -static_cast<int>(eb[2] + 1u),
                        -static_cast<int>(eb[1] + 1u), -static_cast<int>(eb[0] + 1u)}, 0u, color_rgba);

    /* Cone expands along -n from top (z=h, radius=r_top) down to z=0 (radius=r_bot)! */
    if (r_top > 1e-6) {
        uint32_t vt[4], et[4], ev[4];
        BrepStepV3Frame fr_top = make_s6_frame(orig + n * h, n, u);
        for (int k = 0; k < 4; k++) {
            vt[k] = out.add_vert(pt(r_top * c4[k], r_top * s4[k], h));
            ev[k] = out.add_edge_line(vb[k], vt[k]);
        }
        for (int k = 0; k < 4; k++) et[k] = out.add_edge_circle(vt[k], vt[(k + 1) & 3], fr_top, u6_u64(r_top));
        out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u, fr_top, 0ULL, 0ULL,
                           {static_cast<int>(et[0] + 1u), static_cast<int>(et[1] + 1u),
                            static_cast<int>(et[2] + 1u), static_cast<int>(et[3] + 1u)}, 0u, color_rgba);
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            double amid = (static_cast<double>(k) + 0.5) * (0.5 * kPi);
            Vec3d opp_ref = (u * (-std::cos(amid)) + v * (-std::sin(amid))).unit();
            BrepStepV3Frame fr_cone = make_s6_frame(orig + n * h, n * -1.0, opp_ref);
            out.add_face_1loop(BREP_STEPV3_SURF_CONE, 1u, fr_cone, u6_u64(r_top), semi_s6,
                               {static_cast<int>(eb[k] + 1u), static_cast<int>(ev[kn] + 1u),
                                -static_cast<int>(et[k] + 1u), -static_cast<int>(ev[k] + 1u)},
                               0u, color_rgba);
        }
    } else {
        uint32_t vapex = out.add_vert(orig + n * h);
        uint32_t ev[4];
        for (int k = 0; k < 4; k++) ev[k] = out.add_edge_line(vb[k], vapex);
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            double amid = (static_cast<double>(k) + 0.5) * (0.5 * kPi);
            Vec3d opp_ref = (u * (-std::cos(amid)) + v * (-std::sin(amid))).unit();
            BrepStepV3Frame fr_cone = make_s6_frame(orig + n * h, n * -1.0, opp_ref);
            out.add_face_1loop(BREP_STEPV3_SURF_CONE, 1u, fr_cone, 0ULL, semi_s6,
                               {static_cast<int>(eb[k] + 1u), static_cast<int>(ev[kn] + 1u),
                                -static_cast<int>(ev[k] + 1u)}, 0u, color_rgba);
        }
    }
    if (!out.finalize_twins(err)) return false;
    out.exact_volume = (kPi * h / 3.0) * (r_bot * r_bot + r_bot * r_top + r_top * r_top);
    out.meta.kind = AnalyticPrimKind::CONE_FRUSTUM;
    out.meta.orig = orig; out.meta.u_ax = u; out.meta.v_ax = v; out.meta.w_ax = n;
    out.meta.r1 = r_bot; out.meta.r2 = r_top; out.meta.z0 = 0.0; out.meta.z1 = h;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

inline bool build_analytic_sphere(const Vec3d &center, double radius, uint32_t color_rgba,
                                  StrictAnalyticSolid &out, std::string &err) {
    if (!(radius > 1e-6)) return fail(err, "invalid sphere radius");
    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);
    uint64_t R = u6_u64(radius);
    uint32_t vpx = out.add_vert(center + Vec3d{ radius, 0, 0});
    uint32_t vpy = out.add_vert(center + Vec3d{0,  radius, 0});
    uint32_t vnx = out.add_vert(center + Vec3d{-radius, 0, 0});
    uint32_t vny = out.add_vert(center + Vec3d{0, -radius, 0});
    uint32_t vpz = out.add_vert(center + Vec3d{0, 0,  radius});
    uint32_t vnz = out.add_vert(center + Vec3d{0, 0, -radius});

    BrepStepV3Frame f_eq  = make_s6_frame(center, {0, 0, 1}, {1, 0, 0});
    BrepStepV3Frame fm[4] = {
        make_s6_frame(center, { 0, -1, 0}, { 1,  0, 0}),
        make_s6_frame(center, { 1,  0, 0}, { 0,  1, 0}),
        make_s6_frame(center, { 0,  1, 0}, {-1,  0, 0}),
        make_s6_frame(center, {-1,  0, 0}, { 0, -1, 0})
    };
    uint32_t eq[4] = {
        out.add_edge_circle(vpx, vpy, f_eq, R),
        out.add_edge_circle(vpy, vnx, f_eq, R),
        out.add_edge_circle(vnx, vny, f_eq, R),
        out.add_edge_circle(vny, vpx, f_eq, R)
    };
    uint32_t mu[4] = {
        out.add_edge_circle(vpx, vpz, fm[0], R),
        out.add_edge_circle(vpy, vpz, fm[1], R),
        out.add_edge_circle(vnx, vpz, fm[2], R),
        out.add_edge_circle(vny, vpz, fm[3], R)
    };
    uint32_t ml[4] = {
        out.add_edge_circle(vnz, vpx, fm[0], R),
        out.add_edge_circle(vnz, vpy, fm[1], R),
        out.add_edge_circle(vnz, vnx, fm[2], R),
        out.add_edge_circle(vnz, vny, fm[3], R)
    };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        double amid = (static_cast<double>(i) + 0.5) * (0.5 * kPi);
        BrepStepV3Frame fs = make_s6_frame(center, {0, 0, 1}, {-std::cos(amid), -std::sin(amid), 0.0});
        out.add_face_1loop(BREP_STEPV3_SURF_SPHERE, 1u, fs, R, 0ULL,
                           {static_cast<int>(eq[i] + 1u), static_cast<int>(mu[j] + 1u),
                            -static_cast<int>(mu[i] + 1u)}, 0u, color_rgba);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        double amid = (static_cast<double>(i) + 0.5) * (0.5 * kPi);
        BrepStepV3Frame fs = make_s6_frame(center, {0, 0, 1}, {-std::cos(amid), -std::sin(amid), 0.0});
        out.add_face_1loop(BREP_STEPV3_SURF_SPHERE, 1u, fs, R, 0ULL,
                           {-static_cast<int>(eq[i] + 1u), -static_cast<int>(ml[i] + 1u),
                            static_cast<int>(ml[j] + 1u)}, 0u, color_rgba);
    }
    if (!out.finalize_twins(err)) return false;
    out.exact_volume = (4.0 / 3.0) * kPi * radius * radius * radius;
    out.meta.kind = AnalyticPrimKind::SPHERE;
    out.meta.orig = center; out.meta.r1 = radius;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

inline bool build_analytic_torus(const Vec3d &center, const Vec3d &axis_in,
                                 double r_maj, double r_min, uint32_t color_rgba,
                                 StrictAnalyticSolid &out, std::string &err) {
    if (!(r_min > 1e-6) || !(r_maj > r_min + 1e-6)) {
        return fail(err, "non-spindle torus requires R > r > 0");
    }
    Vec3d n = axis_in.unit();
    Vec3d fb = (std::fabs(n.x) < 0.9) ? Vec3d{1,0,0} : Vec3d{0,1,0};
    Vec3d u = fb.cross(n).unit();
    Vec3d v = n.cross(u).unit();

    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);

    /* 4x4 patch torus (all 32 edges are exact 90-deg CIRCLE arcs!). */
    const double c4[4] = {1.0, 0.0, -1.0, 0.0};
    const double s4[4] = {0.0, 1.0, 0.0, -1.0};
    uint32_t vt[4][4], eu[4][4], ev[4][4];
    for (int iu = 0; iu < 4; iu++) {
        Vec3d rad_u = u * c4[iu] + v * s4[iu];
        for (int iv = 0; iv < 4; iv++) {
            double rho = r_maj + r_min * c4[iv];
            double zz  = r_min * s4[iv];
            vt[iu][iv] = out.add_vert(center + rad_u * rho + n * zz);
        }
    }
    for (int iv = 0; iv < 4; iv++) {
        double rho = r_maj + r_min * c4[iv];
        double zz  = r_min * s4[iv];
        BrepStepV3Frame fu = make_s6_frame(center + n * zz, n, u);
        for (int iu = 0; iu < 4; iu++) {
            eu[iu][iv] = out.add_edge_circle(vt[iu][iv], vt[(iu + 1) & 3][iv], fu, u6_u64(rho));
        }
    }
    for (int iu = 0; iu < 4; iu++) {
        Vec3d rad_u = u * c4[iu] + v * s4[iu];
        Vec3d tan_u = (n.cross(rad_u)).unit();
        /* Minor circle sweeps from +rad_u (v=0) toward +n (v=pi/2): axis = rad_u x n = -tan_u. */
        BrepStepV3Frame fv = make_s6_frame(center + rad_u * r_maj, tan_u * -1.0, rad_u);
        for (int iv = 0; iv < 4; iv++) {
            ev[iu][iv] = out.add_edge_circle(vt[iu][iv], vt[iu][(iv + 1) & 3], fv, u6_u64(r_min));
        }
    }
    BrepStepV3Frame ft = make_s6_frame(center, n, u);
    for (int iu = 0; iu < 4; iu++) {
        int iun = (iu + 1) & 3;
        for (int iv = 0; iv < 4; iv++) {
            int ivn = (iv + 1) & 3;
            /* Outward normal = (dP/du) x (dP/dv) = (+tan_u) x (d/dv) -> loop: +eu[iu][iv], +ev[iun][iv], -eu[iu][ivn], -ev[iu][iv] */
            out.add_face_1loop(BREP_STEPV3_SURF_TORUS, 1u, ft, u6_u64(r_maj), u6_u64(r_min),
                               {static_cast<int>(eu[iu][iv] + 1u), static_cast<int>(ev[iun][iv] + 1u),
                                -static_cast<int>(eu[iu][ivn] + 1u), -static_cast<int>(ev[iu][iv] + 1u)},
                               0u, color_rgba);
        }
    }
    if (!out.finalize_twins(err)) return false;
    out.exact_volume = 2.0 * kPi * kPi * r_maj * r_min * r_min;
    out.meta.kind = AnalyticPrimKind::TORUS;
    out.meta.orig = center; out.meta.u_ax = u; out.meta.v_ax = v; out.meta.w_ax = n;
    out.meta.r1 = r_maj; out.meta.r2 = r_min;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

inline bool build_analytic_box(double x0, double y0, double z0,
                               double x1, double y1, double z1,
                               uint32_t color_rgba,
                               StrictAnalyticSolid &out, std::string &err) {
    if (x0 > x1) std::swap(x0, x1);
    if (y0 > y1) std::swap(y0, y1);
    if (z0 > z1) std::swap(z0, z1);
    if (x1 - x0 < 1e-6 || y1 - y0 < 1e-6 || z1 - z0 < 1e-6) {
        return fail(err, "degenerate box dimensions");
    }
    AnalyticLoop2D lp;
    lp.is_hole = false;
    lp.segs = {
        {false, x0, y0, x1, y0, 0, 0, 0, true, 0u},
        {false, x1, y0, x1, y1, 0, 0, 0, true, 0u},
        {false, x1, y1, x0, y1, 0, 0, 0, true, 0u},
        {false, x0, y1, x0, y0, 0, 0, 0, true, 0u}
    };
    if (!build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, z0, z1, {lp},
                                   0u, 0u, color_rgba, out, err)) {
        return false;
    }
    out.meta.kind = AnalyticPrimKind::BOX;
    return true;
}

} // namespace slvs_vkstrict

#include "vkernel_strict_analytic_bools.hpp"

#endif /* SOLVESPACE_VKERNEL_STRICT_ANALYTIC_HPP */
