/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Clean-room Stage V5d-2 Strict Verified-Only SolveSpace Adapter Implementation
 * (`cag_vkernel_strict.cpp`):
 * Routes ALL SolveSpace 3D B-Rep operations (Extrude, Lathe, Revolve, Helix,
 * Linear/Polar Step-and-Repeat, Polyhedral & Curved Analytic Booleans, HLR,
 * Analytic Fillets, and AP214/AP242 STEP export) exclusively through LeanQbe's
 * 18 kernel-verified SysV x86-64 objects (`libvbrep.a` + `verified_slvs2_krawczyk_x64.o`).
 *
 * Strictly fail-closed on unsupported freeform NURBS/cubic sweeps and transcendental
 * helices — ZERO silent fallback to unverified `src/srf/` or `brep_exact_core.c`!
 */
#include "cag_vkernel_strict.hpp"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sstream>

namespace SolveSpace {
namespace {

using namespace slvs_vkstrict;

inline Vec3d to_v3(Vector v) { return {v.x, v.y, v.z}; }
inline Vector from_v3(const Vec3d &v) { return {v.x, v.y, v.z}; }

inline std::string fmt_verified(const char *tag, uint64_t calls_delta) {
    return std::string("VERIFIED (") + tag + " | " + std::to_string(calls_delta) + " x64)";
}

inline std::string fmt_fail_closed(const std::string &reason) {
    if (reason.rfind("FAIL_CLOSED", 0) == 0) return reason;
    return "FAIL_CLOSED (" + reason + ")";
}

/* Exact rational SO(3) workplane frame builder via XformProd (signed perm or Cayley quaternion). */
bool build_workplane_xform(const Vec3d &wu, const Vec3d &wv, const Vec3d &wn,
                           const Vec3d &orig, int64_t sd,
                           BrepXformMat3 &mat, bool &is_id, std::string &err) {
    is_id = false;
    Vec3d cols[3] = {wu, wv, wn};
    int perm[3][3] = {};
    bool is_perm = true;
    for (int c = 0; c < 3 && is_perm; c++) {
        double cc[3] = {cols[c].x, cols[c].y, cols[c].z};
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            if (std::fabs(cc[r]) < 1e-9) perm[r][c] = 0;
            else if (std::fabs(std::fabs(cc[r]) - 1.0) < 1e-9) {
                perm[r][c] = (cc[r] > 0.0) ? 1 : -1;
                nz++;
            } else { is_perm = false; break; }
        }
        if (nz != 1) is_perm = false;
    }
    int64_t ox = 0, oy = 0, oz = 0;
    if (!checked_round_i64(orig.x, sd, BREP_XFORM_COORD_BOUND, ox, err)
        || !checked_round_i64(orig.y, sd, BREP_XFORM_COORD_BOUND, oy, err)
        || !checked_round_i64(orig.z, sd, BREP_XFORM_COORD_BOUND, oz, err)) {
        return false;
    }
    if (is_perm) {
        int det = perm[0][0] * (perm[1][1] * perm[2][2] - perm[1][2] * perm[2][1])
                - perm[0][1] * (perm[1][0] * perm[2][2] - perm[1][2] * perm[2][0])
                + perm[0][2] * (perm[1][0] * perm[2][1] - perm[1][1] * perm[2][0]);
        if (det == 1) {
            mat = {{perm[0][0], perm[0][1], perm[0][2],
                    perm[1][0], perm[1][1], perm[1][2],
                    perm[2][0], perm[2][1], perm[2][2]},
                   1, ox, oy, oz, 1, 0, 0};
            is_id = (perm[0][0] == 1 && perm[1][1] == 1 && perm[2][2] == 1
                  && ox == 0 && oy == 0 && oz == 0);
            return true;
        }
    }
    /* General tilted right-handed orthonormal frame -> Shepperd quaternion -> Cayley integer quat. */
    double R[3][3] = {
        {wu.x, wv.x, wn.x},
        {wu.y, wv.y, wn.y},
        {wu.z, wv.z, wn.z}
    };
    double det = R[0][0]*(R[1][1]*R[2][2] - R[1][2]*R[2][1])
               - R[0][1]*(R[1][0]*R[2][2] - R[1][2]*R[2][0])
               + R[0][2]*(R[1][0]*R[2][1] - R[1][1]*R[2][0]);
    if (det < 0.5) return fail(err, "left-handed workplane frame");
    double tr = R[0][0] + R[1][1] + R[2][2];
    double qw = 1.0, qx = 0.0, qy = 0.0, qz = 0.0;
    if (tr > 0.0) {
        double S = std::sqrt(tr + 1.0) * 2.0;
        qw = 0.25 * S; qx = (R[2][1]-R[1][2])/S; qy = (R[0][2]-R[2][0])/S; qz = (R[1][0]-R[0][1])/S;
    } else if (R[0][0] > R[1][1] && R[0][0] > R[2][2]) {
        double S = std::sqrt(1.0 + R[0][0] - R[1][1] - R[2][2]) * 2.0;
        qw = (R[2][1]-R[1][2])/S; qx = 0.25 * S; qy = (R[0][1]+R[1][0])/S; qz = (R[0][2]+R[2][0])/S;
    } else if (R[1][1] > R[2][2]) {
        double S = std::sqrt(1.0 + R[1][1] - R[0][0] - R[2][2]) * 2.0;
        qw = (R[0][2]-R[2][0])/S; qx = (R[0][1]+R[1][0])/S; qy = 0.25 * S; qz = (R[1][2]+R[2][1])/S;
    } else {
        double S = std::sqrt(1.0 + R[2][2] - R[0][0] - R[1][1]) * 2.0;
        qw = (R[1][0]-R[0][1])/S; qx = (R[0][2]+R[2][0])/S; qy = (R[1][2]+R[2][1])/S; qz = 0.25 * S;
    }
    double ql = std::sqrt(qw*qw + qx*qx + qy*qy + qz*qz);
    qw /= ql; qx /= ql; qy /= ql; qz /= ql;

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
        double ang = 2.0 * std::acos(dp);
        if (ang < best_ang - 1e-12) { best_ang = ang; bw = iw; bx = ix; by = iy; bz = iz; found = true; }
        if (best_ang < 1e-9) break;
    }
    if (!found || best_ang > 1e-3) return fail(err, "tilted frame cannot snap within 1e-3 rad");
    count_x64();
    if (leanqbe_brep_xform_make_cayley_quat(bw, bx, by, bz, &mat) != BREP_OK) {
        return fail(err, "XformProd make_cayley_quat failed");
    }
    __int128 tx = static_cast<__int128>(ox) * mat.s;
    __int128 ty = static_cast<__int128>(oy) * mat.s;
    __int128 tz = static_cast<__int128>(oz) * mat.s;
    if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND
        || ty < -BREP_XFORM_COORD_BOUND || ty > BREP_XFORM_COORD_BOUND
        || tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND) {
        return fail(err, "tilted frame translation exceeds 2^18 bound");
    }
    mat.tx = static_cast<int64_t>(tx);
    mat.ty = static_cast<int64_t>(ty);
    mat.tz = static_cast<int64_t>(tz);
    int64_t ds = 0;
    count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1)
         ? true : fail(err, "tilted frame ortho check failed");
}

/* Match a sketch line segment (a, b) in source group opA to SolveSpace's REMAP_LINE_TO_FACE entity ID. */
uint32_t find_line_face_entity(const Vec3d &a, const Vec3d &b, Group *g, Sketch *sketch) {
    if (!g || !sketch) return 0u;
    for (Entity &e : sketch->entity) {
        if (e.group != g->opA) continue;
        if (e.type != Entity::Type::LINE_SEGMENT) continue;
        Entity *ep0 = sketch->entity.FindByIdNoOops(e.point[0]);
        Entity *ep1 = sketch->entity.FindByIdNoOops(e.point[1]);
        if (!ep0 || !ep1) continue;
        Vec3d ea = to_v3(ep0->PointGetNum()), eb = to_v3(ep1->PointGetNum());
        if (((ea - a).norm() < 1e-4 && (eb - b).norm() < 1e-4)
            || ((ea - b).norm() < 1e-4 && (eb - a).norm() < 1e-4)) {
            return g->Remap(e.h, Group::REMAP_LINE_TO_FACE).v;
        }
    }
    return 0u;
}

/* Extract canonical orthonormal workplane basis (orig, u, v, n) for a SBezierLoopSet. */
bool extract_loopset_basis(const SBezierLoopSet &sbls, Vector ext_dir,
                           Vec3d &orig, Vec3d &u, Vec3d &v, Vec3d &n) {
    n = to_v3(sbls.normal).unit();
    if (n.norm() < 0.5) n = to_v3(ext_dir).unit();
    if (n.norm() < 0.5) return false;
    if (n.dot(to_v3(ext_dir)) < 0.0) n = n * -1.0;

    /* Prefer clean world axis basis when normal is axis-aligned (ensures det=+1 perm!). */
    if (std::fabs(std::fabs(n.z) - 1.0) < 1e-9) {
        n = {0.0, 0.0, (n.z > 0.0) ? 1.0 : -1.0};
        u = {1.0, 0.0, 0.0};
        v = n.cross(u).unit();
    } else if (std::fabs(std::fabs(n.y) - 1.0) < 1e-9) {
        n = {0.0, (n.y > 0.0) ? 1.0 : -1.0, 0.0};
        u = {1.0, 0.0, 0.0};
        v = n.cross(u).unit();
    } else if (std::fabs(std::fabs(n.x) - 1.0) < 1e-9) {
        n = {(n.x > 0.0) ? 1.0 : -1.0, 0.0, 0.0};
        u = {0.0, 1.0, 0.0};
        v = n.cross(u).unit();
    } else {
        Vec3d fb = (std::fabs(n.x) < 0.9) ? Vec3d{1,0,0} : Vec3d{0,1,0};
        u = fb.cross(n).unit();
        v = n.cross(u).unit();
    }
    /* Anchor plane origin at projection of world origin onto sketch plane (so coordinates stay small!). */
    Vec3d pt0 = to_v3(sbls.point);
    if (sbls.l.n > 0 && sbls.l[0].l.n > 0) pt0 = to_v3(sbls.l[0].l[0].Start());
    orig = n * pt0.dot(n);
    return true;
}

/* Extract analytic 2D loops (LINE + circular ARC) from a SolveSpace SBezierLoopSet. */
bool extract_analytic_loops(const SBezierLoopSet &sbls, const Vec3d &orig,
                            const Vec3d &u, const Vec3d &v, const Vec3d &n,
                            Group *g, Sketch *sketch,
                            std::vector<AnalyticLoop2D> &out_loops,
                            bool &all_linear_out, bool &single_full_circle_out,
                            std::string &err) {
    out_loops.clear();
    all_linear_out = true;
    single_full_circle_out = false;
    if (sbls.l.n == 0) return fail(err, "empty SBezierLoopSet");

    for (int li = 0; li < sbls.l.n; li++) {
        const SBezierLoop &bl = sbls.l[li];
        if (bl.l.n == 0) return fail(err, "empty SBezierLoop");
        AnalyticLoop2D alp;
        alp.is_hole = (li > 0);
        for (int bi = 0; bi < bl.l.n; bi++) {
            const SBezier &sb = bl.l[bi];
            if (sb.deg >= 3) {
                return fail(err, "FAIL_CLOSED_UNSUPPORTED_CUBIC_BEZIER");
            }
            Vec3d p0 = to_v3(sb.Start()), p1 = to_v3(sb.Finish());
            double x0 = (p0 - orig).dot(u), y0 = (p0 - orig).dot(v);
            double x1 = (p1 - orig).dot(u), y1 = (p1 - orig).dot(v);
            if (std::hypot(x1 - x0, y1 - y0) < 1e-7) continue;

            if (sb.deg == 1) {
                uint32_t fid = find_line_face_entity(p0, p1, g, sketch);
                alp.segs.push_back({false, x0, y0, x1, y1, 0.0, 0.0, 0.0, true, fid});
            } else if (sb.deg == 2) {
                all_linear_out = false;
                Vector c_vec = {};
                double rad = 0.0;
                if (!sb.IsCircle(from_v3(n), &c_vec, &rad) || !(rad > 1e-6)) {
                    return fail(err, "FAIL_CLOSED_UNSUPPORTED_NONCIRCULAR_QUAD_BEZIER");
                }
                Vec3d cv = to_v3(c_vec);
                double cx = (cv - orig).dot(u), cy = (cv - orig).dot(v);
                /* Determine arc sweep direction using curve midpoint at t=0.5! */
                Vec3d pm = to_v3(sb.PointAt(0.5));
                double xm = (pm - orig).dot(u), ym = (pm - orig).dot(v);
                double a0 = std::atan2(y0 - cy, x0 - cx);
                double am = std::atan2(ym - cy, xm - cx);
                double a1 = std::atan2(y1 - cy, x1 - cx);
                auto wrap_pos = [](double a) {
                    while (a <= 0.0) a += 2.0 * kPi;
                    while (a > 2.0 * kPi) a -= 2.0 * kPi;
                    return a;
                };
                double ccw_m = wrap_pos(am - a0);
                double ccw_1 = wrap_pos(a1 - a0);
                bool is_ccw = (ccw_m < ccw_1);
                alp.segs.push_back({true, x0, y0, x1, y1, cx, cy, rad, is_ccw, 0u});
            }
        }
        if (alp.segs.size() < 2) return fail(err, "loop has < 2 non-degenerate segments");
        out_loops.push_back(std::move(alp));
    }
    if (out_loops.size() == 1 && !all_linear_out) {
        /* Detect pure single full circle (all segments are arcs sharing same center & radius). */
        const auto &segs = out_loops[0].segs;
        bool all_same_circle = !segs.empty();
        double cx0 = segs[0].cx, cy0 = segs[0].cy, r0 = segs[0].radius;
        for (const auto &s : segs) {
            if (!s.is_arc || std::hypot(s.cx - cx0, s.cy - cy0) > 1e-4 || std::fabs(s.radius - r0) > 1e-4) {
                all_same_circle = false;
                break;
            }
        }
        single_full_circle_out = all_same_circle;
    }
    return true;
}

/* Build a single planar island via verified ProfileProd + VKernelPoly + XformProd.
 * Sets `grid_overflow_out = true` ONLY when integer-grid bounds (2^18) are exceeded so
 * CagStrictExtrude never silently falls through on geometric/topological invalidity (P1-5)! */
bool build_poly_extrude_island(const std::vector<AnalyticLoop2D> &loops,
                               const Vec3d &orig, const Vec3d &u, const Vec3d &v, const Vec3d &n,
                               double z0, double z1,
                               uint32_t bot_ent, uint32_t top_ent,
                               StrictPolyShell &out, std::vector<uint32_t> &face_ents,
                               bool &grid_overflow_out, std::string &err) {
    grid_overflow_out = false;
    if (z1 < z0) std::swap(z0, z1);
    std::vector<double> vals = {orig.x, orig.y, orig.z, z0, z1};
    for (const auto &lp : loops) {
        for (const auto &s : lp.segs) { vals.push_back(s.x0); vals.push_back(s.y0); }
    }
    int64_t sd = choose_scale_den(vals, err);
    if (!sd) {
        if (err.find("exceeds") != std::string::npos) grid_overflow_out = true;
        return false;
    }
    int64_t iz0 = 0, iz1 = 0;
    if (!checked_round_i64(z0, sd, VKPOLY_COORD_BOUND, iz0, err)
        || !checked_round_i64(z1, sd, VKPOLY_COORD_BOUND, iz1, err)) {
        if (err.find("exceeds") != std::string::npos) grid_overflow_out = true;
        return false;
    }
    if (iz0 >= iz1) {
        grid_overflow_out = true;
        return fail(err, "poly extrude z-interval collapsed on integer grid");
    }

    std::vector<BrepProfLoop> plps;
    std::vector<BrepProfSeg>  psegs;
    for (size_t li = 0; li < loops.size(); li++) {
        AnalyticLoop2D lp = loops[li];
        double area = compute_analytic_loop_signed_area(lp);
        if (std::fabs(area) < 1e-9) return fail(err, "zero-area poly loop");
        bool want_ccw = !lp.is_hole;
        if ((want_ccw && area < 0.0) || (!want_ccw && area > 0.0)) {
            std::reverse(lp.segs.begin(), lp.segs.end());
            for (auto &s : lp.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); }
        }
        if (!validate_loop_dcel2d(lp.segs.size())) return fail(err, "Dcel2D loop check failed");
        uint64_t st = psegs.size();
        for (const auto &s : lp.segs) {
            int64_t x0 = 0, y0 = 0, x1 = 0, y1 = 0;
            if (!checked_round_i64(s.x0, sd, VKPOLY_COORD_BOUND, x0, err)
                || !checked_round_i64(s.y0, sd, VKPOLY_COORD_BOUND, y0, err)
                || !checked_round_i64(s.x1, sd, VKPOLY_COORD_BOUND, x1, err)
                || !checked_round_i64(s.y1, sd, VKPOLY_COORD_BOUND, y1, err)) {
                if (err.find("exceeds") != std::string::npos) grid_overflow_out = true;
                return false;
            }
            if (x0 == x1 && y0 == y1) {
                grid_overflow_out = true;
                return fail(err, "collapsed edge on integer grid");
            }
            psegs.push_back({BREP_PPROD_SEG_LINE, x0, y0, x1, y1, 0, 0,
                             static_cast<uint64_t>(s.entity_id)});
        }
        plps.push_back({st, lp.segs.size(), lp.is_hole ? 1ULL : 0ULL, li});
    }

    StrictPolyShell local_sh;
    if (!produce_poly_extrude(plps, psegs, iz0, iz1, sd,
                              static_cast<uint64_t>(bot_ent), static_cast<uint64_t>(top_ent),
                              local_sh, err)) {
        return false;
    }
    BrepXformMat3 mat{};
    bool is_id = false;
    if (!build_workplane_xform(u, v, n, orig, sd, mat, is_id, err)) {
        if (err.find("exceeds") != std::string::npos || err.find("tilted") != std::string::npos) {
            grid_overflow_out = true;
        }
        return false;
    }
    if (is_id) {
        out = std::move(local_sh);
    } else {
        if (!apply_xform_mat(local_sh, mat, out, err)) {
            if (err.find("exceeds") != std::string::npos) grid_overflow_out = true;
            return false;
        }
    }
    face_ents.resize(static_cast<size_t>(out.hdr.n_faces));
    for (uint64_t f = 0; f < out.hdr.n_faces; f++) {
        face_ents[static_cast<size_t>(f)] = static_cast<uint32_t>(out.faces[static_cast<size_t>(f)].topo_tag);
    }
    return true;
}

/* Cut a flush polygonal boss (e.g., rectangular boss in flange_bracket) onto an ANALYTIC cap! */
bool try_analytic_extrude_poly_boss(const StrictAnalyticSolid &host,
                                    const StrictPolyShell &boss_poly,
                                    const std::vector<uint32_t> &boss_fents,
                                    uint32_t boss_color,
                                    StrictAnalyticSolid &out,
                                    std::string &err) {
    if (host.meta.kind != AnalyticPrimKind::EXTRUDE_2D && host.meta.kind != AnalyticPrimKind::BOX) {
        return false;
    }
    if (!boss_poly.valid() || boss_poly.hdr.n_shells != 1ULL) return false;
    Vec3d n = host.meta.w_ax.unit();
    double zmin = 1e30, zmax = -1e30;
    for (uint64_t i = 0; i < boss_poly.hdr.n_verts; i++) {
        double vx, vy, vz;
        vert_to_double(boss_poly, i, vx, vy, vz);
        double zz = (Vec3d{vx, vy, vz} - host.meta.orig).dot(n);
        zmin = std::min(zmin, zz);
        zmax = std::max(zmax, zz);
    }
    double hz0 = host.meta.z0, hz1 = host.meta.z1;
    bool on_top = (std::fabs(zmin - hz1) < 1e-4 && zmax > hz1 + 1e-4);
    bool on_bot = (std::fabs(zmax - hz0) < 1e-4 && zmin < hz0 - 1e-4);
    if (!on_top && !on_bot) return false;

    /* Find the boss bottom/contact planar face lying on z_cap and STRICTLY verify boss_poly
     * is an exact right prism extruded along n (P0-5: reject chamfered/tapered/non-prism solids!). */
    double z_cap = on_top ? hz1 : hz0;
    double z_end = on_top ? zmax : zmin;
    int64_t contact_f = -1, end_f = -1;
    uint32_t end_ent = 0u;
    int n_cap_faces = 0, n_end_faces = 0, n_side_faces = 0;
    for (uint64_t f = 0; f < boss_poly.hdr.n_faces; f++) {
        const VkPolySurf &sf = boss_poly.surfs[static_cast<size_t>(boss_poly.faces[static_cast<size_t>(f)].surf_id)];
        Vec3d fn = Vec3d{static_cast<double>(sf.p0), static_cast<double>(sf.p1), static_cast<double>(sf.p2)}.unit();
        if (sf.orient < 0LL) fn = fn * -1.0;
        double d_align = std::fabs(fn.dot(n));
        if (std::fabs(d_align - 1.0) <= 1e-5) {
            const VkPolyLoop &lp = boss_poly.loops[static_cast<size_t>(boss_poly.faces[static_cast<size_t>(f)].first_loop)];
            double vx, vy, vz;
            vert_to_double(boss_poly, boss_poly.hes[static_cast<size_t>(lp.first_he)].v0, vx, vy, vz);
            double zz = (Vec3d{vx, vy, vz} - host.meta.orig).dot(n);
            if (std::fabs(zz - z_cap) < 1e-4 && boss_poly.faces[static_cast<size_t>(f)].n_loops == 1ULL) {
                contact_f = static_cast<int64_t>(f);
                n_cap_faces++;
            } else if (std::fabs(zz - z_end) < 1e-4 && boss_poly.faces[static_cast<size_t>(f)].n_loops == 1ULL) {
                end_f = static_cast<int64_t>(f);
                n_end_faces++;
                if (f < boss_fents.size()) end_ent = boss_fents[static_cast<size_t>(f)];
            } else {
                return false;
            }
        } else if (d_align <= 1e-5) {
            n_side_faces++;
        } else {
            /* Slanted / chamfered / tapered face -> NOT a right prism! Fail closed! */
            return false;
        }
    }
    if (contact_f < 0 || end_f < 0 || n_cap_faces != 1 || n_end_faces != 1) return false;

    /* Extract 2D polygon of boss contact loop and verify exact right-prism vertex & face bijection! */
    const VkPolyLoop &clp = boss_poly.loops[static_cast<size_t>(boss_poly.faces[static_cast<size_t>(contact_f)].first_loop)];
    const size_t nb_chk = static_cast<size_t>(clp.n_hes);
    if (nb_chk < 3
        || boss_poly.hdr.n_verts != 2ULL * nb_chk
        || boss_poly.hdr.n_faces != nb_chk + 2ULL
        || n_side_faces != static_cast<int>(nb_chk)) {
        return false;
    }
    const VkPolyLoop &elp = boss_poly.loops[static_cast<size_t>(boss_poly.faces[static_cast<size_t>(end_f)].first_loop)];
    if (elp.n_hes != nb_chk) return false;

    std::vector<std::pair<double, double>> bpts;
    std::vector<Vec3d> cap_v3s;
    uint64_t cur = clp.first_he;
    for (uint64_t k = 0; k < clp.n_hes; k++, cur = boss_poly.hes[static_cast<size_t>(cur)].next) {
        double vx, vy, vz;
        vert_to_double(boss_poly, boss_poly.hes[static_cast<size_t>(cur)].v0, vx, vy, vz);
        Vec3d p{vx, vy, vz};
        Vec3d rel = p - host.meta.orig;
        if (std::fabs(rel.dot(n) - z_cap) > 1e-4) return false;
        cap_v3s.push_back(p);
        bpts.push_back({rel.dot(host.meta.u_ax), rel.dot(host.meta.v_ax)});
    }
    /* Verify every contact vertex has an exact extruded twin at p + (z_end - z_cap)*n in boss_poly! */
    std::vector<Vec3d> end_v3s;
    cur = elp.first_he;
    for (uint64_t k = 0; k < elp.n_hes; k++, cur = boss_poly.hes[static_cast<size_t>(cur)].next) {
        double vx, vy, vz;
        vert_to_double(boss_poly, boss_poly.hes[static_cast<size_t>(cur)].v0, vx, vy, vz);
        end_v3s.push_back({vx, vy, vz});
    }
    for (const Vec3d &cp : cap_v3s) {
        Vec3d want = cp + n * (z_end - z_cap);
        bool matched = false;
        for (const Vec3d &ep : end_v3s) {
            if ((ep - want).norm() < 1e-4) { matched = true; break; }
        }
        if (!matched) return false;
    }
    /* Orient bpts CW around +n for top cap inner loop, or CCW around +n for bottom cap inner loop. */
    double area2 = 0.0;
    for (size_t i = 0; i < bpts.size(); i++) {
        size_t j = (i + 1) % bpts.size();
        area2 += bpts[i].first * bpts[j].second - bpts[j].first * bpts[i].second;
    }
    bool want_ccw_n = !on_top;
    if ((want_ccw_n && area2 < 0.0) || (!want_ccw_n && area2 > 0.0)) {
        std::reverse(bpts.begin(), bpts.end());
        area2 = -area2;
    }
    /* Verify strict interiority: every boss vertex & edge midpoint MUST lie strictly inside host outer contour
     * and strictly outside every existing hole (no boundary touch or overhang -> zero BOPAlgo SelfIntersect!). */
    if (host.meta.profile_loops.empty()) return false;
    auto pt_in_analytic_loop = [](const AnalyticLoop2D &lp, double px, double py) -> bool {
        bool inside = false;
        auto cast = [&](double ax, double ay, double bx, double by) {
            if (((ay > py) != (by > py)) && (px < (bx - ax) * (py - ay) / (by - ay) + ax)) {
                inside = !inside;
            }
        };
        for (const auto &s : lp.segs) {
            if (!s.is_arc) { cast(s.x0, s.y0, s.x1, s.y1); continue; }
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double da = a1 - a0;
            if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
            else       { while (da >= -1e-12) da -= 2.0 * kPi; }
            const int N = 16;
            double px0 = s.x0, py0 = s.y0;
            for (int k = 1; k <= N; k++) {
                double th = a0 + da * (static_cast<double>(k) / N);
                double px1 = (k == N) ? s.x1 : (s.cx + s.radius * std::cos(th));
                double py1 = (k == N) ? s.y1 : (s.cy + s.radius * std::sin(th));
                cast(px0, py0, px1, py1);
                px0 = px1; py0 = py1;
            }
        }
        return inside;
    };
    auto pt_in_poly_2d = [&](double px, double py) -> bool {
        bool inside = false;
        for (size_t i = 0; i < bpts.size(); i++) {
            size_t j = (i + 1) % bpts.size();
            double ax = bpts[i].first, ay = bpts[i].second;
            double bx = bpts[j].first, by = bpts[j].second;
            if (((ay > py) != (by > py)) && (px < (bx - ax) * (py - ay) / (by - ay) + ax)) {
                inside = !inside;
            }
        }
        return inside;
    };
    const auto &occ_cap = on_top ? host.meta.occupied_top : host.meta.occupied_bot;
    /* P0-B (1): Every boss vertex MUST lie strictly inside host outer loop & outside all holes/cap features. */
    for (size_t i = 0; i < bpts.size(); i++) {
        double tx = bpts[i].first, ty = bpts[i].second;
        if (!pt_in_analytic_loop(host.meta.profile_loops[0], tx, ty)) return false;
        for (size_t li = 1; li < host.meta.profile_loops.size(); li++) {
            if (pt_in_analytic_loop(host.meta.profile_loops[li], tx, ty)) return false;
        }
        for (const auto &olp : occ_cap) {
            if (pt_in_analytic_loop(olp, tx, ty)) return false;
        }
    }
    /* P0-B (2): NO vertex or arc sample of any existing hole or cap feature may lie inside the boss
     * (blocks bosses that enclose a smaller hole/pocket/boss!). */
    auto loop_strictly_outside_boss = [&](const AnalyticLoop2D &lp) -> bool {
        for (const auto &s : lp.segs) {
            if (pt_in_poly_2d(s.x0, s.y0)) return false;
            if (s.is_arc) {
                double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
                double da = a1 - a0;
                if (s.ccw) { while (da <= 1e-12) da += 2.0 * kPi; }
                else       { while (da >= -1e-12) da -= 2.0 * kPi; }
                for (int k = 1; k <= 3; k++) {
                    double th = a0 + da * (static_cast<double>(k) / 4.0);
                    if (pt_in_poly_2d(s.cx + s.radius * std::cos(th), s.cy + s.radius * std::sin(th))) {
                        return false;
                    }
                }
            }
        }
        return true;
    };
    for (size_t li = 1; li < host.meta.profile_loops.size(); li++) {
        if (!loop_strictly_outside_boss(host.meta.profile_loops[li])) return false;
    }
    for (const auto &olp : occ_cap) {
        if (!loop_strictly_outside_boss(olp)) return false;
    }
    /* P0-B (3): Exact 2D edge-to-segment and edge-to-arc distance > 1e-3 against ALL profile loops
     * (including concave outer loop li==0!) and ALL cap features (blocks edge-crossing bosses!). */
    for (size_t i = 0; i < bpts.size(); i++) {
        size_t j = (i + 1) % bpts.size();
        double ax = bpts[i].first, ay = bpts[i].second;
        double bx = bpts[j].first, by = bpts[j].second;
        for (const auto &plp : host.meta.profile_loops) {
            for (const auto &s : plp.segs) {
                if (seg_to_analytic_seg_dist_2d(ax, ay, bx, by, s) <= 1e-3) return false;
            }
        }
        for (const auto &olp : occ_cap) {
            for (const auto &s : olp.segs) {
                if (seg_to_analytic_seg_dist_2d(ax, ay, bx, by, s) <= 1e-3) return false;
            }
        }
    }
    /* P0-B (4): Validate complete resulting cap topology via verified earclip_face_2d! */
    const size_t nb = bpts.size();
    AnalyticLoop2D occ_lp;
    occ_lp.is_hole = true;
    for (size_t k = 0; k < nb; k++) {
        size_t kn = (k + 1) % nb;
        occ_lp.segs.push_back({false, bpts[k].first, bpts[k].second,
                               bpts[kn].first, bpts[kn].second, 0, 0, 0, false, 0u});
    }
    {
        std::vector<AnalyticLoop2D> cap_check = host.meta.profile_loops;
        cap_check.insert(cap_check.end(), occ_cap.begin(), occ_cap.end());
        cap_check.push_back(occ_lp);
        std::string cap_err;
        if (!validate_analytic_cap_loops(cap_check, cap_err)) return false;
    }
    /* Check all boss points lie inside host bbox (and not outside host outer contour). */
    auto to_3d = [&](double x2, double y2, double zz) -> Vec3d {
        return host.meta.orig + host.meta.u_ax * x2 + host.meta.v_ax * y2 + n * zz;
    };
    out = host;
    out.has_vkab_grid = false;
    out.meta.kind = AnalyticPrimKind::GENERAL;
    uint32_t cap_fid = on_top ? 1u : 0u;
    std::vector<uint32_t> vc(nb), ve(nb), ec(nb), ee(nb), ev(nb);
    for (size_t k = 0; k < nb; k++) {
        vc[k] = out.add_vert(to_3d(bpts[k].first, bpts[k].second, z_cap));
        ve[k] = out.add_vert(to_3d(bpts[k].first, bpts[k].second, z_end));
        ev[k] = out.add_edge_line(vc[k], ve[k]);
    }
    for (size_t k = 0; k < nb; k++) {
        size_t kn = (k + 1) % nb;
        ec[k] = out.add_edge_line(vc[k], vc[kn]);
        ee[k] = out.add_edge_line(ve[k], ve[kn]);
    }

    std::vector<std::vector<std::vector<int>>> all_face_loops(out.faces.size());
    for (size_t fi = 0; fi < out.faces.size(); fi++) {
        const auto &fc = out.faces[fi];
        for (uint32_t lk = 0; lk < fc.loop_cnt; lk++) {
            const auto &lp = out.loops[fc.loop_start + lk];
            std::vector<int> se;
            for (uint32_t hk = 0; hk < lp.he_cnt; hk++) {
                const auto &h = out.hes[lp.he_start + hk];
                se.push_back(h.sense ? static_cast<int>(h.geom_edge_id + 1u)
                                     : -static_cast<int>(h.geom_edge_id + 1u));
            }
            all_face_loops[fi].push_back(std::move(se));
        }
    }
    std::vector<int> hole_se(nb);
    for (size_t k = 0; k < nb; k++) hole_se[k] = static_cast<int>(ec[k] + 1u);
    all_face_loops[cap_fid].push_back(std::move(hole_se));

    auto old_faces = out.faces;
    auto old_fmeta = out.face_meta;
    out.loops.clear(); out.hes.clear(); out.faces.clear(); out.face_meta.clear();
    out.shells[0].face_start = 0u; out.shells[0].face_cnt = 0u;
    for (size_t fi = 0; fi < old_faces.size(); fi++) {
        out.add_face_loops(old_faces[fi].surf_kind, old_faces[fi].orient,
                           old_faces[fi].frame, old_faces[fi].r_major_s, old_faces[fi].r_minor_s,
                           all_face_loops[fi], old_fmeta[fi].entity_id, old_fmeta[fi].color_rgba);
    }
    for (size_t k = 0; k < nb; k++) {
        size_t kn = (k + 1) % nb;
        Vec3d p0 = to_3d(bpts[k].first, bpts[k].second, z_cap);
        Vec3d p1 = to_3d(bpts[kn].first, bpts[kn].second, z_cap);
        Vec3d p2 = to_3d(bpts[k].first, bpts[k].second, z_end);
        Vec3d wn = ((p0 - p1).cross(p2 - p1)).unit(); /* outward from boss wall! */
        out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u, make_s6_frame(p0, wn, (p0 - p1).unit()),
                           0ULL, 0ULL,
                           {-static_cast<int>(ec[k] + 1u), static_cast<int>(ev[k] + 1u),
                            static_cast<int>(ee[k] + 1u), -static_cast<int>(ev[kn] + 1u)},
                           0u, boss_color);
    }
    std::vector<int> end_se(nb);
    for (size_t k = 0; k < nb; k++) end_se[k] = -static_cast<int>(ee[nb - 1 - k] + 1u);
    Vec3d end_n = on_top ? n : (n * -1.0);
    out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u,
                       make_s6_frame(to_3d(bpts[0].first, bpts[0].second, z_end), end_n, host.meta.u_ax),
                       0ULL, 0ULL, end_se, end_ent, boss_color);

    if (!out.finalize_twins(err)) return false;
    out.exact_volume = host.exact_volume + 0.5 * std::fabs(area2) * std::fabs(z_end - z_cap);
    out.meta = host.meta;
    out.meta.kind = AnalyticPrimKind::EXTRUDE_2D;
    out.meta.has_3d_features = true;
    if (on_top) out.meta.occupied_top.push_back(std::move(occ_lp));
    else        out.meta.occupied_bot.push_back(std::move(occ_lp));
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* Certified geometric containment for nested BREP_WITH_VOIDS cavities (P0-2):
 * NEVER trusts raw AABB containment on curved/concave hosts (e.g. Sphere or Torus)! */
bool analytic_strictly_contains(const StrictAnalyticSolid &outer, const StrictAnalyticSolid &inner) {
    if (outer.solids.size() != 1u || outer.shells.size() != 1u
        || inner.solids.size() != 1u || inner.shells.size() != 1u) {
        return false;
    }
    constexpr double kEps = 1e-4;
    if (outer.meta.kind == AnalyticPrimKind::BOX) {
        for (int k = 0; k < 3; k++) {
            if (!(inner.meta.bmin[k] > outer.meta.bmin[k] + kEps
                  && inner.meta.bmax[k] < outer.meta.bmax[k] - kEps)) {
                return false;
            }
        }
        return true;
    }
    if (outer.meta.kind == AnalyticPrimKind::SPHERE) {
        if (inner.meta.kind == AnalyticPrimKind::SPHERE) {
            return (inner.meta.orig - outer.meta.orig).norm() + inner.meta.r1 < outer.meta.r1 - kEps;
        }
        /* Sound sufficient check: all 8 corners of inner's conservative AABB strictly inside Sphere! */
        for (int ix = 0; ix < 2; ix++) {
            for (int iy = 0; iy < 2; iy++) {
                for (int iz = 0; iz < 2; iz++) {
                    Vec3d c{ix ? inner.meta.bmax[0] : inner.meta.bmin[0],
                            iy ? inner.meta.bmax[1] : inner.meta.bmin[1],
                            iz ? inner.meta.bmax[2] : inner.meta.bmin[2]};
                    if ((c - outer.meta.orig).norm() >= outer.meta.r1 - kEps) return false;
                }
            }
        }
        return true;
    }
    if (outer.meta.kind == AnalyticPrimKind::CYLINDER) {
        Vec3d ax = outer.meta.w_ax.unit();
        for (int ix = 0; ix < 2; ix++) {
            for (int iy = 0; iy < 2; iy++) {
                for (int iz = 0; iz < 2; iz++) {
                    Vec3d c{ix ? inner.meta.bmax[0] : inner.meta.bmin[0],
                            iy ? inner.meta.bmax[1] : inner.meta.bmin[1],
                            iz ? inner.meta.bmax[2] : inner.meta.bmin[2]};
                    Vec3d d = c - outer.meta.orig;
                    double z = d.dot(ax);
                    double rad = (d - ax * z).norm();
                    if (!(z > outer.meta.z0 + kEps && z < outer.meta.z1 - kEps
                          && rad < outer.meta.r1 - kEps)) {
                        return false;
                    }
                }
            }
        }
        return true;
    }
    return false;
}

bool bbox_disjoint(const double a_min[3], const double a_max[3],
                   const double b_min[3], const double b_max[3]) {
    for (int k = 0; k < 3; k++) {
        if (a_max[k] < b_min[k] - 1e-3 || b_max[k] < a_min[k] - 1e-3) return true;
    }
    return false;
}

} // namespace

uint64_t CagStrictTotalX64Calls() { return slvs_vkstrict::total_x64_calls(); }
void CagStrictResetX64Calls()     { slvs_vkstrict::reset_x64_calls(); }

std::shared_ptr<CagStrictShell> CagStrictExtrude(
    const SBezierLoopSetSet &sblss, Vector tbot, Vector ttop,
    Group *g, Sketch *sketch, std::string *status_out) {
    const uint64_t x0 = total_x64_calls();
    if (sblss.l.n == 0) {
        if (status_out) *status_out = fmt_fail_closed("EMPTY_SKETCH_LOOPS");
        return nullptr;
    }
    Vec3d dv = to_v3(ttop.Minus(tbot));
    double depth = dv.norm();
    if (!(depth > 1e-7)) {
        if (status_out) *status_out = fmt_fail_closed("ZERO_EXTRUDE_DEPTH");
        return nullptr;
    }
    Vec3d ext_u = dv.unit();
    uint32_t bot_ent = g ? g->Remap(Entity::NO_ENTITY, Group::REMAP_BOTTOM).v : 0u;
    uint32_t top_ent = g ? g->Remap(Entity::NO_ENTITY, Group::REMAP_TOP).v : 0u;
    uint32_t col_u32 = g ? g->color.ToPackedInt() : 0xFF80A0C0u;

    auto res = std::make_shared<CagStrictShell>();
    res->color_rgba = col_u32;

    for (int is = 0; is < sblss.l.n; is++) {
        const SBezierLoopSet &sbls = sblss.l[is];
        Vec3d orig, u, v, n;
        if (!extract_loopset_basis(sbls, ttop.Minus(tbot), orig, u, v, n)) {
            if (status_out) *status_out = fmt_fail_closed("DEGENERATE_WORKPLANE");
            return nullptr;
        }
        /* Reject oblique/skewed extrusions fail-closed (require ext direction perpendicular to sketch). */
        if (ext_u.cross(n).norm() > 1e-3) {
            if (status_out) *status_out = fmt_fail_closed("SKEWED_EXTRUDE_UNSUPPORTED");
            return nullptr;
        }
        double z0 = to_v3(tbot).dot(n), z1 = to_v3(ttop).dot(n);
        uint32_t eff_bot = bot_ent, eff_top = top_ent;
        if (z1 < z0) { std::swap(z0, z1); std::swap(eff_bot, eff_top); }

        std::vector<AnalyticLoop2D> loops;
        bool all_linear = true, is_single_circle = false;
        std::string err;
        if (!extract_analytic_loops(sbls, orig, u, v, n, g, sketch, loops,
                                    all_linear, is_single_circle, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }

        if (all_linear && (res->kind == CagStrictShell::Kind::EMPTY || res->kind == CagStrictShell::Kind::POLY)) {
            StrictPolyShell island_poly;
            std::vector<uint32_t> island_fents;
            std::string perr;
            bool grid_overflow = false;
            if (build_poly_extrude_island(loops, orig, u, v, n, z0, z1, eff_bot, eff_top,
                                          island_poly, island_fents, grid_overflow, perr)) {
                if (res->kind == CagStrictShell::Kind::EMPTY) {
                    res->kind = CagStrictShell::Kind::POLY;
                    res->poly = std::move(island_poly);
                    res->poly_face_entities = std::move(island_fents);
                } else {
                    StrictPolyShell merged;
                    if (!merge_disjoint_shells(res->poly, island_poly, merged, perr)) {
                        if (status_out) *status_out = fmt_fail_closed("MULTI_ISLAND_POLY_MERGE: " + perr);
                        return nullptr;
                    }
                    res->poly = std::move(merged);
                    res->poly_face_entities.insert(res->poly_face_entities.end(),
                                                   island_fents.begin(), island_fents.end());
                }
                continue;
            }
            /* P1-5: Only promote to analytic StepExportV3 on explicit integer-grid overflow;
             * geometric/topological invalidity MUST fail closed immediately! */
            if (!grid_overflow) {
                if (status_out) *status_out = fmt_fail_closed(perr);
                return nullptr;
            }
        }

        /* Exact analytic curved/multi-loop extrusion via StepExportV3 + VKernelAnalyticBool validators! */
        StrictAnalyticSolid island_an;
        if (!build_analytic_extrude_2d(orig, u, v, n, z0, z1, loops, eff_bot, eff_top,
                                       col_u32, island_an, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
        if (is_single_circle) {
            island_an.meta.kind = AnalyticPrimKind::CYLINDER;
            island_an.meta.orig = orig + u * loops[0].segs[0].cx + v * loops[0].segs[0].cy + n * z0;
            island_an.meta.r1 = loops[0].segs[0].radius;
            island_an.meta.z0 = 0.0;
            island_an.meta.z1 = z1 - z0;
        }
        if (res->kind == CagStrictShell::Kind::EMPTY) {
            res->kind = CagStrictShell::Kind::ANALYTIC;
            res->analytic = std::move(island_an);
        } else {
            if (res->kind == CagStrictShell::Kind::POLY) {
                StrictAnalyticSolid prev_an;
                if (!poly_shell_to_analytic_solid(res->poly, col_u32, prev_an, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                res->analytic = std::move(prev_an);
                res->poly = {};
                res->kind = CagStrictShell::Kind::ANALYTIC;
            }
            StrictAnalyticSolid merged;
            if (!merge_analytic_solids(res->analytic, island_an, /*as_void=*/false, merged, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            res->analytic = std::move(merged);
        }
    }
    if (status_out) {
        const char *tag = (res->kind == CagStrictShell::Kind::POLY) ? "VKPOLY EXTRUDE" : "VKANALYTIC EXTRUDE";
        *status_out = fmt_verified(tag, total_x64_calls() - x0);
    }
    return res;
}

std::shared_ptr<CagStrictShell> CagStrictLatheRevolve(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef,
    Group *g, Sketch *sketch, std::string *status_out) {
    (void)sketch;
    const uint64_t x0 = total_x64_calls();
    if (sblss.l.n != 1 || sblss.l[0].l.n == 0) {
        if (status_out) *status_out = fmt_fail_closed("LATHE_EMPTY_OR_MULTI_ISLAND");
        return nullptr;
    }
    Vec3d ax = to_v3(axis).unit();
    Vec3d p0 = to_v3(pt);
    if (ax.norm() < 0.5) {
        if (status_out) *status_out = fmt_fail_closed("DEGENERATE_REVOLVE_AXIS");
        return nullptr;
    }
    double span = std::fabs(anglef - angles);
    bool full_360 = (span >= 2.0 * kPi - 1e-4);
    uint32_t col_u32 = g ? g->color.ToPackedInt() : 0xFF80A0C0u;

    const SBezierLoopSet &sbls = sblss.l[0];
    /* Determine meridional half-plane basis: r_dir perpendicular to ax in sketch plane, z_dir = ax. */
    Vec3d sk_n = to_v3(sbls.normal).unit();
    if (std::fabs(sk_n.dot(ax)) > 1e-3) {
        if (status_out) *status_out = fmt_fail_closed("REVOLVE_AXIS_NOT_IN_SKETCH_PLANE");
        return nullptr;
    }
    Vec3d r_dir = sk_n.cross(ax).unit();
    /* Ensure r_dir points toward positive-r side of profile. */
    double r_sum = 0.0;
    for (int bi = 0; bi < sbls.l[0].l.n; bi++) {
        r_sum += (to_v3(sbls.l[0].l[bi].Start()) - p0).dot(r_dir);
    }
    if (r_sum < 0.0) { r_dir = r_dir * -1.0; sk_n = r_dir.cross(ax).unit(); }

    /* Check curve degrees and extract meridional profile (r, z). */
    std::vector<AnalyticLoop2D> loops;
    bool all_linear = true, is_single_circle = false;
    std::string err;
    if (!extract_analytic_loops(sbls, p0, r_dir, ax, sk_n, g, nullptr, loops,
                                all_linear, is_single_circle, err)) {
        if (status_out) *status_out = fmt_fail_closed(err);
        return nullptr;
    }
    /* Verify profile does not cross axis (all r >= -1e-4). */
    for (const auto &lp : loops) {
        for (const auto &s : lp.segs) {
            if (s.x0 < -1e-4 || s.x1 < -1e-4) {
                if (status_out) *status_out = fmt_fail_closed("REVOLVE_PROFILE_CROSSES_AXIS");
                return nullptr;
            }
        }
    }

    /* 1. Exact Analytic Full-360 Quadric/Torus Recognition (Cylinder, Hollow Tube, Cone/Frustum, Sphere, Torus)! */
    if (full_360 && loops.size() == 1) {
        const auto &segs = loops[0].segs;
        /* 1a. Full circle off-axis -> Exact Analytic Non-Spindle Torus! */
        if (is_single_circle && segs[0].cx > segs[0].radius + 1e-4) {
            auto res = std::make_shared<CagStrictShell>();
            res->kind = CagStrictShell::Kind::ANALYTIC;
            res->color_rgba = col_u32;
            if (!build_analytic_torus(p0 + ax * segs[0].cy, ax, segs[0].cx, segs[0].radius,
                                      col_u32, res->analytic, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            if (status_out) *status_out = fmt_verified("VKANALYTIC TORUS LATHE", total_x64_calls() - x0);
            return res;
        }
        /* 1b. Semicircle on axis + diameter on axis -> Exact Analytic Sphere! */
        if (!all_linear) {
            bool all_on_sph = true;
            double cz_s = 0.0, rad_s = 0.0;
            bool got_arc = false;
            for (const auto &s : segs) {
                if (s.is_arc) {
                    if (!got_arc) { cz_s = s.cy; rad_s = s.radius; got_arc = true; }
                    if (std::fabs(s.cx) > 1e-4 || std::fabs(s.cy - cz_s) > 1e-4
                        || std::fabs(s.radius - rad_s) > 1e-4) {
                        all_on_sph = false; break;
                    }
                } else {
                    if (std::fabs(s.x0) > 1e-4 || std::fabs(s.x1) > 1e-4) {
                        all_on_sph = false; break;
                    }
                }
            }
            if (got_arc && all_on_sph && rad_s > 1e-5) {
                auto res = std::make_shared<CagStrictShell>();
                res->kind = CagStrictShell::Kind::ANALYTIC;
                res->color_rgba = col_u32;
                if (!build_analytic_sphere(p0 + ax * cz_s, rad_s, col_u32, res->analytic, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                if (status_out) *status_out = fmt_verified("VKANALYTIC SPHERE LATHE", total_x64_calls() - x0);
                return res;
            }
        }
        /* 1c. Axis-aligned rectangle -> Exact Analytic Cylinder or Hollow Tube;
         *     Right triangle / trapezoid -> Exact Analytic Cone / Frustum! */
        if (all_linear && (segs.size() == 3 || segs.size() == 4)) {
            double rmin = 1e30, rmax = -1e30, zmin = 1e30, zmax = -1e30;
            for (const auto &s : segs) {
                rmin = std::min(rmin, s.x0); rmax = std::max(rmax, s.x0);
                zmin = std::min(zmin, s.y0); zmax = std::max(zmax, s.y0);
            }
            bool all_on_rect_edges = true;
            for (const auto &s : segs) {
                bool horiz = std::fabs(s.y0 - s.y1) < 1e-4;
                bool vert  = std::fabs(s.x0 - s.x1) < 1e-4;
                if (!horiz && !vert) { all_on_rect_edges = false; break; }
            }
            if (all_on_rect_edges && segs.size() == 4 && zmax - zmin > 1e-5 && rmax > 1e-5) {
                auto res = std::make_shared<CagStrictShell>();
                res->kind = CagStrictShell::Kind::ANALYTIC;
                res->color_rgba = col_u32;
                bool ok = (rmin < 1e-4)
                    ? build_analytic_cylinder(p0 + ax * zmin, ax, rmax, zmax - zmin, col_u32, res->analytic, err)
                    : build_analytic_hollow_cylinder(p0 + ax * zmin, ax, rmax, rmin, zmax - zmin, col_u32, res->analytic, err);
                if (!ok) { if (status_out) *status_out = fmt_fail_closed(err); return nullptr; }
                if (status_out) *status_out = fmt_verified("VKANALYTIC CYLINDER LATHE", total_x64_calls() - x0);
                return res;
            }
            /* P0-5: Strictly verify right triangle or right trapezoid on axis (rmin == 0):
             * EVERY segment must be on r==0, horizontal at z==zmin, horizontal at z==zmax,
             * or the SINGLE slant edge connecting (r_at_zmin, zmin) to (r_at_zmax, zmax) —
             * strictly ZERO vertical edges at r > 0 (rejects funnels & cylinder+cone profiles)! */
            if (rmin < 1e-4 && zmax - zmin > 1e-5 && rmax > 1e-5) {
                double r_at_zmin = -1.0, r_at_zmax = -1.0;
                int n_axis = 0, n_zmin = 0, n_zmax = 0, n_slant = 0;
                bool valid_cone = true;
                AnalyticSeg2D slant_seg{};
                for (const auto &s : segs) {
                    bool is_axis = (std::fabs(s.x0) < 1e-4 && std::fabs(s.x1) < 1e-4);
                    bool is_zmin = (std::fabs(s.y0 - zmin) < 1e-4 && std::fabs(s.y1 - zmin) < 1e-4);
                    bool is_zmax = (std::fabs(s.y0 - zmax) < 1e-4 && std::fabs(s.y1 - zmax) < 1e-4);
                    bool is_slant = (std::fabs(s.y0 - s.y1) > 1e-4 && std::fabs(s.x0 - s.x1) > 1e-4);
                    if (is_axis) { n_axis++; }
                    else if (is_zmin) { n_zmin++; r_at_zmin = std::max({r_at_zmin, s.x0, s.x1}); }
                    else if (is_zmax) { n_zmax++; r_at_zmax = std::max({r_at_zmax, s.x0, s.x1}); }
                    else if (is_slant) { n_slant++; slant_seg = s; }
                    else { valid_cone = false; break; }
                }
                if (valid_cone && n_axis == 1 && n_slant == 1) {
                    if (r_at_zmin < 0.0) r_at_zmin = 0.0;
                    if (r_at_zmax < 0.0) r_at_zmax = 0.0;
                    bool slant_ok =
                        ((std::fabs(slant_seg.x0 - r_at_zmin) < 1e-4 && std::fabs(slant_seg.y0 - zmin) < 1e-4
                          && std::fabs(slant_seg.x1 - r_at_zmax) < 1e-4 && std::fabs(slant_seg.y1 - zmax) < 1e-4)
                      || (std::fabs(slant_seg.x1 - r_at_zmin) < 1e-4 && std::fabs(slant_seg.y1 - zmin) < 1e-4
                          && std::fabs(slant_seg.x0 - r_at_zmax) < 1e-4 && std::fabs(slant_seg.y0 - zmax) < 1e-4));
                    bool caps_ok = (segs.size() == 3)
                        ? ((n_zmin + n_zmax == 1) && (r_at_zmin < 1e-4 || r_at_zmax < 1e-4))
                        : (n_zmin == 1 && n_zmax == 1 && r_at_zmin > 1e-4 && r_at_zmax > 1e-4);
                    if (slant_ok && caps_ok && std::fabs(r_at_zmin - r_at_zmax) > 1e-5) {
                        auto res = std::make_shared<CagStrictShell>();
                        res->kind = CagStrictShell::Kind::ANALYTIC;
                        res->color_rgba = col_u32;
                        if (!build_analytic_cone_frustum(p0 + ax * zmin, ax, r_at_zmin, r_at_zmax,
                                                         zmax - zmin, col_u32, res->analytic, err)) {
                            if (status_out) *status_out = fmt_fail_closed(err);
                            return nullptr;
                        }
                        if (status_out) *status_out = fmt_verified("VKANALYTIC CONE LATHE", total_x64_calls() - x0);
                        return res;
                    }
                }
            }
        }
    }

    /* 2. General Planar Polygon Revolve (Full 360 or Partial) via verified ProfileProd + VKernelPoly! */
    if (!all_linear) {
        if (status_out) *status_out = fmt_fail_closed("CURVED_REVOLVE_UNSUPPORTED");
        return nullptr;
    }
    std::vector<double> vals = {p0.x, p0.y, p0.z};
    for (const auto &lp : loops) {
        for (const auto &s : lp.segs) { vals.push_back(s.x0); vals.push_back(s.y0); }
    }
    int64_t sd = choose_scale_den(vals, err);
    if (!sd) { if (status_out) *status_out = fmt_fail_closed(err); return nullptr; }

    std::vector<BrepProfLoop> plps;
    std::vector<BrepProfSeg>  psegs;
    for (size_t li = 0; li < loops.size(); li++) {
        AnalyticLoop2D lp = loops[li];
        double area = compute_analytic_loop_signed_area(lp);
        bool want_ccw = !lp.is_hole;
        if ((want_ccw && area < 0.0) || (!want_ccw && area > 0.0)) {
            std::reverse(lp.segs.begin(), lp.segs.end());
            for (auto &s : lp.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); }
        }
        uint64_t st = psegs.size();
        for (const auto &s : lp.segs) {
            int64_t r0 = 0, z0 = 0, r1 = 0, z1 = 0;
            if (!checked_round_i64(std::max(0.0, s.x0), sd, VKPOLY_COORD_BOUND, r0, err)
                || !checked_round_i64(s.y0, sd, VKPOLY_COORD_BOUND, z0, err)
                || !checked_round_i64(std::max(0.0, s.x1), sd, VKPOLY_COORD_BOUND, r1, err)
                || !checked_round_i64(s.y1, sd, VKPOLY_COORD_BOUND, z1, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            if (r0 == r1 && z0 == z1) continue;
            psegs.push_back({BREP_PPROD_SEG_LINE, r0, z0, r1, z1, 0, 0,
                             static_cast<uint64_t>(s.entity_id)});
        }
        plps.push_back({st, psegs.size() - st, lp.is_hole ? 1ULL : 0ULL, li});
    }
    /* P0-3: Exact ProfileProd BrepProfRevolveParams ABI (`q_quads` in 0..3 full 90-deg quadrants,
     * `t_num / t_den = tan(rem / 2)` for rem in [0, pi/2)), plus exact `angles` start rotation! */
    if (!full_360 && !(span > 1e-6)) {
        if (status_out) *status_out = fmt_fail_closed("ZERO_REVOLVE_ANGLE");
        return nullptr;
    }
    BrepProfRevolveParams rev{};
    bool effective_full = full_360;
    if (!effective_full) {
        uint64_t q_quads = static_cast<uint64_t>(std::floor((span + 1e-9) / (0.5 * kPi)));
        if (q_quads >= 4ULL) {
            effective_full = true;
        } else {
            double rem = std::max(0.0, span - static_cast<double>(q_quads) * (0.5 * kPi));
            if (rem >= 0.5 * kPi - 1e-5) {
                q_quads++;
                rem = 0.0;
                if (q_quads >= 4ULL) effective_full = true;
            }
            if (!effective_full) {
                int64_t bp = 0, bq = 1;
                if (rem >= 1e-6) {
                    double t = std::tan(0.5 * rem);
                    /* Find rational Cayley tangent 0 < p < q within 2e-3 rad while minimizing s = p^2 + q^2
                     * so homogeneous vertex weights fit VKPOLY_COORD_BOUND during workplane transform! */
                    double max_coord = 1.0;
                    for (const auto &s : psegs) {
                        max_coord = std::max({max_coord, static_cast<double>(uabs_i64(s.x0)),
                                              static_cast<double>(uabs_i64(s.y0)),
                                              static_cast<double>(uabs_i64(s.x1)),
                                              static_cast<double>(uabs_i64(s.y1))});
                    }
                    bool found_t = false;
                    double best_err = 1e30;
                    int64_t best_s = INT64_MAX;
                    for (int64_t q = 2; q <= 128; q++) {
                        int64_t p = static_cast<int64_t>(std::llround(t * static_cast<double>(q)));
                        if (p < 1 || p >= q) continue;
                        uint64_t g = gcd_u64(static_cast<uint64_t>(p), static_cast<uint64_t>(q));
                        int64_t rp = p / static_cast<int64_t>(g), rq = q / static_cast<int64_t>(g);
                        int64_t s = rp * rp + rq * rq;
                        if (max_coord * static_cast<double>(s) > static_cast<double>(VKPOLY_COORD_BOUND)) continue;
                        double ang_err = std::fabs(rem - 2.0 * std::atan2(static_cast<double>(rp), static_cast<double>(rq)));
                        if (ang_err <= 2e-3 && (!found_t || s < best_s || (s == best_s && ang_err < best_err))) {
                            found_t = true; best_s = s; best_err = ang_err; bp = rp; bq = rq;
                            if (s <= 512 && ang_err <= 5e-4) break;
                        }
                    }
                    if (!found_t) {
                        /* Fallback: smallest angular error under 5e-3 rad regardless of s <= 4096. */
                        for (int64_t q = 2; q <= 64; q++) {
                            int64_t p = static_cast<int64_t>(std::llround(t * static_cast<double>(q)));
                            if (p < 1 || p >= q) continue;
                            uint64_t g = gcd_u64(static_cast<uint64_t>(p), static_cast<uint64_t>(q));
                            int64_t rp = p / static_cast<int64_t>(g), rq = q / static_cast<int64_t>(g);
                            double ang_err = std::fabs(rem - 2.0 * std::atan2(static_cast<double>(rp), static_cast<double>(rq)));
                            if (ang_err < best_err) { best_err = ang_err; bp = rp; bq = rq; found_t = true; }
                        }
                    }
                    if (!found_t || best_err > 5e-3) {
                        if (status_out) *status_out = fmt_fail_closed("PARTIAL_REVOLVE_CAYLEY_TOL_EXCEEDED");
                        return nullptr;
                    }
                }
                rev = {0ULL, q_quads, bp, bq, 0ULL, 0ULL, 0ULL, 0ULL};
            }
        }
    }
    if (effective_full) {
        rev = {1ULL, 0ULL, 0LL, 1LL, 0ULL, 0ULL, 0ULL, 0ULL};
    }

    StrictPolyShell local_sh, world_sh;
    if (!produce_revolve_planar(plps, psegs, rev, sd, local_sh, err)) {
        if (status_out) *status_out = fmt_fail_closed(err);
        return nullptr;
    }
    /* P0-3: Transform local revolve shell into world frame (r_dir, ly, ax) + p0, applying any
     * non-zero start_ang = min(angles, anglef) via exact 1-axis Cayley Z-rotation composed in
     * verified XformProd (avoids 4-component tilted-quaternion snapping loss on axis-aligned revolves!). */
    Vec3d ly = ax.cross(r_dir).unit();
    int64_t sd_eff = compute_w1_scale_den(local_sh);
    if (!sd_eff) {
        if (status_out) *status_out = fmt_fail_closed("REVOLVE_W1_SCALE_OVERFLOW");
        return nullptr;
    }
    BrepXformMat3 base_mat{};
    bool base_is_id = false;
    if (!build_workplane_xform(r_dir, ly, ax, p0, sd_eff, base_mat, base_is_id, err)) {
        if (status_out) *status_out = fmt_fail_closed(err);
        return nullptr;
    }
    double start_ang = (!effective_full) ? ((anglef >= angles) ? angles : anglef) : 0.0;
    /* Wrap start_ang into (-pi, pi]. */
    while (start_ang <= -kPi) start_ang += 2.0 * kPi;
    while (start_ang > kPi)   start_ang -= 2.0 * kPi;

    BrepXformMat3 rz{};
    bool has_start_rot = (std::fabs(start_ang) > 1e-9);
    if (has_start_rot) {
        int64_t max_n = 1;
        for (const auto &sf : local_sh.surfs) {
            if (sf.kind != VKPOLY_SURF_PLANE) continue;
            max_n = std::max<int64_t>({max_n, static_cast<int64_t>(uabs_i64(sf.p0)),
                                       static_cast<int64_t>(uabs_i64(sf.p1)),
                                       static_cast<int64_t>(uabs_i64(sf.p2))});
        }
        int64_t max_s = std::min<int64_t>(BREP_XFORM_COORD_BOUND,
            static_cast<int64_t>(VKPOLY_COORD_BOUND) / std::max<int64_t>(2LL * max_n, 1LL));
        /* Decompose start_ang = q90 * (pi/2) + rem with rem in [-pi/4, pi/4]. */
        int q90 = static_cast<int>(std::llround(start_ang / (0.5 * kPi)));
        double rem_s = start_ang - static_cast<double>(q90) * (0.5 * kPi);
        q90 = ((q90 % 4) + 4) % 4;
        int64_t best_a = 1, best_b = 0, best_s = 1;
        bool found_rz = (std::fabs(rem_s) < 1e-9);
        if (!found_rz) {
            double ts = std::tan(0.5 * rem_s);
            double best_err = 1e30;
            for (int pass = 0; pass < 2 && !found_rz; pass++) {
                double tol = (pass == 0) ? 2.5e-3 : 5e-3;
                for (int64_t q = 1; q <= BREP_XFORM_CAYLEY_BOUND; q++) {
                    int64_t p = static_cast<int64_t>(std::llround(ts * static_cast<double>(q)));
                    if (uabs_i64(p) > static_cast<uint64_t>(BREP_XFORM_CAYLEY_BOUND)) continue;
                    uint64_t g = gcd_u64(uabs_i64(p), static_cast<uint64_t>(q));
                    int64_t rp = p / static_cast<int64_t>(g), rq = q / static_cast<int64_t>(g);
                    int64_t ai = rq * rq - rp * rp, bi = 2LL * rp * rq, si = rq * rq + rp * rp;
                    uint64_t g2 = gcd_u64(gcd_u64(uabs_i64(ai), uabs_i64(bi)), static_cast<uint64_t>(si));
                    if (g2 > 1ULL) { ai /= static_cast<int64_t>(g2); bi /= static_cast<int64_t>(g2); si /= static_cast<int64_t>(g2); }
                    if (si < 1 || si > max_s) continue;
                    double ang_err = std::fabs(rem_s - std::atan2(static_cast<double>(bi), static_cast<double>(ai)));
                    if (ang_err <= tol && (!found_rz || si < best_s || (si == best_s && ang_err < best_err))) {
                        found_rz = true; best_a = ai; best_b = bi; best_s = si; best_err = ang_err;
                        if (si <= 64 && ang_err <= 1e-3) break;
                    }
                }
            }
        }
        if (!found_rz) {
            if (status_out) *status_out = fmt_fail_closed("PARTIAL_REVOLVE_START_ANGLE_CAYLEY_FAILED");
            return nullptr;
        }
        int64_t rc = best_a, rs = best_b;
        if (q90 == 1)      { rc = -best_b; rs =  best_a; }
        else if (q90 == 2) { rc = -best_a; rs = -best_b; }
        else if (q90 == 3) { rc =  best_b; rs = -best_a; }
        rz = {{rc, -rs, 0, rs, rc, 0, 0, 0, best_s}, best_s, 0, 0, 0, 1, 0, 0};
        int64_t ds_rz = 0;
        count_x64();
        if (leanqbe_brep_xform_check_ortho_mat(&rz, &ds_rz) != BREP_OK || ds_rz != 1) {
            if (status_out) *status_out = fmt_fail_closed("PARTIAL_REVOLVE_START_ORTHO_FAILED");
            return nullptr;
        }
    }

    if (!has_start_rot && base_is_id) {
        world_sh = std::move(local_sh);
    } else if (!has_start_rot) {
        if (!apply_xform_mat(local_sh, base_mat, world_sh, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
    } else if (base_is_id) {
        if (!apply_xform_mat(local_sh, rz, world_sh, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
    } else {
        BrepXformMat3 comp{};
        count_x64();
        if (leanqbe_brep_xform_compose_mat(&base_mat, &rz, &comp) == BREP_OK) {
            if (!apply_xform_mat(local_sh, comp, world_sh, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
        } else {
            StrictPolyShell mid_sh;
            if (!apply_xform_mat(local_sh, rz, mid_sh, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            int64_t sd_mid = compute_w1_scale_den(mid_sh);
            BrepXformMat3 bm2{};
            bool id2 = false;
            if (!sd_mid || !build_workplane_xform(r_dir, ly, ax, p0, sd_mid, bm2, id2, err)
                || !apply_xform_mat(mid_sh, bm2, world_sh, err)) {
                if (status_out) *status_out = fmt_fail_closed(err.empty() ? "REVOLVE_MID_XFORM_OVERFLOW" : err);
                return nullptr;
            }
        }
    }

    auto res = std::make_shared<CagStrictShell>();
    res->kind = CagStrictShell::Kind::POLY;
    res->poly = std::move(world_sh);
    res->poly_face_entities.assign(static_cast<size_t>(res->poly.hdr.n_faces), 0u);
    res->color_rgba = col_u32;
    if (status_out) *status_out = fmt_verified("VKPOLY REVOLVE", total_x64_calls() - x0);
    return res;
}

std::shared_ptr<CagStrictShell> CagStrictHelix(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef, double dists, double distf,
    Group *g, Sketch *sketch, std::string *status_out) {
    double da = std::fabs(anglef - angles);
    double dd = std::fabs(distf - dists);
    if (dd < 1e-9 && da >= 1e-9) {
        return CagStrictLatheRevolve(sblss, pt, axis, angles, anglef, g, sketch, status_out);
    }
    if (da < 1e-9 && dd >= 1e-9) {
        Vector ax = axis.WithMagnitude(1.0);
        return CagStrictExtrude(sblss, ax.ScaledBy(dists), ax.ScaledBy(distf), g, sketch, status_out);
    }
    if (status_out) *status_out = "FAIL_CLOSED (TRANSCENDENTAL_HELIX)";
    return nullptr;
}

std::shared_ptr<CagStrictShell> CagStrictStepRepeat(
    const CagStrictShell &src, Group *g, Sketch *sketch, std::string *status_out) {
    const uint64_t x0 = total_x64_calls();
    if (!src.initialized() || !g || !sketch) {
        if (status_out) *status_out = fmt_fail_closed("STEP_REPEAT_INVALID_INPUT");
        return nullptr;
    }
    int n_tot = static_cast<int>(g->valA);
    int a0 = 0;
    if (g->subtype == Group::Subtype::ONE_SIDED && g->skipFirst) { a0++; n_tot++; }
    int n_copies = n_tot - a0;
    if (n_copies <= 0 || n_copies > 256) {
        if (status_out) *status_out = fmt_fail_closed("STEP_REPEAT_BAD_COUNT");
        return nullptr;
    }

    std::string err;
    if (g->type == Group::Type::TRANSLATE) {
        Vec3d tr = to_v3(sketch->VectorFrom(g->h.param(0), g->h.param(1), g->h.param(2)));
        int ap0 = a0 * 2 - (g->subtype == Group::Subtype::ONE_SIDED ? 0 : (n_tot - 1));
        Vec3d step_v = tr * 2.0;
        Vec3d base_v = tr * static_cast<double>(ap0);

        if (src.kind == CagStrictShell::Kind::POLY) {
            StrictPolyShell start_sh = src.poly;
            int64_t sd = start_sh.hdr.scale_den;
            if (base_v.norm() > 1e-9) {
                int64_t bx = 0, by = 0, bz = 0;
                if (!checked_round_i64(base_v.x, sd, BREP_XFORM_COORD_BOUND, bx, err)
                    || !checked_round_i64(base_v.y, sd, BREP_XFORM_COORD_BOUND, by, err)
                    || !checked_round_i64(base_v.z, sd, BREP_XFORM_COORD_BOUND, bz, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                BrepXformMat3 t0{{1,0,0, 0,1,0, 0,0,1}, 1, bx, by, bz, 1, 0, 0};
                StrictPolyShell shifted;
                if (!apply_xform_mat(start_sh, t0, shifted, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                start_sh = std::move(shifted);
            }
            int64_t dx = 0, dy = 0, dz = 0;
            if (!checked_round_i64(step_v.x, start_sh.hdr.scale_den, BREP_XFORM_COORD_BOUND, dx, err)
                || !checked_round_i64(step_v.y, start_sh.hdr.scale_den, BREP_XFORM_COORD_BOUND, dy, err)
                || !checked_round_i64(step_v.z, start_sh.hdr.scale_den, BREP_XFORM_COORD_BOUND, dz, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            auto res = std::make_shared<CagStrictShell>();
            res->kind = CagStrictShell::Kind::POLY;
            res->color_rgba = src.color_rgba;
            if (!produce_linear_array(start_sh, dx, dy, dz, static_cast<uint64_t>(n_copies), res->poly, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            res->poly_face_entities.assign(static_cast<size_t>(res->poly.hdr.n_faces), 0u);
            if (status_out) *status_out = fmt_verified("VKXFORM LINEAR ARRAY", total_x64_calls() - x0);
            return res;
        }
        if (src.kind == CagStrictShell::Kind::ANALYTIC) {
            double idR[3][3] = {{1,0,0}, {0,1,0}, {0,0,1}};
            auto res = std::make_shared<CagStrictShell>();
            res->kind = CagStrictShell::Kind::ANALYTIC;
            res->color_rgba = src.color_rgba;
            for (int c = 0; c < n_copies; c++) {
                StrictAnalyticSolid copy_an;
                if (!transform_analytic_solid(src.analytic, idR, base_v + step_v * static_cast<double>(c),
                                              copy_an, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                if (c == 0) res->analytic = std::move(copy_an);
                else {
                    StrictAnalyticSolid merged;
                    if (!merge_analytic_solids(res->analytic, copy_an, false, merged, err)) {
                        if (status_out) *status_out = fmt_fail_closed(err);
                        return nullptr;
                    }
                    res->analytic = std::move(merged);
                }
            }
            if (status_out) *status_out = fmt_verified("VKANALYTIC LINEAR ARRAY", total_x64_calls() - x0);
            return res;
        }
    } else if (g->type == Group::Type::ROTATE) {
        Vec3d ctr = to_v3(sketch->VectorFrom(g->h.param(0), g->h.param(1), g->h.param(2)));
        double param_th = sketch->GetParam(g->h.param(3))->val;
        Vec3d ax = to_v3(sketch->VectorFrom(g->h.param(4), g->h.param(5), g->h.param(6))).unit();
        if (ax.norm() < 0.5) {
            if (status_out) *status_out = fmt_fail_closed("DEGENERATE_ROTATE_AXIS");
            return nullptr;
        }
        double step_th = 2.0 * param_th;
        /* Recognize cyclotomic fold 3 <= n <= 32 via VKernelAlg (ZERO std::cos/sin/tan!). */
        double abs_step = std::fabs(step_th);
        uint64_t n_fold = 0ULL;
        int64_t k_mult = 1LL;
        for (uint64_t cand = 3ULL; cand <= BREP_VKALG_MAX_CYC_N && n_fold == 0ULL; cand++) {
            double unit_ang = (2.0 * kPi) / static_cast<double>(cand);
            double ratio = abs_step / unit_ang;
            int64_t kr = static_cast<int64_t>(std::llround(ratio));
            if (kr >= 1 && std::fabs(ratio - static_cast<double>(kr)) < 1e-3) {
                n_fold = cand;
                k_mult = (step_th >= 0.0) ? kr : -kr;
            }
        }
        /* P0-4: Support BOTH even ap (ONE_SIDED / odd TWO_SIDED) AND odd ap (even TWO_SIDED,
         * e.g. valA=4 step=90 deg -> ap in {-3,-1,+1,+3} -> -135,-45,+45,+135 deg) purely via
         * verified VKernelAlg cyclotomic (cos, sin) + algebraic half-angle (ZERO std::cos/sin/tan!). */
        double c_step = 1.0, s_step = 0.0;
        if (n_fold >= 3ULL) {
            CyclotomicTrig ct{};
            if (!compute_cyclotomic_trig(n_fold, ct, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            double c1 = ct.cos_val, s1 = (k_mult >= 0) ? ct.sin_val : -ct.sin_val;
            int64_t km = std::llabs(k_mult);
            for (int64_t m = 0; m < km; m++) {
                double nc = c_step * c1 - s_step * s1;
                double ns = s_step * c1 + c_step * s1;
                double rn = std::hypot(nc, ns);
                c_step = nc / rn; s_step = ns / rn;
            }
        } else if (std::fabs(abs_step - kPi) < 1e-3) {
            c_step = -1.0; s_step = 0.0;
        } else {
            if (status_out) *status_out = fmt_fail_closed("ROTATE_NON_CYCLOTOMIC_ANGLE");
            return nullptr;
        }
        /* Exact half-step (cos(param_th), sin(param_th)) for odd ap (ZERO std::cos/sin/tan!). */
        double c_half = 1.0, s_half = 0.0;
        bool need_half = (g->subtype != Group::Subtype::ONE_SIDED) && ((n_tot & 1) == 0);
        if (need_half) {
            /* Prefer exact cyclotomic 2*n_fold when within [3, 32], else algebraic half-angle from (c_step, s_step). */
            uint64_t m_fold = 0ULL;
            int64_t km_half = 1LL;
            double abs_param = std::fabs(param_th);
            for (uint64_t cand = 3ULL; cand <= BREP_VKALG_MAX_CYC_N && m_fold == 0ULL; cand++) {
                double unit_ang = (2.0 * kPi) / static_cast<double>(cand);
                double ratio = abs_param / unit_ang;
                int64_t kr = static_cast<int64_t>(std::llround(ratio));
                if (kr >= 1 && std::fabs(ratio - static_cast<double>(kr)) < 1e-3) {
                    m_fold = cand;
                    km_half = (param_th >= 0.0) ? kr : -kr;
                }
            }
            if (m_fold >= 3ULL) {
                CyclotomicTrig cth{};
                if (!compute_cyclotomic_trig(m_fold, cth, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                double c1 = cth.cos_val, s1 = (km_half >= 0) ? cth.sin_val : -cth.sin_val;
                int64_t km = std::llabs(km_half);
                for (int64_t m = 0; m < km; m++) {
                    double nc = c_half * c1 - s_half * s1;
                    double ns = s_half * c1 + c_half * s1;
                    double rn = std::hypot(nc, ns);
                    c_half = nc / rn; s_half = ns / rn;
                }
            } else {
                /* P1-A: Exact algebraic half-angle from verified (c_step, s_step) for ANY param_th
                 * (pure arithmetic modulo 2*pi into (-pi, pi], ZERO std::cos/sin/tan!). */
                double p_red = std::fmod(param_th, 2.0 * kPi);
                if (p_red > kPi)   p_red -= 2.0 * kPi;
                if (p_red <= -kPi) p_red += 2.0 * kPi;
                c_half = std::sqrt(std::max(0.0, 0.5 * (1.0 + c_step)));
                s_half = std::sqrt(std::max(0.0, 0.5 * (1.0 - c_step)));
                if (std::fabs(p_red) > 0.5 * kPi) c_half = -c_half;
                if (p_red < 0.0)                  s_half = -s_half;
            }
        }
        auto eval_ap_cs = [&](int ap, double &ck, double &sk) {
            ck = 1.0; sk = 0.0;
            if ((ap & 1) == 0) {
                int steps = ap / 2;
                int abs_s = std::abs(steps);
                double cs_u = c_step, ss_u = (steps >= 0) ? s_step : -s_step;
                for (int m = 0; m < abs_s; m++) {
                    double nc = ck * cs_u - sk * ss_u;
                    double ns = sk * cs_u + ck * ss_u;
                    double rn = std::hypot(nc, ns);
                    ck = nc / rn; sk = ns / rn;
                }
            } else {
                int abs_a = std::abs(ap);
                double cs_u = c_half, ss_u = (ap >= 0) ? s_half : -s_half;
                for (int m = 0; m < abs_a; m++) {
                    double nc = ck * cs_u - sk * ss_u;
                    double ns = sk * cs_u + ck * ss_u;
                    double rn = std::hypot(nc, ns);
                    ck = nc / rn; sk = ns / rn;
                }
            }
        };

        if (src.kind == CagStrictShell::Kind::POLY) {
            int64_t sd = compute_w1_scale_den(src.poly);
            if (!sd) { if (status_out) *status_out = fmt_fail_closed("POLAR_GRID_OVERFLOW"); return nullptr; }
            double ax_a[3] = {ax.x, ax.y, ax.z}, ct_a[3] = {ctr.x, ctr.y, ctr.z};
            std::vector<BrepXformMat3> mats;
            mats.reserve(static_cast<size_t>(n_copies));
            for (int a = a0; a < n_tot; a++) {
                int ap = a * 2 - (g->subtype == Group::Subtype::ONE_SIDED ? 0 : (n_tot - 1));
                double ck = 1.0, sk = 0.0;
                eval_ap_cs(ap, ck, sk);
                BrepXformMat3 mat{};
                if (!build_rot_mat_from_cs_axis(ax_a, ct_a, ck, sk, sd, mat, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                mats.push_back(mat);
            }
            auto res = std::make_shared<CagStrictShell>();
            res->kind = CagStrictShell::Kind::POLY;
            res->color_rgba = src.color_rgba;
            if (!produce_polar_array(src.poly, mats, res->poly, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            res->poly_face_entities.assign(static_cast<size_t>(res->poly.hdr.n_faces), 0u);
            if (status_out) *status_out = fmt_verified("VKALG CYCLOTOMIC POLAR ARRAY", total_x64_calls() - x0);
            return res;
        }
        if (src.kind == CagStrictShell::Kind::ANALYTIC) {
            auto res = std::make_shared<CagStrictShell>();
            res->kind = CagStrictShell::Kind::ANALYTIC;
            res->color_rgba = src.color_rgba;
            for (int idx = 0; idx < n_copies; idx++) {
                int a = a0 + idx;
                int ap = a * 2 - (g->subtype == Group::Subtype::ONE_SIDED ? 0 : (n_tot - 1));
                double ck = 1.0, sk = 0.0;
                eval_ap_cs(ap, ck, sk);
                /* Rodrigues rotation matrix purely from verified algebraic (ck, sk) — ZERO std::cos/sin! */
                double omc = 1.0 - ck;
                double R[3][3] = {
                    {ck + ax.x*ax.x*omc,        ax.x*ax.y*omc - ax.z*sk, ax.x*ax.z*omc + ax.y*sk},
                    {ax.y*ax.x*omc + ax.z*sk,   ck + ax.y*ax.y*omc,      ax.y*ax.z*omc - ax.x*sk},
                    {ax.z*ax.x*omc - ax.y*sk,   ax.z*ax.y*omc + ax.x*sk, ck + ax.z*ax.z*omc}
                };
                Vec3d rctr{R[0][0]*ctr.x + R[0][1]*ctr.y + R[0][2]*ctr.z,
                           R[1][0]*ctr.x + R[1][1]*ctr.y + R[1][2]*ctr.z,
                           R[2][0]*ctr.x + R[2][1]*ctr.y + R[2][2]*ctr.z};
                StrictAnalyticSolid copy_an;
                if (!transform_analytic_solid(src.analytic, R, ctr - rctr, copy_an, err)) {
                    if (status_out) *status_out = fmt_fail_closed(err);
                    return nullptr;
                }
                if (idx == 0) res->analytic = std::move(copy_an);
                else {
                    StrictAnalyticSolid merged;
                    if (!merge_analytic_solids(res->analytic, copy_an, false, merged, err)) {
                        if (status_out) *status_out = fmt_fail_closed(err);
                        return nullptr;
                    }
                    res->analytic = std::move(merged);
                }
            }
            if (status_out) *status_out = fmt_verified("VKALG CYCLOTOMIC ANALYTIC ARRAY", total_x64_calls() - x0);
            return res;
        }
    }
    if (status_out) *status_out = fmt_fail_closed("STEP_REPEAT_UNSUPPORTED");
    return nullptr;
}

std::shared_ptr<CagStrictShell> CagStrictBoolean(
    const CagStrictShell &a, const CagStrictShell &b,
    Group::CombineAs how, std::string *status_out) {
    const uint64_t x0 = total_x64_calls();
    if (!a.initialized() || !b.initialized()) {
        if (status_out) *status_out = fmt_fail_closed("BOOLEAN_INVALID_OPERAND");
        return nullptr;
    }
    std::string err;

    /* 1. POLY op POLY via verified VKernelPoly + Bsp3D + PolyBoolTotal! */
    if (a.kind == CagStrictShell::Kind::POLY && b.kind == CagStrictShell::Kind::POLY) {
        auto res = std::make_shared<CagStrictShell>();
        res->kind = CagStrictShell::Kind::POLY;
        res->color_rgba = a.color_rgba;
        if (how == Group::CombineAs::ASSEMBLE) {
            if (!merge_disjoint_shells(a.poly, b.poly, res->poly, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            res->poly_face_entities = a.poly_face_entities;
            res->poly_face_entities.insert(res->poly_face_entities.end(),
                                           b.poly_face_entities.begin(), b.poly_face_entities.end());
            if (status_out) *status_out = fmt_verified("VKPOLY ASSEMBLE", total_x64_calls() - x0);
            return res;
        }
        uint64_t op = (how == Group::CombineAs::DIFFERENCE)   ? BREP_BSP3D_OP_DIFF
                    : (how == Group::CombineAs::INTERSECTION) ? BREP_BSP3D_OP_INTER
                                                              : BREP_BSP3D_OP_UNION;
        if (!poly_boolean_op(a.poly, b.poly, op, res->poly, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
        /* P2-3: Oriented plane matching (respects face normal sign & signed offset so
         * opposite parallel faces like z=+10 vs z=-10 never cross-match!). */
        res->poly_face_entities.assign(static_cast<size_t>(res->poly.hdr.n_faces), 0u);
        auto match_ent = [](const StrictPolyShell &src, const std::vector<uint32_t> &fents,
                            const VkPolySurf &osf, int64_t osd, bool flip_src) -> uint32_t {
            if (fents.size() != static_cast<size_t>(src.hdr.n_faces)) return 0u;
            double osgn = (osf.orient < 0LL) ? -1.0 : 1.0;
            Vec3d on{static_cast<double>(osf.p0)*osgn, static_cast<double>(osf.p1)*osgn, static_cast<double>(osf.p2)*osgn};
            double ol = on.norm();
            if (ol < 1e-12) return 0u;
            double od = (static_cast<double>(osf.p3) * osgn) / (ol * static_cast<double>(osd));
            on = on * (1.0 / ol);
            for (size_t i = 0; i < fents.size(); i++) {
                if (fents[i] == 0u) continue;
                const VkPolySurf &sf = src.surfs[static_cast<size_t>(src.faces[i].surf_id)];
                double ssgn = ((sf.orient < 0LL) ? -1.0 : 1.0) * (flip_src ? -1.0 : 1.0);
                Vec3d sn{static_cast<double>(sf.p0)*ssgn, static_cast<double>(sf.p1)*ssgn, static_cast<double>(sf.p2)*ssgn};
                double sl = sn.norm();
                if (sl < 1e-12) continue;
                double sd_v = (static_cast<double>(sf.p3) * ssgn) / (sl * static_cast<double>(src.hdr.scale_den));
                sn = sn * (1.0 / sl);
                if (on.dot(sn) > 1.0 - 1e-5 && std::fabs(od - sd_v) < 1e-3) {
                    return fents[i];
                }
            }
            return 0u;
        };
        for (uint64_t f = 0; f < res->poly.hdr.n_faces; f++) {
            const VkPolySurf &sf = res->poly.surfs[static_cast<size_t>(res->poly.faces[static_cast<size_t>(f)].surf_id)];
            uint32_t eid = match_ent(a.poly, a.poly_face_entities, sf, res->poly.hdr.scale_den, /*flip_src=*/false);
            if (!eid) eid = match_ent(b.poly, b.poly_face_entities, sf, res->poly.hdr.scale_den,
                                      /*flip_src=*/(how == Group::CombineAs::DIFFERENCE));
            res->poly_face_entities[static_cast<size_t>(f)] = eid;
        }
        if (status_out) *status_out = fmt_verified("VKPOLY CERT OK", total_x64_calls() - x0);
        return res;
    }

    /* 2. Analytic / Mixed Poly-Analytic Booleans! */
    /* 2a. Special fast exact path: ANALYTIC plate UNION flush POLY boss (e.g., flange_bracket step 3)! */
    if (how == Group::CombineAs::UNION && a.kind == CagStrictShell::Kind::ANALYTIC
        && b.kind == CagStrictShell::Kind::POLY) {
        auto res = std::make_shared<CagStrictShell>();
        res->kind = CagStrictShell::Kind::ANALYTIC;
        res->color_rgba = a.color_rgba;
        if (try_analytic_extrude_poly_boss(a.analytic, b.poly, b.poly_face_entities, b.color_rgba,
                                           res->analytic, err)) {
            if (status_out) *status_out = fmt_verified("VKANALYTIC BOSS UNION", total_x64_calls() - x0);
            return res;
        }
    }

    /* Promote any POLY operand to StrictAnalyticSolid for unified curved analytic dispatch. */
    StrictAnalyticSolid aa, bb;
    const StrictAnalyticSolid *pa = nullptr, *pb = nullptr;
    if (a.kind == CagStrictShell::Kind::ANALYTIC) { pa = &a.analytic; }
    else if (a.kind == CagStrictShell::Kind::POLY) {
        if (!poly_shell_to_analytic_solid(a.poly, a.color_rgba, aa, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
        pa = &aa;
    } else {
        if (status_out) *status_out = fmt_fail_closed("BOOLEAN_FILLET_UNSUPPORTED");
        return nullptr;
    }
    if (b.kind == CagStrictShell::Kind::ANALYTIC) { pb = &b.analytic; }
    else if (b.kind == CagStrictShell::Kind::POLY) {
        if (!poly_shell_to_analytic_solid(b.poly, b.color_rgba, bb, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
        pb = &bb;
    } else {
        if (status_out) *status_out = fmt_fail_closed("BOOLEAN_FILLET_UNSUPPORTED");
        return nullptr;
    }

    auto res = std::make_shared<CagStrictShell>();
    res->kind = CagStrictShell::Kind::ANALYTIC;
    res->color_rgba = a.color_rgba;

    if (how == Group::CombineAs::ASSEMBLE) {
        if (!merge_analytic_solids(*pa, *pb, /*as_void=*/false, res->analytic, err)) {
            if (status_out) *status_out = fmt_fail_closed(err);
            return nullptr;
        }
        if (status_out) *status_out = fmt_verified("VKANALYTIC ASSEMBLE", total_x64_calls() - x0);
        return res;
    }
    if (bbox_disjoint(pa->meta.bmin, pa->meta.bmax, pb->meta.bmin, pb->meta.bmax)) {
        if (how == Group::CombineAs::UNION) {
            if (!merge_analytic_solids(*pa, *pb, /*as_void=*/false, res->analytic, err)) {
                if (status_out) *status_out = fmt_fail_closed(err);
                return nullptr;
            }
            if (status_out) *status_out = fmt_verified("VKANALYTIC DISJOINT UNION", total_x64_calls() - x0);
            return res;
        }
        if (how == Group::CombineAs::DIFFERENCE) {
            res->analytic = *pa;
            if (status_out) *status_out = fmt_verified("VKANALYTIC DISJOINT DIFF", total_x64_calls() - x0);
            return res;
        }
        if (status_out) *status_out = fmt_fail_closed("EMPTY_INTERSECTION");
        return nullptr;
    }

    uint64_t bsp_op = (how == Group::CombineAs::DIFFERENCE)   ? BREP_BSP3D_OP_DIFF
                    : (how == Group::CombineAs::INTERSECTION) ? BREP_BSP3D_OP_INTER
                                                              : BREP_BSP3D_OP_UNION;
    /* 2b. Extrude/Box +/- Interior Axial Cylinder (through-hole, blind pocket, flush boss)! */
    if (try_analytic_extrude_cyl_boolean(*pa, *pb, bsp_op, res->analytic, err)) {
        if (status_out) *status_out = fmt_verified("VKANALYTIC CERT OK", total_x64_calls() - x0);
        return res;
    }
    /* 2c. Coaxial Cylinder DIFFERENCE Cylinder (hollow tube)! */
    if (how == Group::CombineAs::DIFFERENCE
        && pa->meta.kind == AnalyticPrimKind::CYLINDER
        && pb->meta.kind == AnalyticPrimKind::CYLINDER) {
        Vec3d na = pa->meta.w_ax.unit(), nb = pb->meta.w_ax.unit();
        if (std::fabs(std::fabs(na.dot(nb)) - 1.0) < 1e-5) {
            Vec3d d = pb->meta.orig - pa->meta.orig;
            double off_rad = (d - na * d.dot(na)).norm();
            double bz0 = d.dot(na), bz1 = (pb->meta.orig + nb * (pb->meta.z1 - pb->meta.z0) - pa->meta.orig).dot(na);
            if (bz1 < bz0) std::swap(bz0, bz1);
            if (off_rad < 1e-4 && pb->meta.r1 < pa->meta.r1 - 1e-4
                && bz0 <= pa->meta.z0 + 1e-4 && bz1 >= pa->meta.z1 - 1e-4) {
                if (build_analytic_hollow_cylinder(pa->meta.orig, na, pa->meta.r1, pb->meta.r1,
                                                   pa->meta.z1 - pa->meta.z0, a.color_rgba,
                                                   res->analytic, err)) {
                    if (status_out) *status_out = fmt_verified("VKANALYTIC TUBE DIFF", total_x64_calls() - x0);
                    return res;
                }
            }
        }
    }
    /* 2d. Certified geometric nested DIFFERENCE -> BREP_WITH_VOIDS hollow cavity (AIC 514 WR5, P0-2)! */
    if (how == Group::CombineAs::DIFFERENCE
        && analytic_strictly_contains(*pa, *pb)) {
        if (merge_analytic_solids(*pa, *pb, /*as_void=*/true, res->analytic, err)) {
            if (status_out) *status_out = fmt_verified("VKANALYTIC VOID CAVITY", total_x64_calls() - x0);
            return res;
        }
    }

    if (status_out) *status_out = fmt_fail_closed("CURVED_BOOL_UNSUPPORTED");
    return nullptr;
}

bool CagStrictExportToSMesh(const CagStrictShell &sh, SMesh *sm, std::string *err_out) {
    if (!sm || !sh.initialized()) {
        if (err_out) *err_out = "invalid shell or SMesh";
        return false;
    }
    std::string err;
    if (sh.kind == CagStrictShell::Kind::POLY) {
        static constexpr int kU[6] = {0, 1, 2, 0, 1, 2};
        static constexpr int kV[6] = {1, 0, 0, 2, 2, 1};
        RgbaColor col = RgbaColor::FromPackedInt(sh.color_rgba);
        for (uint64_t f = 0; f < sh.poly.hdr.n_faces; f++) {
            const VkPolyFace &fc = sh.poly.faces[static_cast<size_t>(f)];
            const VkPolySurf &sf = sh.poly.surfs[static_cast<size_t>(fc.surf_id)];
            int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2;
            if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
            Vec3d fn = Vec3d{static_cast<double>(pa), static_cast<double>(pb), static_cast<double>(pc)}.unit();
            uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
            std::vector<uint64_t> vids;
            std::vector<VkPolyLoop2> lps2;
            for (uint64_t lk = 0; lk < fc.n_loops; lk++) {
                const VkPolyLoop &lp = sh.poly.loops[static_cast<size_t>(fc.first_loop + lk)];
                lps2.push_back({vids.size(), lp.n_hes});
                for (uint64_t hk = 0, cur = lp.first_he; hk < lp.n_hes;
                     hk++, cur = sh.poly.hes[static_cast<size_t>(cur)].next) {
                    vids.push_back(sh.poly.hes[static_cast<size_t>(cur)].v0);
                }
            }
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            std::vector<std::pair<double, double>> uv(vids.size());
            for (size_t i = 0; i < vids.size(); i++) {
                double c[3];
                vert_to_double(sh.poly, vids[i], c[0], c[1], c[2]);
                double uu = c[kU[proj]], vv = c[kV[proj]];
                uv[i] = {uu, vv};
                umin = std::min(umin, uu); umax = std::max(umax, uu);
                vmin = std::min(vmin, vv); vmax = std::max(vmax, vv);
            }
            double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9});
            double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
            std::vector<VkPolyPt2> pts2(vids.size());
            for (size_t i = 0; i < vids.size(); i++) {
                pts2[i] = {static_cast<int64_t>(std::llround((uv[i].first - uc) * sc)),
                           static_cast<int64_t>(std::llround((uv[i].second - vc) * sc))};
            }
            std::vector<VkPolyTri2> tris;
            int64_t a2 = 0;
            if (!earclip_face_2d(pts2, lps2, tris, a2)) {
                if (err_out) *err_out = "verified earclip_face_2d failed during POLY SMesh export";
                return false;
            }
            uint32_t f_ent = (f < sh.poly_face_entities.size())
                ? sh.poly_face_entities[static_cast<size_t>(f)]
                : static_cast<uint32_t>(fc.topo_tag);
            for (const auto &t : tris) {
                double x0, y0, z0, x1, y1, z1, x2, y2, z2;
                vert_to_double(sh.poly, vids[static_cast<size_t>(t.i0)], x0, y0, z0);
                vert_to_double(sh.poly, vids[static_cast<size_t>(t.i1)], x1, y1, z1);
                vert_to_double(sh.poly, vids[static_cast<size_t>(t.i2)], x2, y2, z2);
                Vec3d p0{x0, y0, z0}, p1{x1, y1, z1}, p2{x2, y2, z2};
                if (((p1 - p0).cross(p2 - p0)).dot(fn) < 0.0) std::swap(p1, p2);
                STriangle tr = {};
                tr.meta.face = f_ent;
                tr.meta.color = col;
                tr.a = from_v3(p0); tr.b = from_v3(p1); tr.c = from_v3(p2);
                tr.an = tr.bn = tr.cn = from_v3(fn);
                sm->AddTriangle(&tr);
            }
        }
        return true;
    }

    if (sh.kind == CagStrictShell::Kind::ANALYTIC) {
        std::vector<StrictTri3> tris;
        if (!tessellate_analytic_solid(sh.analytic, 24, tris, err)) {
            if (err_out) *err_out = err;
            return false;
        }
        for (const auto &t : tris) {
            STriangle tr = {};
            tr.meta.face = t.face_entity;
            tr.meta.color = RgbaColor::FromPackedInt(t.color_rgba);
            tr.a = from_v3(t.a); tr.b = from_v3(t.b); tr.c = from_v3(t.c);
            tr.an = from_v3(t.na); tr.bn = from_v3(t.nb); tr.cn = from_v3(t.nc);
            sm->AddTriangle(&tr);
        }
        return true;
    }

    if (sh.kind == CagStrictShell::Kind::FILLET) {
        const double inv = 1.0 / static_cast<double>(sh.fillet.scale_den);
        RgbaColor col = RgbaColor::FromPackedInt(sh.color_rgba);
        for (uint64_t fi = 0; fi < sh.fillet.cnt.n_faces; fi++) {
            const BrepVkFilletFace &f = sh.fillet.faces[static_cast<size_t>(fi)];
            std::vector<Vec3d> pts;
            uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes; k++, cur = sh.fillet.hes[static_cast<size_t>(cur)].next) {
                const BrepVkFilletVert &v = sh.fillet.verts[static_cast<size_t>(sh.fillet.hes[static_cast<size_t>(cur)].v0)];
                pts.push_back({static_cast<double>(v.x)*inv, static_cast<double>(v.y)*inv, static_cast<double>(v.z)*inv});
            }
            for (size_t k = 1; k + 1 < pts.size(); k++) {
                STriangle tr = {};
                tr.meta.color = col;
                tr.a = from_v3(pts[0]); tr.b = from_v3(pts[k]); tr.c = from_v3(pts[k + 1]);
                Vector tn = tr.Normal();
                tr.an = tr.bn = tr.cn = tn;
                sm->AddTriangle(&tr);
            }
        }
        return true;
    }
    return false;
}

bool CagStrictExportToStep(const CagStrictShell &sh, const char *path,
                           bool ap242, std::string *err_out) {
    if (!sh.initialized() || !path || path[0] == '\0') {
        if (err_out) *err_out = "invalid shell or STEP output path";
        return false;
    }
    std::string err;
    bool ok = false;
    if (sh.kind == CagStrictShell::Kind::POLY) {
        uint64_t flags = ap242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214;
        ok = export_poly_step_file(sh.poly, std::filesystem::path(path), flags, err);
    } else if (sh.kind == CagStrictShell::Kind::ANALYTIC) {
        uint64_t flags = (ap242 ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214)
                       | BREP_STEPV3_FLAG_SCALE6;
        ok = export_analytic_step_v3_file(sh.analytic, std::filesystem::path(path), flags, err);
    } else if (sh.kind == CagStrictShell::Kind::FILLET) {
        uint64_t flags = ap242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214;
        ok = export_fillet_step_file(sh.fillet, std::filesystem::path(path), flags, err);
    }
    if (!ok && err_out) *err_out = err;
    return ok;
}

bool CagStrictExportHlrSvg(const CagStrictShell &sh, Vector cam_u, Vector cam_v, Vector cam_d,
                           const char *svg_path, bool include_hidden, std::string *err_out) {
    if (!sh.initialized() || sh.kind != CagStrictShell::Kind::POLY || !svg_path) {
        if (err_out) *err_out = "HLR SVG requires a verified polyhedral shell";
        return false;
    }
    /* P1-4: Center HLR origin on shell bbox centroid so far-offset solids project with full precision. */
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    for (uint64_t i = 0; i < sh.poly.hdr.n_verts; i++) {
        double vx, vy, vz;
        vert_to_double(sh.poly, i, vx, vy, vz);
        bmin[0] = std::min(bmin[0], vx); bmax[0] = std::max(bmax[0], vx);
        bmin[1] = std::min(bmin[1], vy); bmax[1] = std::max(bmax[1], vy);
        bmin[2] = std::min(bmin[2], vz); bmax[2] = std::max(bmax[2], vz);
    }
    double origin[3] = {0.5 * (bmin[0] + bmax[0]),
                        0.5 * (bmin[1] + bmax[1]),
                        0.5 * (bmin[2] + bmax[2])};
    double u[3] = {cam_u.x, cam_u.y, cam_u.z};
    double v[3] = {cam_v.x, cam_v.y, cam_v.z};
    double d[3] = {cam_d.x, cam_d.y, cam_d.z};
    HlrResult hres;
    std::string err;
    if (!run_hlr_poly_shell(sh.poly, origin, u, v, d, true, include_hidden, hres, err)
        || !export_hlr_svg(hres, std::filesystem::path(svg_path), err)) {
        if (err_out) *err_out = err;
        return false;
    }
    return true;
}

std::shared_ptr<CagStrictShell> CagStrictMakeFilletedBox(
    double x0, double y0, double z0, double x1, double y1, double z1,
    double radius, uint64_t mode, RgbaColor color, std::string *status_out) {
    const uint64_t x0_c = total_x64_calls();
    std::string err;
    std::vector<double> vals = {x0, y0, z0, x1, y1, z1, radius};
    int64_t sd = choose_scale_den(vals, err);
    if (!sd) { if (status_out) *status_out = fmt_fail_closed(err); return nullptr; }
    int64_t wmin[3], wmax[3], rg = 0;
    if (!checked_round_i64(std::min(x0, x1), sd, BREP_VKFILLET_COORD_BOUND_I, wmin[0], err)
        || !checked_round_i64(std::min(y0, y1), sd, BREP_VKFILLET_COORD_BOUND_I, wmin[1], err)
        || !checked_round_i64(std::min(z0, z1), sd, BREP_VKFILLET_COORD_BOUND_I, wmin[2], err)
        || !checked_round_i64(std::max(x0, x1), sd, BREP_VKFILLET_COORD_BOUND_I, wmax[0], err)
        || !checked_round_i64(std::max(y0, y1), sd, BREP_VKFILLET_COORD_BOUND_I, wmax[1], err)
        || !checked_round_i64(std::max(z0, z1), sd, BREP_VKFILLET_COORD_BOUND_I, wmax[2], err)
        || !checked_round_i64(radius, sd, BREP_VKFILLET_COORD_BOUND_I, rg, err)) {
        if (status_out) *status_out = fmt_fail_closed(err);
        return nullptr;
    }
    auto res = std::make_shared<CagStrictShell>();
    res->kind = CagStrictShell::Kind::FILLET;
    res->color_rgba = color.ToPackedInt();
    if (!produce_filleted_box(wmin, wmax, rg, mode, sd, res->fillet, err)) {
        if (status_out) *status_out = fmt_fail_closed(err);
        return nullptr;
    }
    if (status_out) *status_out = fmt_verified("VKFILLET CERT OK", total_x64_calls() - x0_c);
    return res;
}

void CagStrictRemapFaces(CagStrictShell &sh, Group *g, int remap) {
    if (!g) return;
    if (sh.kind == CagStrictShell::Kind::POLY) {
        for (uint32_t &eid : sh.poly_face_entities) {
            if (eid != 0u) eid = g->Remap({eid}, remap).v;
        }
    } else if (sh.kind == CagStrictShell::Kind::ANALYTIC) {
        for (auto &fm : sh.analytic.face_meta) {
            if (fm.entity_id != 0u) fm.entity_id = g->Remap({fm.entity_id}, remap).v;
        }
    }
}

} // namespace SolveSpace
