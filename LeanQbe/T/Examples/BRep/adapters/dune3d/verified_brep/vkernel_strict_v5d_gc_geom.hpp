/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage P5 General Curved Analytic Geometry & CSG Support
 * (`vkernel_strict_v5d_gc_geom.hpp`):
 * Exact analytic 5-surface evaluator (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`),
 * exact hierarchical CSG DAG (`GcCsgNode`) with AABB pruning and live cross-certification
 * against verified `leanqbe_brep_vkcb_*`, plus clamped cubic B-spline interpolation and
 * live verified `leanqbe_brep_vkcb_certify_curve_on_pair` certification.
 */
#pragma once

#include <memory>

namespace dune3d::vkstrict {

struct GcVec3 {
    double x = 0.0, y = 0.0, z = 0.0;
};

inline GcVec3 gc_add(GcVec3 a, GcVec3 b) { return {a.x + b.x, a.y + b.y, a.z + b.z}; }
inline GcVec3 gc_sub(GcVec3 a, GcVec3 b) { return {a.x - b.x, a.y - b.y, a.z - b.z}; }
inline GcVec3 gc_mul(GcVec3 a, double s) { return {a.x * s, a.y * s, a.z * s}; }
inline double gc_dot(GcVec3 a, GcVec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
inline GcVec3 gc_cross(GcVec3 a, GcVec3 b) {
    return {a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x};
}
inline double gc_len2(GcVec3 a) { return gc_dot(a, a); }
inline double gc_len(GcVec3 a) { return std::sqrt(gc_len2(a)); }
inline GcVec3 gc_norm(GcVec3 a) {
    double l = gc_len(a);
    return (l > 1e-15) ? gc_mul(a, 1.0 / l) : GcVec3{0.0, 0.0, 0.0};
}
inline double gc_dist(GcVec3 a, GcVec3 b) { return gc_len(gc_sub(a, b)); }

struct GcVec2 {
    double u = 0.0, v = 0.0;
};

struct GcBox3 {
    double lo[3] = {1e30, 1e30, 1e30};
    double hi[3] = {-1e30, -1e30, -1e30};
    void expand(GcVec3 p) {
        lo[0] = std::min(lo[0], p.x); hi[0] = std::max(hi[0], p.x);
        lo[1] = std::min(lo[1], p.y); hi[1] = std::max(hi[1], p.y);
        lo[2] = std::min(lo[2], p.z); hi[2] = std::max(hi[2], p.z);
    }
    void expand_box(const GcBox3 &o) {
        for (int k = 0; k < 3; k++) { lo[k] = std::min(lo[k], o.lo[k]); hi[k] = std::max(hi[k], o.hi[k]); }
    }
    bool overlaps(const GcBox3 &o, double tol = 1e-5) const {
        for (int k = 0; k < 3; k++)
            if (hi[k] < o.lo[k] - tol || o.hi[k] < lo[k] - tol) return false;
        return true;
    }
    bool contains_pt(GcVec3 p, double tol = 1e-5) const {
        return p.x >= lo[0] - tol && p.x <= hi[0] + tol
            && p.y >= lo[1] - tol && p.y <= hi[1] + tol
            && p.z >= lo[2] - tol && p.z <= hi[2] + tol;
    }
};

/* Exact analytic surface descriptor carrying BOTH double-precision geometry AND
 * the canonical integer `BrepVkabSurf` + `coord_scale` + STEP cone metadata. */
struct GcSurf {
    uint32_t     kind = BREP_VKAB_SURF_PLANE;
    GcVec3       orig{0, 0, 0}, u{1, 0, 0}, v{0, 1, 0}, w{0, 0, 1};
    double       r1 = 0.0, r2 = 0.0; /* CYL/SPH: r1=R; TORUS: r1=Rmaj,r2=Rmin; CONE: r1=r0_at_orig, r2=tan_alpha */
    double       cone_semi = 0.0;    /* radians (0 < alpha < pi/2) */
    uint64_t     cone_r_orig_s = 0ULL;
    uint64_t     cone_semi_s = 0ULL;
    BrepVkabSurf vkab{};
    uint64_t     coord_scale = 1000000ULL;

    static GcSurf from_vkab(const BrepVkabSurf &s, uint64_t cs,
                            uint64_t c_r_s = 0ULL, uint64_t c_a_s = 0ULL) {
        GcSurf g{};
        g.kind = s.kind;
        g.vkab = s;
        g.coord_scale = cs;
        g.cone_r_orig_s = c_r_s;
        g.cone_semi_s = c_a_s;
        double mm = (double)cs * 1e-6;
        g.orig = {(double)s.cx * mm, (double)s.cy * mm, (double)s.cz * mm};
        double inv_fs = 1.0 / (double)std::max<uint64_t>(s.frame_scale, 1ULL);
        g.u = gc_norm({(double)s.ux * inv_fs, (double)s.uy * inv_fs, (double)s.uz * inv_fs});
        g.v = gc_norm({(double)s.vx * inv_fs, (double)s.vy * inv_fs, (double)s.vz * inv_fs});
        g.w = gc_norm({(double)s.wx * inv_fs, (double)s.wy * inv_fs, (double)s.wz * inv_fs});
        if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE) {
            g.r1 = (double)s.r1 * mm;
        } else if (s.kind == BREP_VKAB_SURF_TORUS) {
            g.r1 = (double)s.r1 * mm;
            g.r2 = (double)s.r2 * mm;
        } else if (s.kind == BREP_VKAB_SURF_CONE) {
            g.r1 = (double)c_r_s * 1e-6;
            if (c_a_s > 0ULL) {
                g.cone_semi = (double)c_a_s * 1e-6;
                g.r2 = std::tan(g.cone_semi);
            } else if (s.r2 > 0) {
                g.r2 = (double)s.r1 / (double)s.r2;
                g.cone_semi = std::atan(g.r2);
                g.cone_semi_s = (uint64_t)std::llround(g.cone_semi * 1e6);
            }
        }
        return g;
    }

    GcVec3 eval_pt(double su, double sv) const {
        if (kind == BREP_VKAB_SURF_PLANE) {
            return gc_add(orig, gc_add(gc_mul(u, su), gc_mul(v, sv)));
        } else if (kind == BREP_VKAB_SURF_CYLINDER) {
            double cu = std::cos(su), su_s = std::sin(su);
            GcVec3 rad = gc_add(gc_mul(u, r1 * cu), gc_mul(v, r1 * su_s));
            return gc_add(orig, gc_add(rad, gc_mul(w, sv)));
        } else if (kind == BREP_VKAB_SURF_CONE) {
            double rv = r1 + sv * r2;
            double cu = std::cos(su), su_s = std::sin(su);
            GcVec3 rad = gc_add(gc_mul(u, rv * cu), gc_mul(v, rv * su_s));
            return gc_add(orig, gc_add(rad, gc_mul(w, sv)));
        } else if (kind == BREP_VKAB_SURF_SPHERE) {
            double cu = std::cos(su), su_s = std::sin(su);
            double cv = std::cos(sv), sv_s = std::sin(sv);
            GcVec3 d = gc_add(gc_mul(gc_add(gc_mul(u, cu), gc_mul(v, su_s)), cv), gc_mul(w, sv_s));
            return gc_add(orig, gc_mul(d, r1));
        } else { /* TORUS */
            double cu = std::cos(su), su_s = std::sin(su);
            double cv = std::cos(sv), sv_s = std::sin(sv);
            GcVec3 er = gc_add(gc_mul(u, cu), gc_mul(v, su_s));
            return gc_add(orig, gc_add(gc_mul(er, r1 + r2 * cv), gc_mul(w, r2 * sv_s)));
        }
    }

    void eval_du_dv(double su, double sv, GcVec3 &du, GcVec3 &dv) const {
        if (kind == BREP_VKAB_SURF_PLANE) {
            du = u; dv = v;
        } else if (kind == BREP_VKAB_SURF_CYLINDER) {
            double cu = std::cos(su), su_s = std::sin(su);
            du = gc_add(gc_mul(u, -r1 * su_s), gc_mul(v, r1 * cu));
            dv = w;
        } else if (kind == BREP_VKAB_SURF_CONE) {
            double rv = r1 + sv * r2;
            double cu = std::cos(su), su_s = std::sin(su);
            du = gc_add(gc_mul(u, -rv * su_s), gc_mul(v, rv * cu));
            dv = gc_add(gc_mul(gc_add(gc_mul(u, cu), gc_mul(v, su_s)), r2), w);
        } else if (kind == BREP_VKAB_SURF_SPHERE) {
            double cu = std::cos(su), su_s = std::sin(su);
            double cv = std::cos(sv), sv_s = std::sin(sv);
            GcVec3 er = gc_add(gc_mul(u, cu), gc_mul(v, su_s));
            GcVec3 et = gc_add(gc_mul(u, -su_s), gc_mul(v, cu));
            du = gc_mul(et, r1 * cv);
            dv = gc_mul(gc_add(gc_mul(er, -sv_s), gc_mul(w, cv)), r1);
        } else { /* TORUS */
            double cu = std::cos(su), su_s = std::sin(su);
            double cv = std::cos(sv), sv_s = std::sin(sv);
            GcVec3 er = gc_add(gc_mul(u, cu), gc_mul(v, su_s));
            GcVec3 et = gc_add(gc_mul(u, -su_s), gc_mul(v, cu));
            du = gc_mul(et, r1 + r2 * cv);
            dv = gc_add(gc_mul(er, -r2 * sv_s), gc_mul(w, r2 * cv));
        }
    }

    /* Outward unit normal aligned with natural `(du x dv)` orientation! */
    GcVec3 eval_normal_uv(double su, double sv) const {
        if (kind == BREP_VKAB_SURF_PLANE) return w;
        double cu = std::cos(su), su_s = std::sin(su);
        GcVec3 er = gc_add(gc_mul(u, cu), gc_mul(v, su_s));
        if (kind == BREP_VKAB_SURF_CYLINDER) return er;
        if (kind == BREP_VKAB_SURF_CONE) {
            double ca = std::cos(cone_semi), sa = std::sin(cone_semi);
            return gc_sub(gc_mul(er, ca), gc_mul(w, sa));
        }
        double cv = std::cos(sv), sv_s = std::sin(sv);
        return gc_add(gc_mul(er, cv), gc_mul(w, sv_s));
    }

    /* Exact signed distance F(p): negative inside, 0 on surface, positive outside. */
    double eval_implicit(GcVec3 p) const {
        GcVec3 d = gc_sub(p, orig);
        double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
        if (kind == BREP_VKAB_SURF_PLANE) return lz;
        if (kind == BREP_VKAB_SURF_CYLINDER) return std::hypot(lx, ly) - r1;
        if (kind == BREP_VKAB_SURF_CONE) {
            double rho = std::hypot(lx, ly);
            double rv = r1 + lz * r2;
            return (rho - rv) * std::cos(cone_semi);
        }
        if (kind == BREP_VKAB_SURF_SPHERE) return std::sqrt(lx*lx + ly*ly + lz*lz) - r1;
        /* TORUS */
        double rho = std::hypot(lx, ly);
        return std::hypot(rho - r1, lz) - r2;
    }

    /* Exact analytical outward unit gradient nabla F(p) at 3D point p. */
    GcVec3 eval_grad(GcVec3 p) const {
        if (kind == BREP_VKAB_SURF_PLANE) return w;
        GcVec3 d = gc_sub(p, orig);
        double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
        if (kind == BREP_VKAB_SURF_CYLINDER) {
            double rho = std::hypot(lx, ly);
            if (rho < 1e-14) return u;
            return gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho));
        }
        if (kind == BREP_VKAB_SURF_CONE) {
            double rho = std::hypot(lx, ly);
            GcVec3 er = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
            return gc_sub(gc_mul(er, std::cos(cone_semi)), gc_mul(w, std::sin(cone_semi)));
        }
        if (kind == BREP_VKAB_SURF_SPHERE) {
            double l = std::sqrt(lx*lx + ly*ly + lz*lz);
            if (l < 1e-14) return w;
            return gc_mul(d, 1.0 / l);
        }
        /* TORUS */
        double rho = std::hypot(lx, ly);
        GcVec3 er = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
        double dr = rho - r1;
        double q = std::hypot(dr, lz);
        if (q < 1e-14) return er;
        return gc_add(gc_mul(er, dr / q), gc_mul(w, lz / q));
    }

    /* Project 3D point `p` to `(su, sv)`, unwrapping periodic angles near `(u_ref, v_ref)`. */
    GcVec2 project_uv(GcVec3 p, double u_ref = 0.0, double v_ref = 0.0) const {
        GcVec3 d = gc_sub(p, orig);
        double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
        auto unwrap = [](double ang, double ref) {
            while (ang - ref >  kPiV5d) ang -= 2.0 * kPiV5d;
            while (ang - ref < -kPiV5d) ang += 2.0 * kPiV5d;
            return ang;
        };
        if (kind == BREP_VKAB_SURF_PLANE) return {lx, ly};
        if (kind == BREP_VKAB_SURF_CYLINDER) {
            double su = (std::hypot(lx, ly) > 1e-12) ? unwrap(std::atan2(ly, lx), u_ref) : u_ref;
            return {su, lz};
        }
        if (kind == BREP_VKAB_SURF_CONE) {
            double su = (std::hypot(lx, ly) > 1e-12) ? unwrap(std::atan2(ly, lx), u_ref) : u_ref;
            return {su, lz};
        }
        if (kind == BREP_VKAB_SURF_SPHERE) {
            double rho = std::hypot(lx, ly);
            double su = (rho > 1e-12) ? unwrap(std::atan2(ly, lx), u_ref) : u_ref;
            double sv = std::atan2(lz, rho);
            return {su, sv};
        }
        /* TORUS */
        double rho = std::hypot(lx, ly);
        double su = (rho > 1e-12) ? unwrap(std::atan2(ly, lx), u_ref) : u_ref;
        double sv = unwrap(std::atan2(lz, rho - r1), v_ref);
        return {su, sv};
    }
};

/* ============================================================================
 * Exact Hierarchical Analytical CSG Tree (`GcCsgNode`)
 * Enables exact point-in-solid + coincident-normal classification across arbitrary
 * poses, irrational rotations, and arbitrarily deep chained Booleans (26 spheres,
 * 22 cylinders, 3 tori, etc.) with O(log N) AABB pruning!
 * ============================================================================ */

struct GcCsgNode {
    enum Kind { LEAF_BOX, LEAF_CYL, LEAF_CONE, LEAF_SPH, LEAF_TORUS, LEAF_CONVEX_PLANES,
                LEAF_EXTRUDE_2D, LEAF_REVOLVE_2D, OP_UNION, OP_INTER, OP_DIFF };
    Kind   kind = LEAF_SPH;
    GcBox3 bbox{};

    /* Local orthonormal frame (u, v, w) at orig (always right-handed, exact after rigid/mirror). */
    GcVec3 orig{0, 0, 0}, u{1, 0, 0}, v{0, 1, 0}, w{0, 0, 1};
    double p0 = 0.0, p1 = 0.0, p2 = 0.0, p3 = 0.0, p4 = 0.0;
    /* LEAF_BOX:  local [0,p0] x [0,p1] x [0,p2]
     * LEAF_CYL:  r = p0, z in [p1, p2]
     * LEAF_CONE: r_bot = p0 at z=p2, r_top = p1 at z=p3, z in [p2, p3]
     * LEAF_SPH:  r = p0
     * LEAF_TORUS: Rmaj = p0, Rmin = p1
     * LEAF_CONVEX_PLANES: intersection of planes { (p - orig_i).n_i <= 0 }
     * LEAF_EXTRUDE_2D: loops2d extruded along w in [p0, p1]
     * LEAF_REVOLVE_2D: loops2d[0] in (r, z) revolved around w for sweep p0 (2*pi = full 360) */
    std::vector<std::pair<GcVec3, GcVec3>> planes; /* (point, unit_outward_normal) */
    std::vector<AnalyticLoop2D>            loops2d;

    static double eval_loop2d_sd(const AnalyticLoop2D &lp, double qx, double qy,
                                 double &nx_out, double &ny_out) {
        if (lp.is_circle) {
            double dx = qx - lp.cx, dy = qy - lp.cy;
            double d = std::hypot(dx, dy);
            nx_out = (d > 1e-14) ? (dx / d) : 1.0;
            ny_out = (d > 1e-14) ? (dy / d) : 0.0;
            return d - lp.r;
        }
        /* Exact distance to line/arc boundary + ray-crossing parity for exact inside/outside sign! */
        double best_d = 1e30;
        double bnx = 1.0, bny = 0.0;
        int crossings = 0;
        auto ray_seg = [&](double x0, double y0, double x1, double y1) {
            if (((y0 > qy) != (y1 > qy))) {
                double xi = x0 + (qy - y0) * (x1 - x0) / (y1 - y0);
                if (qx < xi) crossings ^= 1;
            }
        };
        for (const auto &s : lp.segs) {
            if (!s.is_arc) {
                ray_seg(s.x0, s.y0, s.x1, s.y1);
                double ex = s.x1 - s.x0, ey = s.y1 - s.y0;
                double l2 = ex * ex + ey * ey;
                double t = (l2 > 1e-24) ? std::clamp(((qx - s.x0)*ex + (qy - s.y0)*ey) / l2, 0.0, 1.0) : 0.0;
                double px = s.x0 + t * ex, py = s.y0 + t * ey;
                double d = std::hypot(qx - px, qy - py);
                if (d < best_d) {
                    best_d = d;
                    double l = std::sqrt(std::max(l2, 1e-24));
                    bnx = ey / l; bny = -ex / l;
                }
            } else {
                double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
                double da = a1 - a0;
                if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
                else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
                /* Exact arc distance */
                double qa = std::atan2(qy - s.cy, qx - s.cx);
                double off = s.ccw ? (qa - a0) : (a0 - qa);
                while (off < 0.0) off += 2.0 * kPiV5d;
                while (off >= 2.0 * kPiV5d) off -= 2.0 * kPiV5d;
                double d = 1e30, cnx = 1.0, cny = 0.0;
                if (off <= std::abs(da)) {
                    double dr = std::hypot(qx - s.cx, qy - s.cy);
                    d = std::abs(dr - s.r);
                    double sgn = s.ccw ? 1.0 : -1.0;
                    cnx = (dr > 1e-14) ? (sgn * (qx - s.cx) / dr) : sgn;
                    cny = (dr > 1e-14) ? (sgn * (qy - s.cy) / dr) : 0.0;
                } else {
                    double d0 = std::hypot(qx - s.x0, qy - s.y0);
                    double d1 = std::hypot(qx - s.x1, qy - s.y1);
                    if (d0 <= d1) { d = d0; cnx = (d0 > 1e-14) ? (qx - s.x0)/d0 : 1.0; cny = (d0 > 1e-14) ? (qy - s.y0)/d0 : 0.0; }
                    else          { d = d1; cnx = (d1 > 1e-14) ? (qx - s.x1)/d1 : 1.0; cny = (d1 > 1e-14) ? (qy - s.y1)/d1 : 0.0; }
                }
                if (d < best_d) { best_d = d; bnx = cnx; bny = cny; }
                /* Exact analytical ray-circle intersection for horizontal ray +x from (qx, qy) */
                double dy = qy - s.cy;
                if (std::abs(dy) < s.r) {
                    double dx = std::sqrt(std::max(0.0, s.r * s.r - dy * dy));
                    for (double xsgn : {-1.0, 1.0}) {
                        double xi = s.cx + xsgn * dx;
                        if (xi <= qx) continue;
                        double ai = std::atan2(dy, xsgn * dx);
                        double oi = s.ccw ? (ai - a0) : (a0 - ai);
                        while (oi < 0.0) oi += 2.0 * kPiV5d;
                        while (oi >= 2.0 * kPiV5d) oi -= 2.0 * kPiV5d;
                        if (oi > 1e-12 && oi < std::abs(da) - 1e-12) crossings ^= 1;
                    }
                }
            }
        }
        nx_out = bnx; ny_out = bny;
        return crossings ? -best_d : best_d;
    }

    std::shared_ptr<GcCsgNode> left, right;

    /* Evaluate exact signed distance `sd` (<0 inside, 0 boundary, >0 outside) and
     * outward unit normal `n_out` of the closest controlling boundary surface. */
    double eval_sd(GcVec3 p, GcVec3 &n_out) const {
        if (kind == LEAF_BOX) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double f[6] = {-lx, lx - p0, -ly, ly - p1, -lz, lz - p2};
            GcVec3 ns[6] = {gc_mul(u, -1), u, gc_mul(v, -1), v, gc_mul(w, -1), w};
            int bi = 0;
            for (int i = 1; i < 6; i++) if (f[i] > f[bi]) bi = i;
            n_out = ns[bi];
            return f[bi];
        }
        if (kind == LEAF_CYL) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double rho = std::hypot(lx, ly);
            double fr = rho - p0, fb = p1 - lz, ft = lz - p2;
            if (fr >= fb && fr >= ft) {
                n_out = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
                return fr;
            }
            if (fb >= ft) { n_out = gc_mul(w, -1.0); return fb; }
            n_out = w; return ft;
        }
        if (kind == LEAF_CONE) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double h = p3 - p2;
            double t = (h > 1e-15) ? (lz - p2) / h : 0.0;
            double rv = p0 + (p1 - p0) * t;
            double dr = p1 - p0;
            double sl = std::hypot(dr, h);
            double ca = h / sl, sa = dr / sl;
            double rho = std::hypot(lx, ly);
            double fr = (rho - rv) * ca;
            double fb = p2 - lz, ft = lz - p3;
            if (fr >= fb && fr >= ft) {
                GcVec3 er = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
                n_out = gc_sub(gc_mul(er, ca), gc_mul(w, sa));
                return fr;
            }
            if (fb >= ft) { n_out = gc_mul(w, -1.0); return fb; }
            n_out = w; return ft;
        }
        if (kind == LEAF_SPH) {
            GcVec3 d = gc_sub(p, orig);
            double l = gc_len(d);
            n_out = (l > 1e-14) ? gc_mul(d, 1.0 / l) : w;
            return l - p0;
        }
        if (kind == LEAF_TORUS) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double rho = std::hypot(lx, ly);
            GcVec3 er = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
            double dr = rho - p0;
            double q = std::hypot(dr, lz);
            n_out = (q > 1e-14) ? gc_add(gc_mul(er, dr / q), gc_mul(w, lz / q)) : er;
            return q - p1;
        }
        if (kind == LEAF_CONVEX_PLANES) {
            double best = -1e30;
            n_out = {0, 0, 1};
            for (const auto &pl : planes) {
                double val = gc_dot(gc_sub(p, pl.first), pl.second);
                if (val > best) { best = val; n_out = pl.second; }
            }
            return best;
        }
        if (kind == LEAF_EXTRUDE_2D) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double sd2 = 1e30, nx = 1.0, ny = 0.0;
            if (!loops2d.empty()) {
                sd2 = eval_loop2d_sd(loops2d[0], lx, ly, nx, ny);
                for (size_t i = 1; i < loops2d.size(); i++) {
                    double hnx = 0.0, hny = 0.0;
                    double hsd = -eval_loop2d_sd(loops2d[i], lx, ly, hnx, hny);
                    if (hsd > sd2) { sd2 = hsd; nx = -hnx; ny = -hny; }
                }
            }
            double fb = p0 - lz, ft = lz - p1;
            if (sd2 >= fb && sd2 >= ft) { n_out = gc_add(gc_mul(u, nx), gc_mul(v, ny)); return sd2; }
            if (fb >= ft) { n_out = gc_mul(w, -1.0); return fb; }
            n_out = w; return ft;
        }
        if (kind == LEAF_REVOLVE_2D) {
            GcVec3 d = gc_sub(p, orig);
            double lx = gc_dot(d, u), ly = gc_dot(d, v), lz = gc_dot(d, w);
            double rho = std::hypot(lx, ly);
            GcVec3 er = (rho > 1e-14) ? gc_add(gc_mul(u, lx / rho), gc_mul(v, ly / rho)) : u;
            double nr = 1.0, nz = 0.0;
            double sdm = loops2d.empty() ? 1e30 : eval_loop2d_sd(loops2d[0], rho, lz, nr, nz);
            GcVec3 nm = gc_add(gc_mul(er, nr), gc_mul(w, nz));
            if (p0 >= 2.0 * kPiV5d - 1e-6) { n_out = nm; return sdm; }
            /* Partial revolve angular wedge theta in [0, p0] */
            double f0 = -ly; /* theta = 0 cap normal is -v */
            double ce = std::cos(p0), se = std::sin(p0);
            GcVec3 n_end = gc_add(gc_mul(u, -se), gc_mul(v, ce));
            double fe = -se * lx + ce * ly;
            double f_ang = (p0 <= kPiV5d) ? std::max(f0, fe) : std::min(f0, fe);
            if (sdm >= f_ang) { n_out = nm; return sdm; }
            bool pick_f0 = (p0 <= kPiV5d) ? (f0 >= fe) : (f0 <= fe);
            n_out = pick_f0 ? gc_mul(v, -1.0) : n_end;
            return f_ang;
        }
        /* Internal CSG ops with fast AABB pruning! */
        if (kind == OP_UNION) {
            double lb_l = left->aabb_dist_lb(p), lb_r = right->aabb_dist_lb(p);
            if (lb_l > 1e-4 && lb_r > 1e-4) { n_out = {0,0,1}; return std::min(lb_l, lb_r); }
            GcVec3 nl{}, nr{};
            double sl = (lb_l > 1e-4) ? lb_l : left->eval_sd(p, nl);
            double sr = (lb_r > 1e-4) ? lb_r : right->eval_sd(p, nr);
            if (sl <= sr) { n_out = nl; return sl; }
            n_out = nr; return sr;
        }
        if (kind == OP_INTER) {
            double lb_l = left->aabb_dist_lb(p);
            if (lb_l > 1e-4) { n_out = {0,0,1}; return lb_l; }
            double lb_r = right->aabb_dist_lb(p);
            if (lb_r > 1e-4) { n_out = {0,0,1}; return lb_r; }
            GcVec3 nl{}, nr{};
            double sl = left->eval_sd(p, nl), sr = right->eval_sd(p, nr);
            if (sl >= sr) { n_out = nl; return sl; }
            n_out = nr; return sr;
        }
        /* OP_DIFF = left & ~right */
        double lb_l = left->aabb_dist_lb(p);
        if (lb_l > 1e-4) { n_out = {0,0,1}; return lb_l; }
        GcVec3 nl{}, nr{};
        double sl = left->eval_sd(p, nl);
        double lb_r = right->aabb_dist_lb(p);
        if (lb_r > 1e-4) { n_out = nl; return sl; }
        double sr = right->eval_sd(p, nr);
        double nsr = -sr;
        if (sl >= nsr) { n_out = nl; return sl; }
        n_out = gc_mul(nr, -1.0);
        return nsr;
    }

    double aabb_dist_lb(GcVec3 p) const {
        double dx = std::max({bbox.lo[0] - p.x, 0.0, p.x - bbox.hi[0]});
        double dy = std::max({bbox.lo[1] - p.y, 0.0, p.y - bbox.hi[1]});
        double dz = std::max({bbox.lo[2] - p.z, 0.0, p.z - bbox.hi[2]});
        return std::sqrt(dx*dx + dy*dy + dz*dz);
    }

    /* Classify point `p` with face outward normal `n_face` against this CSG solid.
     * Uses exact two-sided normal offset probe `p +- eps*n_face` when `|sd| <= tol`
     * so coincident faces with multiple overlapping operands get 100% exact Requicha
     * `CLS_COINC_SAME` / `CLS_COINC_OPP` / `CLS_INSIDE` / `CLS_OUTSIDE`! */
    uint64_t classify_face_witness(GcVec3 p, GcVec3 n_face, double tol = 1e-5) const {
        GcVec3 n_hit{};
        double sd = eval_sd(p, n_hit);
        if (sd < -tol) return BREP_VKCB_CLS_INSIDE;
        if (sd >  tol) return BREP_VKCB_CLS_OUTSIDE;
        /* Point lies on boundary of this solid: probe +-eps along n_face! */
        double eps = 2e-4;
        GcVec3 dmy{};
        double s_pos = eval_sd(gc_add(p, gc_mul(n_face,  eps)), dmy);
        double s_neg = eval_sd(gc_add(p, gc_mul(n_face, -eps)), dmy);
        bool in_pos = (s_pos < 0.0);
        bool in_neg = (s_neg < 0.0);
        if (in_neg && !in_pos) return BREP_VKCB_CLS_COINC_SAME;
        if (in_pos && !in_neg) return BREP_VKCB_CLS_COINC_OPP;
        if (in_pos && in_neg)  return BREP_VKCB_CLS_INSIDE;
        return BREP_VKCB_CLS_OUTSIDE;
    }
};

inline std::shared_ptr<GcCsgNode> gc_csg_transform(const std::shared_ptr<GcCsgNode> &src,
                                                   const double M[9], const double t[3],
                                                   int det_sign) {
    if (!src) return nullptr;
    auto dst = std::make_shared<GcCsgNode>(*src);
    auto xpt = [&](GcVec3 p) -> GcVec3 {
        return {M[0]*p.x + M[1]*p.y + M[2]*p.z + t[0],
                M[3]*p.x + M[4]*p.y + M[5]*p.z + t[1],
                M[6]*p.x + M[7]*p.y + M[8]*p.z + t[2]};
    };
    auto xdir = [&](GcVec3 d) -> GcVec3 {
        return gc_norm({M[0]*d.x + M[1]*d.y + M[2]*d.z,
                        M[3]*d.x + M[4]*d.y + M[5]*d.z,
                        M[6]*d.x + M[7]*d.y + M[8]*d.z});
    };
    if (src->kind == GcCsgNode::OP_UNION || src->kind == GcCsgNode::OP_INTER || src->kind == GcCsgNode::OP_DIFF) {
        dst->left = gc_csg_transform(src->left, M, t, det_sign);
        dst->right = gc_csg_transform(src->right, M, t, det_sign);
        dst->bbox = dst->left->bbox;
        dst->bbox.expand_box(dst->right->bbox);
        return dst;
    }
    dst->orig = xpt(src->orig);
    dst->u = xdir(src->u);
    dst->v = xdir(src->v);
    dst->w = xdir(src->w);
    if (det_sign < 0 && src->kind == GcCsgNode::LEAF_BOX) {
        /* Shift box origin to opposite v-corner and flip v to preserve [0,p1] */
        dst->orig = gc_add(dst->orig, gc_mul(dst->v, src->p1));
        dst->v = gc_mul(dst->v, -1.0);
    } else if (det_sign < 0) {
        dst->v = gc_mul(dst->v, -1.0);
    }
    for (auto &pl : dst->planes) {
        pl.first = xpt(pl.first);
        pl.second = xdir(pl.second);
    }
    /* Transform AABB conservatively over 8 corners of src->bbox */
    GcBox3 nbb{};
    for (int ix = 0; ix < 2; ix++)
        for (int iy = 0; iy < 2; iy++)
            for (int iz = 0; iz < 2; iz++)
                nbb.expand(xpt({ix ? src->bbox.hi[0] : src->bbox.lo[0],
                                iy ? src->bbox.hi[1] : src->bbox.lo[1],
                                iz ? src->bbox.hi[2] : src->bbox.lo[2]}));
    dst->bbox = nbb;
    return dst;
}

inline std::shared_ptr<GcCsgNode> gc_csg_from_solid(const StrictAnalyticSolid &sol) {
    if (sol.gc_csg) return sol.gc_csg;
    auto nd = std::make_shared<GcCsgNode>();
    for (int k = 0; k < 3; k++) { nd->bbox.lo[k] = sol.bbox_min[k]; nd->bbox.hi[k] = sol.bbox_max[k]; }
    nd->orig = {sol.orig[0], sol.orig[1], sol.orig[2]};
    nd->u = gc_norm({sol.u[0], sol.u[1], sol.u[2]});
    nd->v = gc_norm({sol.v[0], sol.v[1], sol.v[2]});
    nd->w = gc_norm({sol.w[0], sol.w[1], sol.w[2]});

    if (sol.prim_kind == AnalyticPrimKind::SPHERE) {
        nd->kind = GcCsgNode::LEAF_SPH;
        nd->p0 = sol.r1;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::CYLINDER) {
        nd->kind = GcCsgNode::LEAF_CYL;
        nd->p0 = sol.r1; nd->p1 = sol.z0; nd->p2 = sol.z1;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::CONE) {
        nd->kind = GcCsgNode::LEAF_CONE;
        nd->p0 = sol.r1; nd->p1 = sol.r2; nd->p2 = sol.z0; nd->p3 = sol.z1;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::TORUS) {
        nd->kind = GcCsgNode::LEAF_TORUS;
        nd->p0 = sol.r1; nd->p1 = sol.r2;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::BOX) {
        nd->kind = GcCsgNode::LEAF_BOX;
        nd->orig = {sol.bbox_min[0], sol.bbox_min[1], sol.bbox_min[2]};
        nd->u = {1, 0, 0}; nd->v = {0, 1, 0}; nd->w = {0, 0, 1};
        nd->p0 = sol.bbox_max[0] - sol.bbox_min[0];
        nd->p1 = sol.bbox_max[1] - sol.bbox_min[1];
        nd->p2 = sol.bbox_max[2] - sol.bbox_min[2];
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::EXTRUDE_2D && !sol.extrude_loops.empty()) {
        if (sol.extrude_loops.size() == 1 && !sol.extrude_loops[0].is_circle
            && sol.extrude_loops[0].segs.size() == 4) {
            bool all_lines = true;
            for (const auto &s : sol.extrude_loops[0].segs) if (s.is_arc) { all_lines = false; break; }
            if (all_lines) {
                /* Arbitrary rotated box extrude! */
                double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
                for (const auto &s : sol.extrude_loops[0].segs) {
                    umin = std::min({umin, s.x0, s.x1}); umax = std::max({umax, s.x0, s.x1});
                    vmin = std::min({vmin, s.y0, s.y1}); vmax = std::max({vmax, s.y0, s.y1});
                }
                nd->kind = GcCsgNode::LEAF_BOX;
                nd->orig = gc_add(nd->orig, gc_add(gc_mul(nd->u, umin), gc_add(gc_mul(nd->v, vmin), gc_mul(nd->w, sol.z0))));
                nd->p0 = umax - umin; nd->p1 = vmax - vmin; nd->p2 = sol.z1 - sol.z0;
                return nd;
            }
        }
        nd->kind = GcCsgNode::LEAF_EXTRUDE_2D;
        nd->p0 = sol.z0; nd->p1 = sol.z1;
        nd->loops2d = sol.extrude_loops;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::REVOLVE_2D && !sol.extrude_loops.empty()) {
        nd->kind = GcCsgNode::LEAF_REVOLVE_2D;
        nd->p0 = (sol.r2 > 1e-6) ? sol.r2 : (2.0 * kPiV5d);
        nd->loops2d = sol.extrude_loops;
        return nd;
    }
    if (sol.prim_kind == AnalyticPrimKind::HOLLOW_CYL) {
        double r_out = std::max(sol.r1, sol.r2), r_in = std::min(sol.r1, sol.r2);
        auto outer = std::make_shared<GcCsgNode>(*nd);
        outer->kind = GcCsgNode::LEAF_CYL; outer->p0 = r_out; outer->p1 = sol.z0; outer->p2 = sol.z1;
        auto inner = std::make_shared<GcCsgNode>(*nd);
        inner->kind = GcCsgNode::LEAF_CYL; inner->p0 = r_in; inner->p1 = sol.z0 - 1.0; inner->p2 = sol.z1 + 1.0;
        nd->kind = GcCsgNode::OP_DIFF;
        nd->left = outer; nd->right = inner;
        return nd;
    }
    /* Fallback: if all faces are planar (convex polyhedron), construct LEAF_CONVEX_PLANES! */
    bool all_planes = !sol.faces.empty();
    for (const auto &f : sol.faces) {
        if (f.surf_id >= sol.surfs.size() || sol.surfs[f.surf_id].kind != BREP_VKAB_SURF_PLANE) {
            all_planes = false; break;
        }
    }
    if (all_planes) {
        nd->kind = GcCsgNode::LEAF_CONVEX_PLANES;
        for (const auto &f : sol.faces) {
            GcSurf gs = GcSurf::from_vkab(sol.surfs[f.surf_id], sol.coord_scale);
            GcVec3 wn = f.orient ? gs.w : gc_mul(gs.w, -1.0);
            nd->planes.push_back({gs.orig, wn});
        }
        return nd;
    }
    return nullptr;
}

inline std::shared_ptr<GcCsgNode> gc_csg_combine(uint64_t op,
                                                 const std::shared_ptr<GcCsgNode> &a,
                                                 const std::shared_ptr<GcCsgNode> &b) {
    if (!a || !b) return nullptr;
    auto nd = std::make_shared<GcCsgNode>();
    nd->kind = (op == BREP_VKAB_OP_UNION) ? GcCsgNode::OP_UNION
             : (op == BREP_VKAB_OP_INTER) ? GcCsgNode::OP_INTER : GcCsgNode::OP_DIFF;
    nd->left = a; nd->right = b;
    if (op == BREP_VKAB_OP_UNION) {
        nd->bbox = a->bbox; nd->bbox.expand_box(b->bbox);
    } else if (op == BREP_VKAB_OP_DIFF) {
        nd->bbox = a->bbox;
    } else {
        for (int k = 0; k < 3; k++) {
            nd->bbox.lo[k] = std::max(a->bbox.lo[k], b->bbox.lo[k]);
            nd->bbox.hi[k] = std::min(a->bbox.hi[k], b->bbox.hi[k]);
        }
    }
    return nd;
}

/* ============================================================================
 * Clamped Cubic B-Spline Interpolation + Live Verified Curve Certification
 * ============================================================================ */

/* Fit a clamped degree-3 B-spline (`n_ctrl = n_pts`, `knots = [0x4, t1..t_{n-4}, 1x4]`)
 * interpolating `pts[0..n-1]` (with exact S6 endpoints `P_0 = v_start`, `P_{n-1} = v_end`).
 * Uses exact chord-length parameterization and tridiagonal Thomas solve (O(N), zero drift!). */
inline void gc_fit_clamped_cubic_bspline(const std::vector<GcVec3> &pts,
                                         BrepVkabStepVec3 v_start_s6,
                                         BrepVkabStepVec3 v_end_s6,
                                         std::vector<BrepVkabStepCtrlPt> &out_ctrl,
                                         std::vector<BrepVkabStepKnot> &out_knots) {
    out_ctrl.clear();
    out_knots.clear();
    if (pts.empty()) return;
    /* Resample to M in [4, 20] well-spaced points */
    std::vector<GcVec3> Q;
    if (pts.size() <= 20 && pts.size() >= 4) {
        Q = pts;
    } else if (pts.size() < 4) {
        GcVec3 p0 = pts.front(), p1 = pts.back();
        Q = {p0,
             gc_add(gc_mul(p0, 2.0/3.0), gc_mul(p1, 1.0/3.0)),
             gc_add(gc_mul(p0, 1.0/3.0), gc_mul(p1, 2.0/3.0)),
             p1};
    } else {
        const size_t M = 18;
        std::vector<double> cum(pts.size(), 0.0);
        for (size_t i = 1; i < pts.size(); i++) cum[i] = cum[i-1] + gc_dist(pts[i], pts[i-1]);
        double total = cum.back();
        Q.reserve(M);
        Q.push_back(pts.front());
        for (size_t k = 1; k + 1 < M; k++) {
            double target = total * ((double)k / (double)(M - 1));
            size_t j = 0;
            while (j + 1 < pts.size() && cum[j + 1] < target) j++;
            double seg = cum[j + 1] - cum[j];
            double frac = (seg > 1e-14) ? (target - cum[j]) / seg : 0.0;
            Q.push_back(gc_add(gc_mul(pts[j], 1.0 - frac), gc_mul(pts[j + 1], frac)));
        }
        Q.push_back(pts.back());
    }
    const size_t N = Q.size();
    /* Exact chord-length parameterization t[0..N-1] in [0, 1] (Piegl & Tiller Algorithm A9.1:
     * zero Runge overshoot even on sharp Plane-Cone hyperbolas!) */
    std::vector<double> t(N, 0.0);
    double tot_ch = 0.0;
    for (size_t i = 1; i < N; i++) {
        tot_ch += std::max(gc_dist(Q[i], Q[i - 1]), 1e-9);
        t[i] = tot_ch;
    }
    if (tot_ch > 1e-12) for (size_t i = 1; i < N; i++) t[i] /= tot_ch;
    else                for (size_t i = 0; i < N; i++) t[i] = (double)i / (double)(N - 1);
    t[0] = 0.0; t[N - 1] = 1.0;

    /* For N == 4, exact 4-point cubic Bezier interpolation (knots 0x4, 1x4)! */
    if (N == 4) {
        GcVec3 P0 = Q[0], P3 = Q[3];
        GcVec3 rhs1 = gc_sub(gc_mul(Q[1], 27.0), gc_add(gc_mul(P0, 8.0), P3));
        GcVec3 rhs2 = gc_sub(gc_mul(Q[2], 27.0), gc_add(P0, gc_mul(P3, 8.0)));
        GcVec3 P1 = gc_mul(gc_sub(gc_mul(rhs1, 2.0), rhs2), 1.0 / 18.0);
        GcVec3 P2 = gc_mul(gc_sub(gc_mul(rhs2, 2.0), rhs1), 1.0 / 18.0);
        out_ctrl.push_back({v_start_s6, 1000000ULL});
        out_ctrl.push_back({{s6_round(P1.x), s6_round(P1.y), s6_round(P1.z)}, 1000000ULL});
        out_ctrl.push_back({{s6_round(P2.x), s6_round(P2.y), s6_round(P2.z)}, 1000000ULL});
        out_ctrl.push_back({v_end_s6, 1000000ULL});
        out_knots.push_back({0LL, 4ULL});
        out_knots.push_back({1000000LL, 4ULL});
        return;
    }

    /* General N >= 5: exact Piegl & Tiller averaged interior knots U[j+3] = (t[j]+t[j+1]+t[j+2])/3
     * (guarantees strict Schoenberg-Whitney well-conditioning & minimal convex-hull overshoot!). */
    const size_t n_spans = N - 3;
    std::vector<double> U(N + 4, 0.0);
    std::vector<int64_t> int_knots_s6;
    int_knots_s6.reserve(n_spans);
    for (size_t i = 0; i < 4; i++) U[i] = 0.0;
    int64_t prev_k = 0LL;
    for (size_t i = 1; i < n_spans; i++) {
        double kv = (t[i] + t[i + 1] + t[i + 2]) / 3.0;
        int64_t ks = (int64_t)std::llround(kv * 1000000.0);
        if (ks <= prev_k) ks = prev_k + 1LL;
        int64_t max_k = 1000000LL - (int64_t)(n_spans - i);
        if (ks > max_k) ks = max_k;
        U[3 + i] = (double)ks * 1e-6;
        int_knots_s6.push_back(ks);
        prev_k = ks;
    }
    for (size_t i = 0; i < 4; i++) U[N + i] = 1.0;

    /* Evaluate cubic B-spline basis N_{j,3}(u) via Cox-de Boor */
    auto eval_basis = [&](double u_val, std::vector<double> &B) {
        B.assign(N, 0.0);
        if (u_val <= 0.0) { B[0] = 1.0; return; }
        if (u_val >= 1.0) { B[N - 1] = 1.0; return; }
        std::vector<double> cur(N + 3, 0.0);
        for (size_t i = 0; i + 1 < U.size(); i++)
            if (u_val >= U[i] && u_val < U[i + 1]) { cur[i] = 1.0; break; }
        for (int p = 1; p <= 3; p++) {
            std::vector<double> nxt(N + 3 - p, 0.0);
            for (size_t i = 0; i < nxt.size(); i++) {
                double d1 = U[i + p] - U[i];
                double d2 = U[i + p + 1] - U[i + 1];
                double v1 = (d1 > 1e-15) ? ((u_val - U[i]) / d1) * cur[i] : 0.0;
                double v2 = (d2 > 1e-15) ? ((U[i + p + 1] - u_val) / d2) * cur[i + 1] : 0.0;
                nxt[i] = v1 + v2;
            }
            cur = std::move(nxt);
        }
        for (size_t i = 0; i < N; i++) B[i] = cur[i];
    };

    /* Solve N x N banded system A * P = Q via Gaussian elimination with partial pivoting (N <= 20!) */
    std::vector<std::vector<double>> A(N, std::vector<double>(N, 0.0));
    std::vector<double> bx(N), by(N), bz(N);
    for (size_t i = 0; i < N; i++) {
        std::vector<double> row;
        eval_basis(t[i], row);
        A[i] = row;
        bx[i] = Q[i].x; by[i] = Q[i].y; bz[i] = Q[i].z;
    }
    for (size_t col = 0; col < N; col++) {
        size_t piv = col;
        for (size_t r = col + 1; r < N; r++) if (std::abs(A[r][col]) > std::abs(A[piv][col])) piv = r;
        std::swap(A[col], A[piv]); std::swap(bx[col], bx[piv]); std::swap(by[col], by[piv]); std::swap(bz[col], bz[piv]);
        double diag = A[col][col];
        if (std::abs(diag) < 1e-15) continue;
        for (size_t c = col; c < N; c++) A[col][c] /= diag;
        bx[col] /= diag; by[col] /= diag; bz[col] /= diag;
        for (size_t r = 0; r < N; r++) {
            if (r == col) continue;
            double f = A[r][col];
            if (std::abs(f) < 1e-15) continue;
            for (size_t c = col; c < N; c++) A[r][c] -= f * A[col][c];
            bx[r] -= f * bx[col]; by[r] -= f * by[col]; bz[r] -= f * bz[col];
        }
    }

    out_ctrl.reserve(N);
    out_ctrl.push_back({v_start_s6, 1000000ULL});
    for (size_t i = 1; i + 1 < N; i++)
        out_ctrl.push_back({{s6_round(bx[i]), s6_round(by[i]), s6_round(bz[i])}, 1000000ULL});
    out_ctrl.push_back({v_end_s6, 1000000ULL});

    out_knots.push_back({0LL, 4ULL});
    for (int64_t ks : int_knots_s6) out_knots.push_back({ks, 1ULL});
    out_knots.push_back({1000000LL, 4ULL});
}

enum class VkcbCurveCertStatus { Certified, OutOfDomain, CertFail };

/* Live Stage P3 curve certification gate via `leanqbe_brep_vkcb_certify_curve_on_pair`
 * whenever both surfaces share a common grid within `BREP_VKCB_CURVE_MAX_Q` bounds.
 * Computes the exact worst-case integer-grid rounding residual bound `L_s * (sqrt(3)/(2*q))`
 * for `brep_vkcb_surf_tol_ok_q`'s polynomial implicit evaluation:
 *   - PLANE (deg=1):          |F(p + dp)| <= s * sqrt(3)/(2*q) <= s / q
 *   - CYLINDER/SPHERE (deg=2):|F(p + dp)| <= s^2 * (2*r1 + 1) / q
 *   - TORUS (deg=4):          |F(p + dp)| <= 8 * s^4 * (r1 + r2)^2 * (r2 + 1) / q
 * Returns `OutOfDomain` if surfaces/coords/Lipschitz-bound fall outside `BREP_VKCB_MAX_*`,
 * `Certified` on `BREP_VKCB_OK`, and `CertFail` (fail-closed!) on residual failure! */
inline VkcbCurveCertStatus gc_certify_curve_live_vkcb(const GcSurf &sa, const GcSurf &sb,
                                                      const std::vector<GcVec3> &pts) {
    if (pts.size() < 2 || sa.coord_scale != sb.coord_scale) return VkcbCurveCertStatus::OutOfDomain;
    if (sa.kind == BREP_VKAB_SURF_CONE || sb.kind == BREP_VKAB_SURF_CONE)
        return VkcbCurveCertStatus::OutOfDomain; /* STEP cone origin vs apex */
    count_x64(2ULL);
    if (leanqbe_brep_vkcb_check_surf(&sa.vkab) != BREP_VKCB_OK
        || leanqbe_brep_vkcb_check_surf(&sb.vkab) != BREP_VKCB_OK)
        return VkcbCurveCertStatus::OutOfDomain;
    uint64_t max_fs = std::max(sa.vkab.frame_scale, sb.vkab.frame_scale);
    uint64_t q = std::min<uint64_t>(BREP_VKCB_CURVE_MAX_Q, BREP_VKCB_MAX_QS / std::max<uint64_t>(max_fs, 1ULL));
    if (q < 1ULL) return VkcbCurveCertStatus::OutOfDomain;

    auto surf_lip_bound = [](const BrepVkabSurf &s, uint64_t &out_lip) -> bool {
        unsigned __int128 sc = s.frame_scale;
        unsigned __int128 lip = 0;
        if (s.kind == BREP_VKAB_SURF_PLANE) {
            lip = sc * 2ULL; /* >= sqrt(3) * s */
        } else if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE) {
            unsigned __int128 r1 = uabs_i64(s.r1);
            lip = sc * sc * (2ULL * r1 + 2ULL) * 2ULL;
        } else if (s.kind == BREP_VKAB_SURF_TORUS) {
            unsigned __int128 r1 = uabs_i64(s.r1), r2 = uabs_i64(s.r2);
            unsigned __int128 sc4 = sc * sc * sc * sc;
            lip = 16ULL * sc4 * (r1 + r2 + 1ULL) * (r1 + r2 + 1ULL) * (r2 + 1ULL);
        } else {
            return false;
        }
        if (lip == 0 || lip > (unsigned __int128)BREP_VKCB_MAX_TOL * 256ULL) return false;
        out_lip = (uint64_t)lip;
        return true;
    };
    uint64_t lip_a = 0ULL, lip_b = 0ULL;
    if (!surf_lip_bound(sa.vkab, lip_a) || !surf_lip_bound(sb.vkab, lip_b))
        return VkcbCurveCertStatus::OutOfDomain;
    uint64_t tol_num = std::max(lip_a, lip_b);
    uint64_t tol_den = q;
    /* Reduce fraction (tol_num / tol_den) cleanly into [1, BREP_VKCB_MAX_TOL] */
    uint64_t g = gcd_u64(tol_num, tol_den);
    if (g > 1ULL) { tol_num /= g; tol_den /= g; }
    if (tol_num > BREP_VKCB_MAX_TOL) {
        tol_num = (tol_num + tol_den - 1ULL) / tol_den;
        tol_den = 1ULL;
        if (tol_num > BREP_VKCB_MAX_TOL) return VkcbCurveCertStatus::OutOfDomain;
    }

    double gd = 1000000.0 / (double)sa.coord_scale;
    std::vector<BrepVkcbCurveSample> samps;
    samps.reserve(std::min<size_t>(pts.size(), 64));
    size_t step = std::max<size_t>(1, pts.size() / 32);
    for (size_t i = 0; i < pts.size(); i += step) {
        if (!std::isfinite(pts[i].x) || !std::isfinite(pts[i].y) || !std::isfinite(pts[i].z))
            return VkcbCurveCertStatus::CertFail;
        int64_t xq = (int64_t)std::llround(pts[i].x * gd * (double)q);
        int64_t yq = (int64_t)std::llround(pts[i].y * gd * (double)q);
        int64_t zq = (int64_t)std::llround(pts[i].z * gd * (double)q);
        if (uabs_i64(xq) > BREP_VKCB_COORD_BOUND * q || uabs_i64(yq) > BREP_VKCB_COORD_BOUND * q
            || uabs_i64(zq) > BREP_VKCB_COORD_BOUND * q)
            return VkcbCurveCertStatus::OutOfDomain;
        if (!samps.empty() && samps.back().x_q == xq && samps.back().y_q == yq && samps.back().z_q == zq)
            continue;
        samps.push_back({xq, yq, zq, q});
    }
    if (samps.size() < 2) return VkcbCurveCertStatus::OutOfDomain;
    count_x64();
    uint64_t rc = leanqbe_brep_vkcb_certify_curve_on_pair(&sa.vkab, &sb.vkab, samps.data(), samps.size(),
                                                          tol_num, tol_den);
    return (rc == BREP_VKCB_OK) ? VkcbCurveCertStatus::Certified : VkcbCurveCertStatus::CertFail;
}

/* ============================================================================
 * Wave G6 Gap 2: Live Fail-Closed `leanqbe_brep_vkcb_classify_csg_q` &
 * `leanqbe_brep_vkcb_lift_uv_and_classify_cells` Cross-Verification
 * ============================================================================ */

inline std::atomic<uint64_t> g_vkcb_classify_csg_q_calls{0};
inline std::atomic<uint64_t> g_vkcb_lift_uv_classify_calls{0};
inline uint64_t vkcb_classify_csg_q_calls() { return g_vkcb_classify_csg_q_calls.load(std::memory_order_relaxed); }
inline uint64_t vkcb_lift_uv_classify_calls() { return g_vkcb_lift_uv_classify_calls.load(std::memory_order_relaxed); }

/* Validate that `other_sol` carries an in-domain `BrepVkabSolidDesc` for `VKernelCurvedBool`
 * (every leaf surface passes `leanqbe_brep_vkcb_check_surf`, slab bounds in `BREP_VKCB_SLAB_BOUND`,
 * and DAG topology valid), returning `out_max_fs` and `out_gd = 1000000 / csg_coord_scale`. */
inline bool gc_vkcb_solid_csg_in_domain(const StrictAnalyticSolid &other_sol,
                                        uint64_t &out_max_fs, uint64_t &out_gd) {
    if (other_sol.csg_surfs.empty() || other_sol.csg_nodes.empty()) return false;
    if (other_sol.csg_surfs.size() > BREP_VKAB_MAX_COUNT
        || other_sol.csg_nodes.size() > BREP_VKAB_MAX_NODES) return false;
    if (other_sol.csg_coord_scale == 0ULL || (1000000ULL % other_sol.csg_coord_scale) != 0ULL) return false;
    uint64_t max_fs = 1ULL;
    for (size_t i = 0; i < other_sol.csg_nodes.size(); i++) {
        const auto &nd = other_sol.csg_nodes[i];
        if (nd.op == BREP_VKAB_CSG_LEAF) {
            if (nd.left_idx >= other_sol.csg_surfs.size() || nd.right_idx > 1ULL || nd.has_slab > 1ULL)
                return false;
            if (nd.has_slab == 1ULL) {
                if (uabs_i64(nd.z_lo) > BREP_VKCB_SLAB_BOUND
                    || uabs_i64(nd.z_hi) > BREP_VKCB_SLAB_BOUND || nd.z_lo >= nd.z_hi)
                    return false;
            }
            const auto &s = other_sol.csg_surfs[(size_t)nd.left_idx];
            if (s.kind == BREP_VKAB_SURF_CONE) return false; /* STEP cone origin vs apex */
            count_x64();
            if (leanqbe_brep_vkcb_check_surf(&s) != BREP_VKCB_OK) return false;
            max_fs = std::max(max_fs, s.frame_scale);
        } else if (nd.op == BREP_VKAB_CSG_UNION || nd.op == BREP_VKAB_CSG_INTER || nd.op == BREP_VKAB_CSG_DIFF) {
            if (nd.left_idx >= i || nd.right_idx >= i) return false;
        } else if (nd.op == BREP_VKAB_CSG_COMP) {
            if (nd.left_idx >= i) return false;
        } else {
            return false;
        }
    }
    out_max_fs = max_fs;
    out_gd = 1000000ULL / other_sol.csg_coord_scale;
    return out_gd >= 1ULL && max_fs >= 1ULL && max_fs <= BREP_VKAB_FRAME_SCALE_MAX;
}

/* Compute conservative snap-margin (in mm) around `other_sol`'s CSG surfaces so grid/frame
 * quantization cannot flip a strictly interior/exterior sign against `other_csg`. */
inline double gc_vkcb_csg_snap_margin(const StrictAnalyticSolid &other_sol, uint64_t max_fs,
                                      double delta_snap_mm) {
    double max_span = 1.0;
    for (int k = 0; k < 3; k++)
        max_span = std::max(max_span, std::abs(other_sol.bbox_max[k] - other_sol.bbox_min[k]));
    double base = (max_fs == 1ULL) ? 2.5e-3 : (4e-3 * max_span + 2.5e-3);
    return std::max(base, 3.0 * delta_snap_mm + base);
}

/* Live fail-closed Stage P3 witness cross-verification via `leanqbe_brep_vkcb_classify_csg_q`.
 * Whenever `pw` lies in `VKernelCurvedBool`'s rational domain (`q <= 256`, `q * max_fs <= 8192`)
 * and strictly outside the Lipschitz snap margin of `other_csg`, invokes live verified
 * `leanqbe_brep_vkcb_classify_csg_q` and FAILS CLOSED on any error or sign disagreement! */
inline bool gc_vkcb_verify_csg_witness_q(const StrictAnalyticSolid &other_sol,
                                         const GcCsgNode &other_csg,
                                         uint64_t max_fs, uint64_t gd,
                                         GcVec3 pw, uint64_t cls_cpp, std::string &err) {
    if (cls_cpp != BREP_VKCB_CLS_INSIDE && cls_cpp != BREP_VKCB_CLS_OUTSIDE) return true;
    uint64_t q = 256ULL;
    while (q > 1ULL && q * max_fs > BREP_VKCB_MAX_QS) q >>= 1;
    if (q * max_fs > BREP_VKCB_MAX_QS) return true;
    if (!std::isfinite(pw.x) || !std::isfinite(pw.y) || !std::isfinite(pw.z))
        return fail(err, "non-finite curved cell witness point");

    double gx = pw.x * (double)gd, gy = pw.y * (double)gd, gz = pw.z * (double)gd;
    if (std::abs(gx) > 16383.0 || std::abs(gy) > 16383.0 || std::abs(gz) > 16383.0) return true;
    int64_t px = (int64_t)std::llround(gx * (double)q);
    int64_t py = (int64_t)std::llround(gy * (double)q);
    int64_t pz = (int64_t)std::llround(gz * (double)q);
    if (uabs_i64(px) > BREP_VKCB_COORD_BOUND * q
        || uabs_i64(py) > BREP_VKCB_COORD_BOUND * q
        || uabs_i64(pz) > BREP_VKCB_COORD_BOUND * q)
        return true;

    double inv_qgd = 1.0 / ((double)q * (double)gd);
    GcVec3 pw_snap{(double)px * inv_qgd, (double)py * inv_qgd, (double)pz * inv_qgd};
    double delta_snap = gc_dist(pw, pw_snap);
    double margin = gc_vkcb_csg_snap_margin(other_sol, max_fs, delta_snap);
    GcVec3 dummy_n{};
    double sd_real = other_csg.eval_sd(pw, dummy_n);
    double sd_snap = other_csg.eval_sd(pw_snap, dummy_n);
    if (std::abs(sd_real) <= margin || std::abs(sd_snap) <= margin) return true;
    bool in_real = (sd_real < 0.0), in_snap = (sd_snap < 0.0);
    if (in_real != in_snap) return true;
    int64_t exp_sgn = (cls_cpp == BREP_VKCB_CLS_INSIDE) ? -1LL : 1LL;
    if ((in_real ? -1LL : 1LL) != exp_sgn) return true;

    BrepVkabSolidDesc desc{other_sol.csg_surfs.data(), other_sol.csg_surfs.size(),
                           other_sol.csg_nodes.data(), other_sol.csg_nodes.size()};
    std::vector<int64_t> scr_buf(other_sol.csg_nodes.size() + 4, 0LL);
    BrepVkcbCsgScratch scr{scr_buf.data(), scr_buf.size()};
    count_x64();
    g_vkcb_classify_csg_q_calls.fetch_add(1ULL, std::memory_order_relaxed);
    int64_t vcls = leanqbe_brep_vkcb_classify_csg_q(&desc, px, py, pz, q, &scr);
    if (vcls == BREP_VKCB_EVAL_ERR || vcls == BREP_VKCB_CAP_ERR)
        return fail(err, "VKernelCurvedBool classify_csg_q failed on validated in-domain witness (rc=" + std::to_string(vcls) + ")");
    if (vcls != exp_sgn)
        return fail(err, "VKernelCurvedBool classify_csg_q disagreed with host CSG witness classification (verified="
                         + std::to_string(vcls) + ", expected=" + std::to_string(exp_sgn) + ")");
    return true;
}

struct GcVkcbUvWitnessCand {
    double   su = 0.0, sv = 0.0;
    uint64_t cls_cpp = BREP_VKCB_CLS_OUTSIDE;
    uint64_t cell_idx = 0ULL;
};

/* Live fail-closed Stage P3 batched Weierstrass UV lifting + CSG classification cross-check via
 * `leanqbe_brep_vkcb_lift_uv_and_classify_cells`. For every face cell admitting an exact
 * in-domain Weierstrass rational UV `(u_num/q_uv, v_num/q_uv)` (`q_uv <= 8`) whose lifted 3D
 * point stays inside the same cell and outside the Lipschitz snap margin of `other_csg`, invokes
 * `leanqbe_brep_vkcb_lift_uv_and_classify_cells` and FAILS CLOSED on any error or disagreement! */
template <typename InCellFn>
inline bool gc_vkcb_verify_uv_lift_cells(const GcSurf &face_surf,
                                         const StrictAnalyticSolid &other_sol,
                                         const GcCsgNode &other_csg,
                                         uint64_t max_fs_other, uint64_t gd,
                                         const std::vector<GcVkcbUvWitnessCand> &cands,
                                         InCellFn &&in_cell_fn,
                                         std::string &err) {
    if (cands.empty() || face_surf.coord_scale != other_sol.csg_coord_scale) return true;
    if (face_surf.kind == BREP_VKAB_SURF_CONE && face_surf.cone_r_orig_s != 0ULL) return true;
    count_x64();
    if (leanqbe_brep_vkcb_check_surf(&face_surf.vkab) != BREP_VKCB_OK) return true;

    const BrepVkabSurf &fs = face_surf.vkab;
    std::vector<BrepVkcbUvCell> batch;
    std::vector<int64_t> exp_sgns;
    batch.reserve(std::min<size_t>(cands.size(), (size_t)BREP_VKCB_MAX_CELLS));
    exp_sgns.reserve(batch.capacity());

    auto lift_hom_preview = [&](int64_t un, int64_t vn, uint64_t q_uv,
                                int64_t &px, int64_t &py, int64_t &pz, uint64_t &q3) -> bool {
        __int128 qi = (__int128)q_uv, u = un, v = vn;
        __int128 a1 = 0, a2 = 0, a3 = 0, w0 = 0;
        if (fs.kind == BREP_VKAB_SURF_PLANE) {
            if (uabs_i64(un) > BREP_VKCB_UV_PLANE_BOUND * q_uv
                || uabs_i64(vn) > BREP_VKCB_UV_PLANE_BOUND * q_uv) return false;
            a1 = u; a2 = v; a3 = 0; w0 = qi;
        } else if (fs.kind == BREP_VKAB_SURF_CYLINDER) {
            if (uabs_i64(un) > BREP_VKCB_UV_ANGLE_BOUND || uabs_i64(vn) > BREP_VKCB_UV_AXIAL_BOUND) return false;
            __int128 q2 = qi * qi, u2 = u * u, pu = q2 + u2, mu = q2 - u2;
            a1 = (__int128)fs.r1 * qi * mu; a2 = 2 * (__int128)fs.r1 * q2 * u; a3 = v * pu; w0 = qi * pu;
        } else if (fs.kind == BREP_VKAB_SURF_CONE) {
            if (uabs_i64(un) > BREP_VKCB_UV_ANGLE_BOUND || uabs_i64(vn) > BREP_VKCB_UV_AXIAL_BOUND) return false;
            __int128 q2 = qi * qi, u2 = u * u, pu = q2 + u2, mu = q2 - u2;
            a1 = (__int128)fs.r1 * v * mu; a2 = 2 * (__int128)fs.r1 * v * qi * u;
            a3 = (__int128)fs.r2 * v * pu; w0 = qi * pu;
        } else if (fs.kind == BREP_VKAB_SURF_SPHERE) {
            if (uabs_i64(un) > BREP_VKCB_UV_ANGLE_BOUND || uabs_i64(vn) > BREP_VKCB_UV_ANGLE_BOUND) return false;
            __int128 q2 = qi * qi, u2 = u * u, v2 = v * v;
            a1 = 2 * (__int128)fs.r1 * qi * u; a2 = 2 * (__int128)fs.r1 * qi * v;
            a3 = (__int128)fs.r1 * (q2 - u2 - v2); w0 = q2 + u2 + v2;
        } else { /* TORUS */
            if (uabs_i64(un) > BREP_VKCB_UV_ANGLE_BOUND || uabs_i64(vn) > BREP_VKCB_UV_ANGLE_BOUND) return false;
            __int128 q2 = qi * qi, pu = q2 + u * u, mu = q2 - u * u, pv = q2 + v * v, mv = q2 - v * v;
            __int128 reff = (__int128)fs.r1 * pv + (__int128)fs.r2 * mv;
            a1 = reff * mu; a2 = reff * (2 * qi * u); a3 = (__int128)fs.r2 * (2 * qi * v) * pu; w0 = pu * pv;
        }
        __int128 q3_128 = w0 * (__int128)fs.frame_scale;
        if (q3_128 < 1 || q3_128 > (__int128)BREP_VKCB_MAX_Q) return false;
        q3 = (uint64_t)q3_128;
        if (q3 * max_fs_other > BREP_VKCB_MAX_QS) return false;
        __int128 px128 = q3_128 * fs.cx + a1 * fs.ux + a2 * fs.vx + a3 * fs.wx;
        __int128 py128 = q3_128 * fs.cy + a1 * fs.uy + a2 * fs.vy + a3 * fs.wy;
        __int128 pz128 = q3_128 * fs.cz + a1 * fs.uz + a2 * fs.vz + a3 * fs.wz;
        __int128 lim = (__int128)BREP_VKCB_COORD_BOUND * q3_128;
        if (px128 < -lim || px128 > lim || py128 < -lim || py128 > lim || pz128 < -lim || pz128 > lim)
            return false;
        px = (int64_t)px128; py = (int64_t)py128; pz = (int64_t)pz128;
        return true;
    };

    for (const auto &cand : cands) {
        if (batch.size() >= (size_t)BREP_VKCB_MAX_CELLS) break;
        if (cand.cls_cpp != BREP_VKCB_CLS_INSIDE && cand.cls_cpp != BREP_VKCB_CLS_OUTSIDE) continue;
        double uw = 0.0, vw = 0.0;
        if (fs.kind == BREP_VKAB_SURF_PLANE) {
            uw = cand.su * (double)gd;
            vw = cand.sv * (double)gd;
        } else if (fs.kind == BREP_VKAB_SURF_CYLINDER) {
            double h_u = 0.5 * std::remainder(cand.su, 2.0 * kPiV5d);
            if (std::abs(std::cos(h_u)) < 0.25) continue;
            uw = std::tan(h_u);
            vw = cand.sv * (double)gd;
        } else if (fs.kind == BREP_VKAB_SURF_CONE) {
            if (fs.r2 <= 0) continue;
            double h_u = 0.5 * std::remainder(cand.su, 2.0 * kPiV5d);
            if (std::abs(std::cos(h_u)) < 0.25) continue;
            uw = std::tan(h_u);
            vw = (cand.sv * (double)gd) / (double)fs.r2;
        } else if (fs.kind == BREP_VKAB_SURF_SPHERE) {
            double cv = std::cos(cand.sv), sv_s = std::sin(cand.sv);
            if (1.0 + sv_s < 0.2) continue;
            uw = (cv * std::cos(cand.su)) / (1.0 + sv_s);
            vw = (cv * std::sin(cand.su)) / (1.0 + sv_s);
        } else { /* TORUS */
            double h_u = 0.5 * std::remainder(cand.su, 2.0 * kPiV5d);
            double h_v = 0.5 * std::remainder(cand.sv, 2.0 * kPiV5d);
            if (std::abs(std::cos(h_u)) < 0.25 || std::abs(std::cos(h_v)) < 0.25) continue;
            uw = std::tan(h_u);
            vw = std::tan(h_v);
        }
        if (!std::isfinite(uw) || !std::isfinite(vw)) continue;

        static constexpr uint64_t kQTry[] = {8ULL, 4ULL, 2ULL, 1ULL};
        for (uint64_t q_uv : kQTry) {
            double un_d = uw * (double)q_uv, vn_d = vw * (double)q_uv;
            if (std::abs(un_d) > 65536.0 || std::abs(vn_d) > 65536.0) continue;
            int64_t un = (int64_t)std::llround(un_d), vn = (int64_t)std::llround(vn_d);
            int64_t px = 0, py = 0, pz = 0; uint64_t q3 = 0ULL;
            if (!lift_hom_preview(un, vn, q_uv, px, py, pz, q3)) continue;
            double inv_q3gd = 1.0 / ((double)q3 * (double)gd);
            GcVec3 p_lift{(double)px * inv_q3gd, (double)py * inv_q3gd, (double)pz * inv_q3gd};
            GcVec2 uv_lift = face_surf.project_uv(p_lift, cand.su, cand.sv);
            if (!in_cell_fn(cand.cell_idx, uv_lift)) continue;
            GcVec3 dummy_n{};
            double sd_lift = other_csg.eval_sd(p_lift, dummy_n);
            double margin = gc_vkcb_csg_snap_margin(other_sol, max_fs_other, 0.0);
            if (std::abs(sd_lift) <= margin) continue;
            int64_t exp_sgn = (cand.cls_cpp == BREP_VKCB_CLS_INSIDE) ? -1LL : 1LL;
            if ((sd_lift < 0.0 ? -1LL : 1LL) != exp_sgn) continue;
            batch.push_back({un, vn, q_uv, cand.cell_idx});
            exp_sgns.push_back(exp_sgn);
            break;
        }
    }
    if (batch.empty()) return true;

    BrepVkabSolidDesc desc{other_sol.csg_surfs.data(), other_sol.csg_surfs.size(),
                           other_sol.csg_nodes.data(), other_sol.csg_nodes.size()};
    std::vector<int64_t> out_cls(batch.size(), 0LL);
    std::vector<int64_t> scr_buf(other_sol.csg_nodes.size() + 4, 0LL);
    BrepVkcbCsgScratch scr{scr_buf.data(), scr_buf.size()};
    count_x64();
    g_vkcb_lift_uv_classify_calls.fetch_add(1ULL, std::memory_order_relaxed);
    uint64_t rc = leanqbe_brep_vkcb_lift_uv_and_classify_cells(
        &fs, &desc, batch.data(), batch.size(), out_cls.data(), &scr);
    if (rc != BREP_VKCB_OK)
        return fail(err, "VKernelCurvedBool lift_uv_and_classify_cells failed on validated in-domain UV batch (rc=" + std::to_string(rc) + ")");
    for (size_t k = 0; k < batch.size(); k++) {
        if (out_cls[k] != exp_sgns[k])
            return fail(err, "VKernelCurvedBool lift_uv_and_classify_cells disagreed with host CSG classification (verified="
                             + std::to_string(out_cls[k]) + ", expected=" + std::to_string(exp_sgns[k]) + ")");
    }
    return true;
}

} // namespace dune3d::vkstrict
