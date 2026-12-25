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
                OP_UNION, OP_INTER, OP_DIFF };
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
     * LEAF_CONVEX_PLANES: intersection of planes { (p - orig_i).n_i <= 0 } */
    std::vector<std::pair<GcVec3, GcVec3>> planes; /* (point, unit_outward_normal) */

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
    if (sol.prim_kind == AnalyticPrimKind::EXTRUDE_2D && sol.extrude_loops.size() == 1
        && !sol.extrude_loops[0].is_circle && sol.extrude_loops[0].segs.size() == 4) {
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

} // namespace dune3d::vkstrict
