/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE.
 *
 * Strict Verified-Only Multi-CAD B-Rep Suite Runner (`-DBREP_STRICT_VERIFIED_ONLY`)
 * Links EXCLUSIVELY against `libvbrep.a` (`20` kernel-verified SysV x86-64 `.o` images,
 * `281` `leanqbe_brep_*` symbols; ZERO OpenCASCADE, ZERO unverified C11 B-Rep!).
 *
 * Reads declarative test ops on stdin (generated from upstream CAD test suites:
 * OCCT, build123d, CadQuery, OpenSCAD, JSCAD, Manifold, Truck, FreeCAD), executes
 * every test through our verified engine, and writes one JSON result line per test.
 */
#include "verified_brep/vkernel_strict_host.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace dune3d::vkstrict;

namespace {

struct Vec3 {
    double x, y, z;
};

Vec3 v_add(Vec3 a, Vec3 b) { return {a.x + b.x, a.y + b.y, a.z + b.z}; }
Vec3 v_sub(Vec3 a, Vec3 b) { return {a.x - b.x, a.y - b.y, a.z - b.z}; }
Vec3 v_scale(Vec3 a, double s) { return {a.x * s, a.y * s, a.z * s}; }
double v_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
Vec3 v_cross(Vec3 a, Vec3 b) {
    return {a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x};
}
double v_len(Vec3 a) { return std::sqrt(v_dot(a, a)); }
Vec3 v_norm(Vec3 a) {
    double l = v_len(a);
    return (l > 1e-15) ? v_scale(a, 1.0 / l) : Vec3{0, 0, 0};
}

Vec3 rot_pt(Vec3 p, Vec3 orig, Vec3 ax, double deg) {
    Vec3 k = v_norm(ax);
    double rad = deg * (kPiV5d / 180.0);
    double c = std::cos(rad), s = std::sin(rad);
    Vec3 v = v_sub(p, orig);
    Vec3 kxv = v_cross(k, v);
    double kv = v_dot(k, v);
    Vec3 r = {
        v.x * c + kxv.x * s + k.x * kv * (1.0 - c),
        v.y * c + kxv.y * s + k.y * kv * (1.0 - c),
        v.z * c + kxv.z * s + k.z * kv * (1.0 - c),
    };
    return v_add(r, orig);
}

Vec3 rot_dir(Vec3 v, Vec3 ax, double deg) {
    return rot_pt(v, {0, 0, 0}, ax, deg);
}

Vec3 mirror_pt(Vec3 p, Vec3 orig, Vec3 n) {
    Vec3 nu = v_norm(n);
    double d = v_dot(v_sub(p, orig), nu);
    return v_sub(p, v_scale(nu, 2.0 * d));
}

Vec3 mirror_dir(Vec3 v, Vec3 n) {
    Vec3 nu = v_norm(n);
    return v_sub(v, v_scale(nu, 2.0 * v_dot(v, nu)));
}

/* Compute verified 3D surface area of a StrictShell using verified `earclip_face_2d`. */
double shell_surface_area(const StrictShell &sh) {
    if (!sh.valid()) return 0.0;
    double total = 0.0;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        uint64_t sid = sh.faces[f].surf_id;
        if (sid >= sh.hdr.n_surfs || sh.surfs[sid].kind != VKPOLY_SURF_PLANE) continue;
        int64_t pa = sh.surfs[sid].p0, pb = sh.surfs[sid].p1, pc = sh.surfs[sid].p2;
        uint64_t flp = sh.faces[f].first_loop;
        uint64_t nlp = sh.faces[f].n_loops;
        if (nlp == 1ULL && sh.loops[flp].n_hes >= 3ULL) {
            /* Single-loop planar face: exact 3D Newell cross-product vector magnitude / 2! */
            double nx = 0.0, ny = 0.0, nz = 0.0;
            uint64_t cur = sh.loops[flp].first_he;
            double ax, ay, az;
            vert_to_double(sh, sh.hes[cur].v0, ax, ay, az);
            for (uint64_t hk = 0; hk < sh.loops[flp].n_hes; hk++, cur = sh.hes[cur].next) {
                double x0, y0, z0, x1, y1, z1;
                vert_to_double(sh, sh.hes[cur].v0, x0, y0, z0);
                vert_to_double(sh, sh.hes[cur].v1, x1, y1, z1);
                double ux = x0 - ax, uy = y0 - ay, uz = z0 - az;
                double vx = x1 - ax, vy = y1 - ay, vz = z1 - az;
                nx += uy * vz - uz * vy;
                ny += uz * vx - ux * vz;
                nz += ux * vy - uy * vx;
            }
            total += 0.5 * std::sqrt(nx * nx + ny * ny + nz * nz);
        } else {
            /* Multi-loop face (with holes!): signed sum of loop areas projected onto unit face normal! */
            double nlen = std::sqrt((double)pa * pa + (double)pb * pb + (double)pc * pc);
            if (nlen < 1e-15) continue;
            double unx = (double)pa / nlen, uny = (double)pb / nlen, unz = (double)pc / nlen;
            double signed_a = 0.0;
            for (uint64_t lk = 0; lk < nlp; lk++) {
                const VkPolyLoop &lp = sh.loops[flp + lk];
                if (lp.n_hes < 3ULL) continue;
                uint64_t cur = lp.first_he;
                double ax, ay, az;
                vert_to_double(sh, sh.hes[cur].v0, ax, ay, az);
                double nx = 0.0, ny = 0.0, nz = 0.0;
                for (uint64_t hk = 0; hk < lp.n_hes; hk++, cur = sh.hes[cur].next) {
                    double x0, y0, z0, x1, y1, z1;
                    vert_to_double(sh, sh.hes[cur].v0, x0, y0, z0);
                    vert_to_double(sh, sh.hes[cur].v1, x1, y1, z1);
                    double ux = x0 - ax, uy = y0 - ay, uz = z0 - az;
                    double vx = x1 - ax, vy = y1 - ay, vz = z1 - az;
                    nx += uy * vz - uz * vy;
                    ny += uz * vx - ux * vz;
                    nz += ux * vy - uy * vx;
                }
                signed_a += 0.5 * (nx * unx + ny * uny + nz * unz);
            }
            total += std::abs(signed_a);
        }
    }
    return total;
}

void shell_bbox(const StrictShell &sh, double bb[6]) {
    bb[0] = bb[1] = bb[2] = 1e30;
    bb[3] = bb[4] = bb[5] = -1e30;
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        double x, y, z;
        vert_to_double(sh, i, x, y, z);
        bb[0] = std::min(bb[0], x); bb[3] = std::max(bb[3], x);
        bb[1] = std::min(bb[1], y); bb[4] = std::max(bb[4], y);
        bb[2] = std::min(bb[2], z); bb[5] = std::max(bb[5], z);
    }
}

/* Lazy geometric primitive representation so chained pre-boolean transforms (ttranslate + trotate)
 * compose at full precision before materializing into a verified `StrictShell` / `StrictAnalyticSolid`. */
struct PolyPlan {
    bool materialized = false;
    bool is_empty = false;
    StrictShell sh;

    /* Unmaterialized prism/box: base planar polygon `base` extruded by `ext` */
    bool is_prism = false;
    std::vector<Vec3> base;
    Vec3 ext{0, 0, 0};
};

struct AnalyticPlan {
    bool materialized = false;
    bool is_empty = false;
    StrictAnalyticSolid sol;

    enum Kind { NONE, BOX, CYL, SPHERE, CONE, TORUS } kind = NONE;
    Vec3 orig{0, 0, 0}, ux{1, 0, 0}, vy{0, 1, 0}, wz{0, 0, 1};
    double p0 = 0, p1 = 0, p2 = 0; /* BOX: dx,dy,dz; CYL: r,h; SPH: r; CONE: r1,r2,h; TOR: rmaj,rmin */
};

/* Helper: quantize a normal vector to integer (a, b, c) with max |comp| <= norm_scale and exact GCD reduction. */
void quantize_normal(Vec3 n, int64_t norm_scale, int64_t &a, int64_t &b, int64_t &c) {
    Vec3 nu = v_norm(n);
    /* Snap nearly axis-aligned normals exactly! */
    if (std::abs(nu.x) > 1.0 - 1e-9 && std::abs(nu.y) < 1e-9 && std::abs(nu.z) < 1e-9) {
        a = (nu.x > 0) ? 1 : -1; b = 0; c = 0; return;
    }
    if (std::abs(nu.y) > 1.0 - 1e-9 && std::abs(nu.x) < 1e-9 && std::abs(nu.z) < 1e-9) {
        a = 0; b = (nu.y > 0) ? 1 : -1; c = 0; return;
    }
    if (std::abs(nu.z) > 1.0 - 1e-9 && std::abs(nu.x) < 1e-9 && std::abs(nu.y) < 1e-9) {
        a = 0; b = 0; c = (nu.z > 0) ? 1 : -1; return;
    }
    double m = std::max({std::abs(nu.x), std::abs(nu.y), std::abs(nu.z)});
    double s = (double)norm_scale / m;
    a = (int64_t)std::llround(nu.x * s);
    b = (int64_t)std::llround(nu.y * s);
    c = (int64_t)std::llround(nu.z * s);
    uint64_t g = gcd_u64(gcd_u64(uabs_i64(a), uabs_i64(b)), uabs_i64(c));
    if (g > 1ULL) { a /= (int64_t)g; b /= (int64_t)g; c /= (int64_t)g; }
}

/* Check if a 2D polygon is strictly convex (same turn sign at all vertices). */
bool poly2d_is_convex(const std::vector<std::pair<double, double>> &pts) {
    size_t n = pts.size();
    if (n < 3) return false;
    int sign = 0;
    for (size_t i = 0; i < n; i++) {
        auto a = pts[i], b = pts[(i + 1) % n], c = pts[(i + 2) % n];
        double cr = (b.first - a.first) * (c.second - b.second) - (b.second - a.second) * (c.first - b.first);
        if (std::abs(cr) < 1e-11) continue;
        int s = (cr > 0) ? 1 : -1;
        if (sign == 0) sign = s;
        else if (sign != s) return false;
    }
    return sign != 0;
}

/* Choose a clean integer scale_den for a set of coordinates keeping all coords <= VKPOLY_COORD_BOUND / 4. */
int64_t pick_grid_sd(const std::vector<double> &vals, bool has_irrational_hint) {
    double max_abs = 1.0;
    for (double v : vals) max_abs = std::max(max_abs, std::abs(v));
    /* First try exact decimal denominators that represent all values to < 1e-7 */
    static const int64_t kExact[] = {1, 2, 4, 8, 10, 16, 20, 40, 50, 100, 200, 500, 1000, 2000, 4000};
    if (!has_irrational_hint) {
        for (int64_t sd : kExact) {
            if (max_abs * (double)sd > 60000.0) continue;
            bool ok = true;
            for (double v : vals) {
                if (std::abs(v * (double)sd - std::round(v * (double)sd)) > 1e-6) { ok = false; break; }
            }
            if (ok) return sd;
        }
    }
    /* General case (rotated angles / irrationals): highest clean power keeping max_abs * sd <= 24000 */
    static const int64_t kGen[] = {4000, 2000, 1000, 500, 200, 100, 50, 20, 10, 4, 2, 1};
    for (int64_t sd : kGen) {
        if (max_abs * (double)sd <= 24000.0) return sd;
    }
    return 1;
}

/* Materialize a `PolyPlan` into a verified `StrictShell` at grid `sd`. */
bool materialize_poly(PolyPlan &p, int64_t sd, std::string &err) {
    if (p.materialized) return true;
    if (p.is_empty) { p.materialized = true; return true; }
    if (!p.is_prism || p.base.size() < 3) return fail(err, "invalid poly plan");

    /* Compute plane normal of base polygon via Newell's method */
    Vec3 bn{0, 0, 0};
    for (size_t i = 0; i < p.base.size(); i++) {
        Vec3 a = p.base[i], b = p.base[(i + 1) % p.base.size()];
        bn.x += (a.y - b.y) * (a.z + b.z);
        bn.y += (a.z - b.z) * (a.x + b.x);
        bn.z += (a.x - b.x) * (a.y + b.y);
    }
    double bn_len = v_len(bn);
    if (bn_len < 1e-12) return fail(err, "degenerate prism base");
    Vec3 bnu = v_scale(bn, 1.0 / bn_len);
    double edot = v_dot(bnu, p.ext);
    if (std::abs(edot) < 1e-12) return fail(err, "extrude vector coplanar with base");
    /* Ensure base winding has normal aligned with +ext (CCW when looking down -ext) */
    std::vector<Vec3> base = p.base;
    if (edot < 0.0) {
        std::reverse(base.begin(), base.end());
        bnu = v_scale(bnu, -1.0);
    }

    /* Fast exact path 1: Z-aligned vertical extrusion (horizontal base at z=z0, ext=(0,0,dz))! */
    bool z_base = true;
    double z0_d = base[0].z;
    for (const auto &v : base) if (std::abs(v.z - z0_d) > 1e-7) z_base = false;
    bool z_ext = (std::abs(p.ext.x) < 1e-7 && std::abs(p.ext.y) < 1e-7 && std::abs(p.ext.z) > 1e-9);
    if (z_base && z_ext) {
        double z1_d = z0_d + p.ext.z;
        if (z1_d < z0_d) { std::swap(z0_d, z1_d); }
        /* Ensure 2D base is CCW in XY */
        double area2 = 0.0;
        for (size_t i = 0; i < base.size(); i++) {
            const auto &a = base[i], &b = base[(i + 1) % base.size()];
            area2 += a.x * b.y - b.x * a.y;
        }
        if (area2 < 0.0) std::reverse(base.begin(), base.end());
        int64_t z0 = (int64_t)std::llround(z0_d * sd);
        int64_t z1 = (int64_t)std::llround(z1_d * sd);
        if (z0 == z1) return fail(err, "degenerate quantized z range");
        std::vector<std::pair<int64_t, int64_t>> qpts;
        for (const auto &v : base) {
            int64_t qx = (int64_t)std::llround(v.x * sd);
            int64_t qy = (int64_t)std::llround(v.y * sd);
            if (!qpts.empty() && qpts.back().first == qx && qpts.back().second == qy) continue;
            qpts.push_back({qx, qy});
        }
        if (qpts.size() >= 2 && qpts.front() == qpts.back()) qpts.pop_back();
        if (qpts.size() < 3) return fail(err, "degenerate quantized 2d base");
        /* Drop collinear mid-vertices on quantized grid */
        std::vector<std::pair<int64_t, int64_t>> clean;
        for (size_t i = 0; i < qpts.size(); i++) {
            auto prev = qpts[(i + qpts.size() - 1) % qpts.size()];
            auto cur = qpts[i];
            auto next = qpts[(i + 1) % qpts.size()];
            __int128 cr = (__int128)(cur.first - prev.first) * (next.second - cur.second)
                        - (__int128)(cur.second - prev.second) * (next.first - cur.first);
            if (cr != 0) clean.push_back(cur);
        }
        if (clean.size() < 3) return fail(err, "collinear quantized base");
        std::vector<BrepProfSeg> segs;
        for (size_t i = 0; i < clean.size(); i++) {
            auto a = clean[i], b = clean[(i + 1) % clean.size()];
            segs.push_back({BREP_PPROD_SEG_LINE, a.first, a.second, b.first, b.second, 0, 0, (uint64_t)(i + 1)});
        }
        std::vector<BrepProfLoop> lps = {{0ULL, segs.size(), 0ULL, 1ULL}};
        if (!produce_extrude(lps, segs, z0, z1, sd, 10ULL, 11ULL, p.sh, err)) return false;
        p.materialized = true;
        return true;
    }

    /* Fast exact path 2: X-aligned or Y-aligned straight extrusion (extrude in XY, then exact axis-swap XformProd)! */
    bool x_base = true, y_base = true;
    double x0_d = base[0].x, y0_d = base[0].y;
    for (const auto &v : base) {
        if (std::abs(v.x - x0_d) > 1e-7) x_base = false;
        if (std::abs(v.y - y0_d) > 1e-7) y_base = false;
    }
    bool x_ext = (std::abs(p.ext.y) < 1e-7 && std::abs(p.ext.z) < 1e-7 && std::abs(p.ext.x) > 1e-9);
    bool y_ext = (std::abs(p.ext.x) < 1e-7 && std::abs(p.ext.z) < 1e-7 && std::abs(p.ext.y) > 1e-9);
    if ((x_base && x_ext) || (y_base && y_ext)) {
        /* Map world -> local XY+Z with exact det=+1 axis permutation, extrude, then apply inverse BrepXformMat3! */
        PolyPlan loc;
        loc.is_prism = true;
        BrepXformMat3 inv_mat{};
        if (x_base && x_ext) {
            /* local (u, v, w) = (y, z, x) -> world (x, y, z) = (w, u, v): det = +1! */
            for (const auto &v : base) loc.base.push_back({v.y, v.z, v.x});
            loc.ext = {0, 0, p.ext.x};
            inv_mat = {{0, 0, 1,  1, 0, 0,  0, 1, 0}, 1, 0, 0, 0, 1, 0, 0};
        } else {
            /* local (u, v, w) = (z, x, y) -> world (x, y, z) = (v, w, u): det = +1! */
            for (const auto &v : base) loc.base.push_back({v.z, v.x, v.y});
            loc.ext = {0, 0, p.ext.y};
            inv_mat = {{0, 1, 0,  0, 0, 1,  1, 0, 0}, 1, 0, 0, 0, 1, 0, 0};
        }
        if (!materialize_poly(loc, sd, err)) return false;
        if (!apply_xform_mat(loc.sh, inv_mat, p.sh, err)) return false;
        p.materialized = true;
        return true;
    }

    /* General path 3: Arbitrary 3D-rotated / oblique convex prism via verified `materialize_hspaces`! */
    /* Project base onto its 2D plane to verify convexity */
    Vec3 u_ax = v_norm(v_sub(base[1], base[0]));
    Vec3 v_ax = v_cross(bnu, u_ax);
    std::vector<std::pair<double, double>> b2;
    for (const auto &pt : base) {
        Vec3 d = v_sub(pt, base[0]);
        b2.push_back({v_dot(d, u_ax), v_dot(d, v_ax)});
    }
    if (!poly2d_is_convex(b2)) return fail(err, "non-convex oblique 3D prism unsupported");

    /* Build exact outward halfspaces: a*x + b*y + c*z + d <= 0 in grid units (x_g = x * sd) */
    Vec3 cen{0, 0, 0};
    for (const auto &pt : base) cen = v_add(cen, v_add(pt, v_scale(p.ext, 0.5)));
    cen = v_scale(cen, 1.0 / (double)base.size());

    std::vector<BrepMinkPlane> hspaces;
    auto add_plane = [&](Vec3 pt, Vec3 n_raw, uint64_t tag) {
        Vec3 nu = v_norm(n_raw);
        if (v_dot(v_sub(cen, pt), nu) > 0.0) nu = v_scale(nu, -1.0); /* ensure outward! */
        int64_t a = 0, b = 0, c = 0;
        quantize_normal(nu, 512, a, b, c);
        /* Plane equation in grid coordinates: a*x_g + b*y_g + c*z_g + d <= 0 */
        double dg = -((double)a * pt.x + (double)b * pt.y + (double)c * pt.z) * (double)sd;
        int64_t d = (int64_t)std::llround(dg);
        gcd_reduce4(a, b, c, d);
        (void)tag;
        hspaces.push_back({a, b, c, d});
    };
    /* Bottom & top caps */
    add_plane(base[0], v_scale(bnu, -1.0), 10ULL);
    add_plane(v_add(base[0], p.ext), bnu, 11ULL);
    /* Side walls */
    for (size_t i = 0; i < base.size(); i++) {
        Vec3 p0 = base[i], p1 = base[(i + 1) % base.size()];
        Vec3 edge = v_sub(p1, p0);
        Vec3 sn = v_cross(edge, p.ext);
        if (v_len(sn) < 1e-12) continue;
        add_plane(p0, sn, (uint64_t)(20 + i));
    }
    if (!materialize_hspaces(hspaces, sd, p.sh, err)) return false;
    p.materialized = true;
    return true;
}

bool materialize_analytic(AnalyticPlan &ap, std::string &err) {
    if (ap.materialized) return true;
    if (ap.is_empty) { ap.materialized = true; return true; }
    double o[3] = {ap.orig.x, ap.orig.y, ap.orig.z};
    double u[3] = {ap.ux.x, ap.ux.y, ap.ux.z};
    double v[3] = {ap.vy.x, ap.vy.y, ap.vy.z};
    double w[3] = {ap.wz.x, ap.wz.y, ap.wz.z};
    if (ap.kind == AnalyticPlan::BOX) {
        /* Must be axis-aligned for StrictAnalyticSolid::BOX */
        if (std::abs(ap.ux.x - 1.0) > 1e-6 || std::abs(ap.vy.y - 1.0) > 1e-6 || std::abs(ap.wz.z - 1.0) > 1e-6) {
            /* Try general analytic_extrude of rotated rectangle in local frame! */
            AnalyticLoop2D rect{};
            rect.is_circle = false; rect.is_hole = false;
            double dx = ap.p0, dy = ap.p1, dz = ap.p2;
            rect.segs = {
                {false, 0, 0, dx, 0, 0, 0, 0, true},
                {false, dx, 0, dx, dy, 0, 0, 0, true},
                {false, dx, dy, 0, dy, 0, 0, 0, true},
                {false, 0, dy, 0, 0, 0, 0, 0, true},
            };
            if (!produce_analytic_extrude({rect}, o, u, v, w, 0.0, dz, ap.sol, err)) return false;
            ap.materialized = true;
            return true;
        }
        int64_t sd = pick_grid_sd({o[0], o[1], o[2], o[0] + ap.p0, o[1] + ap.p1, o[2] + ap.p2}, false);
        StrictShell bsh;
        int64_t x0 = (int64_t)std::llround(o[0] * sd), x1 = (int64_t)std::llround((o[0] + ap.p0) * sd);
        int64_t y0 = (int64_t)std::llround(o[1] * sd), y1 = (int64_t)std::llround((o[1] + ap.p1) * sd);
        int64_t z0 = (int64_t)std::llround(o[2] * sd), z1 = (int64_t)std::llround((o[2] + ap.p2) * sd);
        std::vector<BrepProfSeg> segs = {
            {BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL},
            {BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL},
            {BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL},
        };
        std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}};
        if (!produce_extrude(lps, segs, z0, z1, sd, 10ULL, 11ULL, bsh, err)) return false;
        if (!promote_box_shell_to_analytic(bsh, ap.sol, err)) return false;
        ap.materialized = true;
        return true;
    }
    if (ap.kind == AnalyticPlan::CYL) {
        AnalyticLoop2D c{true, false, 0.0, 0.0, ap.p0, {}};
        if (!produce_analytic_extrude({c}, o, u, v, w, 0.0, ap.p1, ap.sol, err)) return false;
        ap.materialized = true;
        return true;
    }
    if (ap.kind == AnalyticPlan::SPHERE) {
        double r = ap.p0;
        AnalyticLoop2D semi{};
        semi.segs = {{true, 0, -r, 0, r, 0, 0, r, true}, {false, 0, r, 0, -r, 0, 0, 0, true}};
        if (!produce_analytic_revolve(semi, o, u, v, w, 360.0, true, ap.sol, err)) return false;
        ap.materialized = true;
        return true;
    }
    if (ap.kind == AnalyticPlan::CONE) {
        double r1 = ap.p0, r2 = ap.p1, h = ap.p2;
        AnalyticLoop2D lp{};
        if (r1 > 1e-9 && r2 > 1e-9) {
            lp.segs = {
                {false, 0, 0, r1, 0, 0, 0, 0, true},
                {false, r1, 0, r2, h, 0, 0, 0, true},
                {false, r2, h, 0, h, 0, 0, 0, true},
                {false, 0, h, 0, 0, 0, 0, 0, true},
            };
        } else if (r1 > 1e-9) {
            lp.segs = {
                {false, 0, 0, r1, 0, 0, 0, 0, true},
                {false, r1, 0, 0, h, 0, 0, 0, true},
                {false, 0, h, 0, 0, 0, 0, 0, true},
            };
        } else {
            lp.segs = {
                {false, 0, 0, r2, h, 0, 0, 0, true},
                {false, r2, h, 0, h, 0, 0, 0, true},
                {false, 0, h, 0, 0, 0, 0, 0, true},
            };
        }
        if (!produce_analytic_revolve(lp, o, u, v, w, 360.0, true, ap.sol, err)) return false;
        ap.materialized = true;
        return true;
    }
    if (ap.kind == AnalyticPlan::TORUS) {
        AnalyticLoop2D tor{true, false, ap.p0, 0.0, ap.p1, {}};
        if (!produce_analytic_revolve(tor, o, u, v, w, 360.0, true, ap.sol, err)) return false;
        ap.materialized = true;
        return true;
    }
    return fail(err, "unknown analytic kind");
}

struct OpLine {
    std::string raw;
    std::vector<std::string> toks;
};

std::string json_escape(const std::string &s) {
    std::string out;
    for (char c : s) {
        if (c == '"' || c == '\\') { out.push_back('\\'); out.push_back(c); }
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else out.push_back(c);
    }
    return out;
}

void run_poly_test(const std::string &id, const std::string &res_var, const std::vector<OpLine> &ops,
                   const fs::path &step_dir, int test_idx) {
    auto t_start = std::chrono::steady_clock::now();
    uint64_t calls_before = total_x64_calls();
    std::string err;
    std::map<std::string, PolyPlan> env;

    /* Collect all numeric literals to pick a shared high-precision scale_den across the test */
    std::vector<double> all_coords;
    bool has_non90_rot = false;
    for (const auto &op : ops) {
        const auto &t = op.toks;
        if (t[0] == "box") {
            double x = std::stod(t[2]), y = std::stod(t[3]), z = std::stod(t[4]);
            double dx = std::stod(t[5]), dy = std::stod(t[6]), dz = std::stod(t[7]);
            all_coords.insert(all_coords.end(), {x, y, z, x + dx, y + dy, z + dz});
        } else if (t[0] == "prism") {
            size_t np = std::stoull(t[2]);
            double vx = std::stod(t[3 + 3 * np]), vy = std::stod(t[4 + 3 * np]), vz = std::stod(t[5 + 3 * np]);
            for (size_t i = 0; i < np; i++) {
                double px = std::stod(t[3 + 3 * i]), py = std::stod(t[4 + 3 * i]), pz = std::stod(t[5 + 3 * i]);
                all_coords.insert(all_coords.end(), {px, py, pz, px + vx, py + vy, pz + vz});
            }
        } else if (t[0] == "translate") {
            all_coords.insert(all_coords.end(), {std::stod(t[3]), std::stod(t[4]), std::stod(t[5])});
        } else if (t[0] == "rotate") {
            double deg = std::stod(t[9]);
            double m = std::fmod(std::abs(deg), 90.0);
            if (m > 1e-6 && std::abs(m - 90.0) > 1e-6) has_non90_rot = true;
            all_coords.insert(all_coords.end(), {std::stod(t[3]), std::stod(t[4]), std::stod(t[5])});
        }
    }
    int64_t sd = pick_grid_sd(all_coords, has_non90_rot);

    bool ok = true;
    for (const auto &op : ops) {
        const auto &t = op.toks;
        const std::string &cmd = t[0];
        if (cmd == "box") {
            double x = std::stod(t[2]), y = std::stod(t[3]), z = std::stod(t[4]);
            double dx = std::stod(t[5]), dy = std::stod(t[6]), dz = std::stod(t[7]);
            PolyPlan p;
            p.is_prism = true;
            p.base = {{x, y, z}, {x + dx, y, z}, {x + dx, y + dy, z}, {x, y + dy, z}};
            p.ext = {0, 0, dz};
            env[t[1]] = std::move(p);
        } else if (cmd == "prism") {
            size_t np = std::stoull(t[2]);
            PolyPlan p;
            p.is_prism = true;
            for (size_t i = 0; i < np; i++) {
                p.base.push_back({std::stod(t[3 + 3 * i]), std::stod(t[4 + 3 * i]), std::stod(t[5 + 3 * i])});
            }
            p.ext = {std::stod(t[3 + 3 * np]), std::stod(t[4 + 3 * np]), std::stod(t[5 + 3 * np])};
            env[t[1]] = std::move(p);
        } else if (cmd == "translate") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing translate src"); break; }
            double dx = std::stod(t[3]), dy = std::stod(t[4]), dz = std::stod(t[5]);
            PolyPlan p = it->second;
            if (!p.materialized && p.is_prism) {
                for (auto &v : p.base) v = v_add(v, {dx, dy, dz});
            } else if (!p.is_empty) {
                int64_t sh_sd = p.sh.hdr.scale_den;
                int64_t tx = (int64_t)std::llround(dx * sh_sd);
                int64_t ty = (int64_t)std::llround(dy * sh_sd);
                int64_t tz = (int64_t)std::llround(dz * sh_sd);
                BrepXformMat3 m{{1, 0, 0,  0, 1, 0,  0, 0, 1}, 1, tx, ty, tz, 1, 0, 0};
                StrictShell nxt;
                if (!apply_xform_mat(p.sh, m, nxt, err)) { ok = false; break; }
                p.sh = std::move(nxt);
            }
            env[t[1]] = std::move(p);
        } else if (cmd == "rotate") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing rotate src"); break; }
            Vec3 orig{std::stod(t[3]), std::stod(t[4]), std::stod(t[5])};
            Vec3 ax{std::stod(t[6]), std::stod(t[7]), std::stod(t[8])};
            double deg = std::stod(t[9]);
            PolyPlan p = it->second;
            if (!p.materialized && p.is_prism) {
                for (auto &v : p.base) v = rot_pt(v, orig, ax, deg);
                p.ext = rot_dir(p.ext, ax, deg);
            } else if (!p.is_empty) {
                /* Exact 90-deg axis rotations on materialized shell via XformProd */
                Vec3 au = v_norm(ax);
                int q = (int)std::llround(deg / 90.0);
                if (std::abs(deg - 90.0 * q) > 1e-6) { ok = fail(err, "post-bool non-90 rotate unsupported"); break; }
                q = ((q % 4) + 4) % 4;
                int64_t c = (q == 0) ? 1 : (q == 2 ? -1 : 0);
                int64_t s = (q == 1) ? 1 : (q == 3 ? -1 : 0);
                BrepXformMat3 m{{1,0,0, 0,1,0, 0,0,1}, 1, 0, 0, 0, 1, 0, 0};
                if (std::abs(au.z) > 1.0 - 1e-6) {
                    if (au.z < 0) s = -s;
                    m = {{c,-s,0, s,c,0, 0,0,1}, 1, 0, 0, 0, 1, 0, 0};
                } else if (std::abs(au.x) > 1.0 - 1e-6) {
                    if (au.x < 0) s = -s;
                    m = {{1,0,0, 0,c,-s, 0,s,c}, 1, 0, 0, 0, 1, 0, 0};
                } else if (std::abs(au.y) > 1.0 - 1e-6) {
                    if (au.y < 0) s = -s;
                    m = {{c,0,s, 0,1,0, -s,0,c}, 1, 0, 0, 0, 1, 0, 0};
                } else { ok = fail(err, "post-bool oblique rotate unsupported"); break; }
                StrictShell nxt;
                if (!apply_xform_mat(p.sh, m, nxt, err)) { ok = false; break; }
                p.sh = std::move(nxt);
            }
            env[t[1]] = std::move(p);
        } else if (cmd == "mirror") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing mirror src"); break; }
            Vec3 orig{std::stod(t[3]), std::stod(t[4]), std::stod(t[5])};
            Vec3 n{std::stod(t[6]), std::stod(t[7]), std::stod(t[8])};
            PolyPlan p = it->second;
            if (!p.materialized && p.is_prism) {
                for (auto &v : p.base) v = mirror_pt(v, orig, n);
                p.ext = mirror_dir(p.ext, n);
            } else if (!p.is_empty) {
                Vec3 nu = v_norm(n);
                BrepXformMat3 m{{1,0,0, 0,1,0, 0,0,1}, 1, 0, 0, 0, -1, 0, 0};
                if (std::abs(nu.x) > 1.0 - 1e-6) m.m[0] = -1;
                else if (std::abs(nu.y) > 1.0 - 1e-6) m.m[4] = -1;
                else if (std::abs(nu.z) > 1.0 - 1e-6) m.m[8] = -1;
                else { ok = fail(err, "post-bool oblique mirror unsupported"); break; }
                StrictShell nxt;
                if (!apply_xform_mat(p.sh, m, nxt, err)) { ok = false; break; }
                p.sh = std::move(nxt);
            }
            env[t[1]] = std::move(p);
        } else if (cmd == "scale") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing scale src"); break; }
            double sx = std::stod(t[3]), sy = std::stod(t[4]), sz = std::stod(t[5]);
            if (!std::isfinite(sx) || !std::isfinite(sy) || !std::isfinite(sz)) {
                ok = fail(err, "non-finite scale factor");
                break;
            }
            PolyPlan p = it->second;
            if (std::abs(sx) < 1e-12 || std::abs(sy) < 1e-12 || std::abs(sz) < 1e-12) {
                p.is_empty = true;
                p.materialized = true;
            } else if (!p.materialized && p.is_prism) {
                for (auto &v : p.base) { v.x *= sx; v.y *= sy; v.z *= sz; }
                p.ext.x *= sx; p.ext.y *= sy; p.ext.z *= sz;
            } else if (!p.is_empty) {
                ok = fail(err, "post-bool scale unsupported");
                break;
            }
            env[t[1]] = std::move(p);
        } else if (cmd == "union" || cmd == "diff" || cmd == "inter") {
            auto ia = env.find(t[2]), ib = env.find(t[3]);
            if (ia == env.end() || ib == env.end()) { ok = fail(err, "missing bool operand"); break; }
            if (!materialize_poly(ia->second, sd, err)) { ok = false; break; }
            if (!materialize_poly(ib->second, sd, err)) { ok = false; break; }
            PolyPlan res;
            res.materialized = true;
            if (ia->second.is_empty || ib->second.is_empty) {
                if (cmd == "union") {
                    res = ia->second.is_empty ? ib->second : ia->second;
                } else if (cmd == "diff") {
                    if (ia->second.is_empty) res.is_empty = true;
                    else res = ia->second;
                } else {
                    res.is_empty = true;
                }
            } else {
                uint64_t bop = (cmd == "union") ? BREP_BSP3D_OP_UNION
                             : (cmd == "inter") ? BREP_BSP3D_OP_INTER : BREP_BSP3D_OP_DIFF;
                std::string berr;
                if (!boolean_op(ia->second.sh, ib->second.sh, bop, res.sh, berr)) {
                    if (berr == "Boolean produced empty solid" || berr == "Boolean intersection is empty") {
                        res.is_empty = true;
                    } else {
                        err = berr; ok = false; break;
                    }
                } else if (!res.sh.valid() || res.sh.hdr.n_faces == 0ULL) {
                    res.is_empty = true;
                }
            }
            env[t[1]] = std::move(res);
        } else {
            ok = fail(err, "unknown poly cmd: " + cmd);
            break;
        }
    }

    if (ok) {
        auto it = env.find(res_var);
        if (it == env.end()) ok = fail(err, "missing result var");
        else ok = materialize_poly(it->second, sd, err);
    }

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_start).count();
    uint64_t x64_calls = total_x64_calls() - calls_before;
    if (!ok) {
        std::cout << "{\"id\":\"" << json_escape(id) << "\",\"kind\":\"polyhedral\",\"ok\":false,\"ms\":"
                  << ms << ",\"x64_calls\":" << x64_calls << ",\"err\":\"" << json_escape(err) << "\"}\n";
        return;
    }

    const PolyPlan &res = env[res_var];
    if (res.is_empty) {
        std::cout << "{\"id\":\"" << json_escape(id)
                  << "\",\"kind\":\"polyhedral\",\"ok\":true,\"empty\":true,\"watertight\":true,\"ms\":"
                  << ms << ",\"volume\":0.0,\"area\":0.0,\"bbox\":[0,0,0,0,0,0],\"n_faces\":0,\"n_verts\":0,\"x64_calls\":"
                  << x64_calls << "}\n";
        return;
    }
    bool wt = check_shell_wf(res.sh);
    double vol = shell_signed_volume(res.sh);
    double area = shell_surface_area(res.sh);
    double bb[6];
    shell_bbox(res.sh, bb);
    std::string step_file;
    bool step_ok = false;
    if (!step_dir.empty()) {
        fs::path sp = step_dir / ("p_" + std::to_string(test_idx) + ".step");
        std::string serr;
        step_ok = export_step_file(res.sh, sp, BREP_STEP_FLAG_AP214, serr);
        if (step_ok) step_file = sp.string();
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_start).count();
    x64_calls = total_x64_calls() - calls_before;
    std::cout << std::setprecision(12)
              << "{\"id\":\"" << json_escape(id)
              << "\",\"kind\":\"polyhedral\",\"ok\":true,\"empty\":false,\"watertight\":"
              << (wt ? "true" : "false") << ",\"ms\":" << ms
              << ",\"volume\":" << vol << ",\"area\":" << area
              << ",\"bbox\":[" << bb[0] << "," << bb[1] << "," << bb[2] << ","
              << bb[3] << "," << bb[4] << "," << bb[5] << "]"
              << ",\"n_faces\":" << res.sh.hdr.n_faces << ",\"n_verts\":" << res.sh.hdr.n_verts
              << ",\"n_shells\":" << res.sh.hdr.n_shells
              << ",\"x64_calls\":" << x64_calls
              << ",\"step_ok\":" << (step_ok ? "true" : "false")
              << ",\"step_file\":\"" << json_escape(step_file) << "\"}\n";
}

void run_analytic_test(const std::string &id, const std::string &res_var, const std::vector<OpLine> &ops,
                       const fs::path &step_dir, int test_idx) {
    auto t_start = std::chrono::steady_clock::now();
    uint64_t calls_before = total_x64_calls();
    std::string err;
    std::map<std::string, AnalyticPlan> env;
    bool ok = true;

    for (const auto &op : ops) {
        const auto &t = op.toks;
        const std::string &cmd = t[0];
        if (cmd == "box") {
            AnalyticPlan ap;
            ap.kind = AnalyticPlan::BOX;
            ap.orig = {std::stod(t[2]), std::stod(t[3]), std::stod(t[4])};
            ap.p0 = std::stod(t[5]); ap.p1 = std::stod(t[6]); ap.p2 = std::stod(t[7]);
            env[t[1]] = std::move(ap);
        } else if (cmd == "cylinder") {
            AnalyticPlan ap;
            ap.kind = AnalyticPlan::CYL;
            ap.p0 = std::stod(t[2]); ap.p1 = std::stod(t[3]);
            ap.orig = {std::stod(t[4]), std::stod(t[5]), std::stod(t[6])};
            Vec3 ax = v_norm({std::stod(t[7]), std::stod(t[8]), std::stod(t[9])});
            if (v_len(ax) < 1e-12) ax = {0, 0, 1};
            ap.wz = ax;
            Vec3 ref = (std::abs(ax.x) < 0.9) ? Vec3{1, 0, 0} : Vec3{0, 1, 0};
            ap.vy = v_norm(v_cross(ap.wz, ref));
            ap.ux = v_cross(ap.vy, ap.wz);
            env[t[1]] = std::move(ap);
        } else if (cmd == "sphere") {
            AnalyticPlan ap;
            ap.kind = AnalyticPlan::SPHERE;
            ap.p0 = std::stod(t[2]);
            ap.orig = {std::stod(t[3]), std::stod(t[4]), std::stod(t[5])};
            env[t[1]] = std::move(ap);
        } else if (cmd == "cone") {
            AnalyticPlan ap;
            ap.kind = AnalyticPlan::CONE;
            ap.p0 = std::stod(t[2]); ap.p1 = std::stod(t[3]); ap.p2 = std::stod(t[4]);
            ap.orig = {std::stod(t[5]), std::stod(t[6]), std::stod(t[7])};
            env[t[1]] = std::move(ap);
        } else if (cmd == "torus") {
            AnalyticPlan ap;
            ap.kind = AnalyticPlan::TORUS;
            ap.p0 = std::stod(t[2]); ap.p1 = std::stod(t[3]);
            ap.orig = {std::stod(t[4]), std::stod(t[5]), std::stod(t[6])};
            env[t[1]] = std::move(ap);
        } else if (cmd == "prism") {
            size_t np = std::stoull(t[2]);
            PolyPlan pp;
            pp.is_prism = true;
            std::vector<double> coords;
            for (size_t i = 0; i < np; i++) {
                double px = std::stod(t[3 + 3 * i]), py = std::stod(t[4 + 3 * i]), pz = std::stod(t[5 + 3 * i]);
                pp.base.push_back({px, py, pz});
                coords.insert(coords.end(), {px, py, pz});
            }
            pp.ext = {std::stod(t[3 + 3 * np]), std::stod(t[4 + 3 * np]), std::stod(t[5 + 3 * np])};
            for (const auto &v : pp.base) {
                coords.insert(coords.end(), {v.x + pp.ext.x, v.y + pp.ext.y, v.z + pp.ext.z});
            }
            int64_t sd = pick_grid_sd(coords, false);
            if (!materialize_poly(pp, sd, err)) { ok = false; break; }
            AnalyticPlan ap;
            ap.materialized = true;
            if (pp.is_empty) {
                ap.is_empty = true;
            } else {
                if (!promote_poly_shell_to_analytic(pp.sh, ap.sol, err)) { ok = false; break; }
            }
            env[t[1]] = std::move(ap);
        } else if (cmd == "translate") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing analytic translate src"); break; }
            AnalyticPlan ap = it->second;
            double dx = std::stod(t[3]), dy = std::stod(t[4]), dz = std::stod(t[5]);
            if (ap.is_empty) {
                /* empty solid stays empty */
            } else if (ap.materialized) {
                StrictAnalyticSolid nxt;
                if (!translate_analytic_solid(ap.sol, dx, dy, dz, nxt, err)) { ok = false; break; }
                ap.sol = std::move(nxt);
            } else {
                ap.orig = v_add(ap.orig, {dx, dy, dz});
            }
            env[t[1]] = std::move(ap);
        } else if (cmd == "rotate") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing analytic rotate src"); break; }
            AnalyticPlan ap = it->second;
            Vec3 po{std::stod(t[3]), std::stod(t[4]), std::stod(t[5])};
            Vec3 ax{std::stod(t[6]), std::stod(t[7]), std::stod(t[8])};
            double deg = std::stod(t[9]);
            if (ap.is_empty) {
                /* empty solid stays empty */
            } else if (ap.materialized) {
                double po_a[3] = {po.x, po.y, po.z}, ax_a[3] = {ax.x, ax.y, ax.z};
                StrictAnalyticSolid nxt;
                if (!rotate_analytic_solid(ap.sol, po_a, ax_a, deg, nxt, err)) { ok = false; break; }
                ap.sol = std::move(nxt);
            } else {
                ap.orig = rot_pt(ap.orig, po, ax, deg);
                ap.ux = rot_dir(ap.ux, ax, deg);
                ap.vy = rot_dir(ap.vy, ax, deg);
                ap.wz = rot_dir(ap.wz, ax, deg);
            }
            env[t[1]] = std::move(ap);
        } else if (cmd == "mirror") {
            auto it = env.find(t[2]);
            if (it == env.end()) { ok = fail(err, "missing analytic mirror src"); break; }
            AnalyticPlan ap = it->second;
            Vec3 po{std::stod(t[3]), std::stod(t[4]), std::stod(t[5])};
            Vec3 n{std::stod(t[6]), std::stod(t[7]), std::stod(t[8])};
            if (!ap.is_empty) {
                if (!materialize_analytic(ap, err)) { ok = false; break; }
                double po_a[3] = {po.x, po.y, po.z}, n_a[3] = {n.x, n.y, n.z};
                StrictAnalyticSolid nxt;
                if (!mirror_analytic_solid(ap.sol, po_a, n_a, nxt, err)) { ok = false; break; }
                ap.sol = std::move(nxt);
            }
            env[t[1]] = std::move(ap);
        } else if (cmd == "union" || cmd == "diff" || cmd == "inter") {
            auto ia = env.find(t[2]), ib = env.find(t[3]);
            if (ia == env.end() || ib == env.end()) { ok = fail(err, "missing analytic bool operand"); break; }
            if (!materialize_analytic(ia->second, err)) { ok = false; break; }
            if (!materialize_analytic(ib->second, err)) { ok = false; break; }
            AnalyticPlan res;
            res.materialized = true;
            if (ia->second.is_empty || ib->second.is_empty) {
                if (cmd == "union") res = ia->second.is_empty ? ib->second : ia->second;
                else if (cmd == "diff") { if (ia->second.is_empty) res.is_empty = true; else res = ia->second; }
                else res.is_empty = true;
            } else {
                uint64_t bop = (cmd == "union") ? BREP_VKAB_OP_UNION
                             : (cmd == "inter") ? BREP_VKAB_OP_INTER : BREP_VKAB_OP_DIFF;
                std::string berr;
                if (!analytic_boolean_op(ia->second.sol, ib->second.sol, bop, res.sol, berr)) {
                    if (berr.find("is empty") != std::string::npos) {
                        res.is_empty = true;
                    } else {
                        err = berr; ok = false; break;
                    }
                } else if (res.sol.faces.empty() && res.sol.exact_volume <= 1e-12) {
                    res.is_empty = true;
                }
            }
            env[t[1]] = std::move(res);
        } else {
            ok = fail(err, "unsupported analytic cmd: " + cmd);
            break;
        }
    }

    if (ok) {
        auto it = env.find(res_var);
        if (it == env.end()) ok = fail(err, "missing analytic result var");
        else ok = materialize_analytic(it->second, err);
    }

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_start).count();
    uint64_t x64_calls = total_x64_calls() - calls_before;
    if (!ok) {
        std::cout << "{\"id\":\"" << json_escape(id) << "\",\"kind\":\"curved_analytic\",\"ok\":false,\"ms\":"
                  << ms << ",\"x64_calls\":" << x64_calls << ",\"err\":\"" << json_escape(err) << "\"}\n";
        return;
    }

    const AnalyticPlan &res = env[res_var];
    if (res.is_empty) {
        std::cout << "{\"id\":\"" << json_escape(id)
                  << "\",\"kind\":\"curved_analytic\",\"ok\":true,\"empty\":true,\"watertight\":true,\"ms\":"
                  << ms << ",\"volume\":0.0,\"bbox\":[0,0,0,0,0,0],\"n_faces\":0,\"x64_calls\":"
                  << x64_calls << "}\n";
        return;
    }
    std::string werr;
    bool wt = check_analytic_watertight(res.sol, werr);
    std::string step_file;
    bool step_ok = false;
    if (!step_dir.empty()) {
        fs::path sp = step_dir / ("a_" + std::to_string(test_idx) + ".step");
        std::string serr;
        step_ok = export_analytic_step_file(res.sol, sp, BREP_STEP_FLAG_AP214, serr);
        if (step_ok) step_file = sp.string();
    } else {
        std::vector<uint8_t> sb;
        std::string serr;
        step_ok = export_analytic_step_bytes(res.sol, BREP_STEP_FLAG_AP214, sb, serr);
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_start).count();
    x64_calls = total_x64_calls() - calls_before;
    std::cout << std::setprecision(12)
              << "{\"id\":\"" << json_escape(id)
              << "\",\"kind\":\"curved_analytic\",\"ok\":true,\"empty\":false,\"watertight\":"
              << (wt ? "true" : "false") << ",\"ms\":" << ms
              << ",\"volume\":" << res.sol.exact_volume
              << ",\"bbox\":[" << res.sol.bbox_min[0] << "," << res.sol.bbox_min[1] << "," << res.sol.bbox_min[2] << ","
              << res.sol.bbox_max[0] << "," << res.sol.bbox_max[1] << "," << res.sol.bbox_max[2] << "]"
              << ",\"n_faces\":" << res.sol.faces.size()
              << ",\"n_shells\":" << res.sol.shells.size()
              << ",\"x64_calls\":" << x64_calls
              << ",\"step_ok\":" << (step_ok ? "true" : "false")
              << ",\"step_file\":\"" << json_escape(step_file) << "\"}\n";
}

} // namespace

int main(int argc, char **argv) {
    fs::path step_dir;
    for (int i = 1; i + 1 < argc; i++) {
        if (std::string(argv[i]) == "--step-dir") step_dir = argv[i + 1];
    }
    if (!step_dir.empty()) fs::create_directories(step_dir);

    std::string line;
    int test_idx = 0;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string hdr, id, kind, res_var;
        size_t n_ops = 0;
        if (!(iss >> hdr >> id >> kind >> res_var >> n_ops) || hdr != "TEST") continue;
        std::vector<OpLine> ops;
        ops.reserve(n_ops);
        for (size_t i = 0; i < n_ops; i++) {
            std::string ol;
            if (!std::getline(std::cin, ol)) break;
            OpLine o;
            o.raw = ol;
            std::istringstream ois(ol);
            std::string tok;
            while (ois >> tok) o.toks.push_back(tok);
            ops.push_back(std::move(o));
        }
        if (kind == "polyhedral") run_poly_test(id, res_var, ops, step_dir, test_idx);
        else run_analytic_test(id, res_var, ops, step_dir, test_idx);
        test_idx++;
    }
    return 0;
}
