// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// R06 (SS-315): Common Exact Rational Helpers & Cubic-Bezier Lathe Booleans.


namespace {

static constexpr double kPi = 3.1415926535897932384626433832795;

// ============================================================================
// Common Exact Arithmetic, Field, Quadrature & Patch Helpers
// ============================================================================

static bool bigint_fits_u64(const BrepBigInt &bi, u64 *out) {
    if (bi.sign == 0 || bi.len == 0u) { *out = 0ULL; return true; }
    const u32 *ls = (bi.cap > 0u && bi.limbs) ? bi.limbs : bi.inline_limbs;
    if (bi.len == 1u) { *out = (u64)ls[0]; return true; }
    if (bi.len == 2u) { *out = ((u64)ls[1] << 32) | (u64)ls[0]; return true; }
    return false;
}

#ifdef BREP_LINK_VERIFIED_X64
static u64 u64_gcd_local(u64 a, u64 b) {
    while (b != 0ULL) { u64 t = a % b; a = b; b = t; }
    return a ? a : 1ULL;
}
#endif

static bool extract_rat_sqrt_radicand(const Rat &q, u64 *sf_out, u64 *mul_num, u64 *mul_den) {
    if (q.sign() < 0) return false;
    if (q.isZero()) { *sf_out = 1ULL; *mul_num = 0ULL; *mul_den = 1ULL; return true; }
    u64 num = 0ULL, den = 0ULL;
    if (!bigint_fits_u64(q.r.num, &num) || !bigint_fits_u64(q.r.den, &den) || den == 0ULL) return false;
    u64 sq_n = 1ULL, sq_d = 1ULL;
    u64 sf_n = brep_squarefree_part(num, &sq_n);
    u64 sf_d = brep_squarefree_part(den, &sq_d);
    if (sf_d != 0ULL && sf_n > UINT64_MAX / sf_d) return false;
    if (sq_d != 0ULL && sf_d > UINT64_MAX / sq_d) return false;
    *sf_out  = sf_n * sf_d;
    *mul_num = sq_n;
    *mul_den = sq_d * sf_d;
    return true;
}

static void reset_brep_biquad(RatBrep &brep, u64 s1, u64 s2) {
    if (brep.nf_inited) nf_clear_field(&brep.nf);
    brep.patches.clear();
    brep.gverts.clear();
    brep.gcurves.clear();
    brep.faces.clear();
    nf_init_biquad(&brep.nf, s1, s2);
    brep.nf_kind = brep.nf.kind;
    brep.nf_inited = true;
}

static Nf make_sqrt_rat_in_field(const BrepNumField *nf, const Rat &q) {
    u64 sf = 1ULL, mn = 0ULL, md = 1ULL;
    if (q.isZero()) return Nf(nf->deg, 0, 1);
    if (extract_rat_sqrt_radicand(q, &sf, &mn, &md) && md > 0ULL &&
        mn <= (u64)INT64_MAX && md <= (u64)INT64_MAX) {
        if (sf == 1ULL) {
            Rat val;
            br_set_i64(&val.r, (i64)mn, (i64)md);
            return Nf(nf->deg, val);
        }
        BrepNfElem rt;
        nfe_init(&rt, nf->deg);
        nfe_set_sqrt_d(&rt, nf, sf);
        if (!nfe_is_zero(&rt)) {
            Nf scale(nf->deg, (i64)mn, (i64)md);
            Nf root(rt);
            nfe_clear(&rt);
            return nf_mul(nf, scale, root);
        }
        nfe_clear(&rt);
    }
    Rat approx;
    br_set_double_exact(&approx.r, std::sqrt(q.toDouble()));
    return Nf(nf->deg, approx);
}

// 16-point Gauss-Legendre quadrature on [a, b]
static double gauss_legendre_16(const std::function<double(double)> &fn, double a, double b) {
    static const double x[8] = {
        0.095012509837637440185, 0.281603550779258913230,
        0.458016777657227386342, 0.617876244402643748447,
        0.755404408355003033895, 0.865631202387831743880,
        0.944575023073232576078, 0.989400934991649932596
    };
    static const double w[8] = {
        0.189450610455068496285, 0.182603415044923588867,
        0.169156519395002538189, 0.149595988816576732081,
        0.124628971255533872052, 0.095158511682492784810,
        0.062253523938647892863, 0.027152459411754094852
    };
    double mid = 0.5 * (a + b), half = 0.5 * (b - a), sum = 0.0;
    for (int i = 0; i < 8; i++) {
        sum += w[i] * (fn(mid - half * x[i]) + fn(mid + half * x[i]));
    }
    return half * sum;
}

static double integrate_01(const std::function<double(double)> &fn) {
    double total = 0.0;
    for (int s = 0; s < 4; s++) {
        total += gauss_legendre_16(fn, 0.25 * s, 0.25 * (s + 1));
    }
    return total;
}

static RatPatch make_planar_patch(const BrepNumField *nf,
                                  const Vec3Nf &orig,
                                  const Vec3Nf &e1,
                                  const Vec3Nf &e2,
                                  const Vec3Nf &axis) {
    RatPatch p;
    p.init(nf->deg, RatPatchKind::PLANAR);
    p.origin = orig;
    p.e1 = e1;
    p.e2 = e2;
    p.axis = axis;
    return p;
}

// Exact stereographic (1,1,2) deg-(2,3) surface of revolution patch for quadrant (e1, e2)
static RatPatch make_lathe_quad_patch(const BrepNumField *nf,
                                      const CubicMeridianProfile &prof,
                                      int e1x, int e1y, int e2x, int e2y) {
    u32 d = nf->deg;
    RatPatch p;
    p.init(d, RatPatchKind::BEZIER);
    p.deg_u = 2;
    p.deg_v = 3;
    p.is_rational = true;
    const i64 wu[3] = { 1, 1, 2 };
    for (int j = 0; j <= 3; j++) {
        Nf rj(d, prof.r[j]);
        Nf zj(d, prof.z[j]);
        Nf mx1 = nf_mul(nf, rj, Nf(d, e1x, 1));
        Nf my1 = nf_mul(nf, rj, Nf(d, e1y, 1));
        Nf mx2 = nf_mul(nf, rj, Nf(d, e2x, 1));
        Nf my2 = nf_mul(nf, rj, Nf(d, e2y, 1));
        p.ctrl[0][j] = Vec3Nf(mx1, my1, zj);
        p.ctrl[1][j] = Vec3Nf(nf_add(nf, mx1, mx2), nf_add(nf, my1, my2), zj);
        p.ctrl[2][j] = Vec3Nf(mx2, my2, zj);
        for (int i = 0; i <= 2; i++) p.w[i][j] = Rat(wu[i]);
    }
    return p;
}

// Exact stereographic (1,1,2) rational deg-(2,1) cylindrical patch:
// S(u,v) = C + R * (c(u)*e1 + s(u)*e2) + (z0 + v*(z1 - z0))*z_hat.
// Choosing clockwise (e1, e2) yields dS/du x dS/dv pointing radially INWARD (concave scallop = outward from solid!).
static RatPatch make_cyl_quad_patch(const BrepNumField *nf,
                                    const Rat &cx, const Rat &cy, const Rat &R,
                                    const Rat &z0, const Rat &z1,
                                    int e1x, int e1y, int e2x, int e2y) {
    u32 d = nf->deg;
    RatPatch p;
    p.init(d, RatPatchKind::BEZIER);
    p.deg_u = 2;
    p.deg_v = 1;
    p.is_rational = true;
    const i64 wu[3] = { 1, 1, 2 };
    Nf ncx(d, cx), ncy(d, cy), nR(d, R);
    Nf nz[2] = { Nf(d, z0), Nf(d, z1) };
    Nf vx1 = nf_mul(nf, nR, Nf(d, e1x, 1));
    Nf vy1 = nf_mul(nf, nR, Nf(d, e1y, 1));
    Nf vx2 = nf_mul(nf, nR, Nf(d, e2x, 1));
    Nf vy2 = nf_mul(nf, nR, Nf(d, e2y, 1));
    for (int j = 0; j <= 1; j++) {
        p.ctrl[0][j] = Vec3Nf(nf_add(nf, ncx, vx1), nf_add(nf, ncy, vy1), nz[j]);
        p.ctrl[1][j] = Vec3Nf(nf_add(nf, ncx, nf_add(nf, vx1, vx2)),
                              nf_add(nf, ncy, nf_add(nf, vy1, vy2)), nz[j]);
        p.ctrl[2][j] = Vec3Nf(nf_add(nf, ncx, vx2), nf_add(nf, ncy, vy2), nz[j]);
        for (int i = 0; i <= 2; i++) p.w[i][j] = Rat(wu[i]);
    }
    return p;
}

// Full 90-deg rational stereographic (1,1,2) horizontal circular arc at constant z
static RatCurve3D make_quad_arc_curve(const BrepNumField *nf,
                                      const Rat &cx, const Rat &cy, const Rat &R, const Rat &z,
                                      int e1x, int e1y, int e2x, int e2y) {
    u32 d = nf->deg;
    RatCurve3D crv;
    crv.init(d, 2);
    crv.is_rational = true;
    Nf ncx(d, cx), ncy(d, cy), nR(d, R), nz(d, z);
    Nf vx1 = nf_mul(nf, nR, Nf(d, e1x, 1));
    Nf vy1 = nf_mul(nf, nR, Nf(d, e1y, 1));
    Nf vx2 = nf_mul(nf, nR, Nf(d, e2x, 1));
    Nf vy2 = nf_mul(nf, nR, Nf(d, e2y, 1));
    crv.ctrl[0] = Vec3Nf(nf_add(nf, ncx, vx1), nf_add(nf, ncy, vy1), nz);
    crv.ctrl[1] = Vec3Nf(nf_add(nf, ncx, nf_add(nf, vx1, vx2)),
                         nf_add(nf, ncy, nf_add(nf, vy1, vy2)), nz);
    crv.ctrl[2] = Vec3Nf(nf_add(nf, ncx, vx2), nf_add(nf, ncy, vy2), nz);
    crv.w[0] = Rat(1); crv.w[1] = Rat(1); crv.w[2] = Rat(2);
    return crv;
}

// Exact rational quadratic circular sub-arc (< 180 deg) between exact endpoints Pa, Pb on circle (C, R)
static RatCurve3D make_sub_arc_curve(const BrepNumField *nf,
                                     const Vec3Nf &center, const Rat &R,
                                     const Vec3Nf &Pa, const Vec3Nf &Pb) {
    u32 d = nf->deg;
    RatCurve3D crv;
    crv.init(d, 2);
    crv.is_rational = true;
    Nf ax = nf_sub(nf, Pa.x, center.x), ay = nf_sub(nf, Pa.y, center.y);
    Nf bx = nf_sub(nf, Pb.x, center.x), by = nf_sub(nf, Pb.y, center.y);
    Nf nR(d, R);
    Nf r2 = nf_mul(nf, nR, nR);
    Nf dot = nf_add(nf, nf_mul(nf, ax, bx), nf_mul(nf, ay, by));
    Nf denom = nf_add(nf, r2, dot);
    Nf lam = nf_div(nf, r2, denom);
    Nf pmx = nf_add(nf, center.x, nf_mul(nf, lam, nf_add(nf, ax, bx)));
    Nf pmy = nf_add(nf, center.y, nf_mul(nf, lam, nf_add(nf, ay, by)));
    crv.ctrl[0] = Pa;
    crv.ctrl[1] = Vec3Nf(pmx, pmy, Pa.z);
    crv.ctrl[2] = Pb;
    double w1_dbl = std::sqrt(std::max(0.0, nf_to_dbl(nf, denom) / (2.0 * nf_to_dbl(nf, r2))));
    crv.w[0] = Rat(1);
    br_set_double_exact(&crv.w[1].r, w1_dbl);
    crv.w[2] = Rat(1);
    return crv;
}

static RatCurve3D make_meridian_curve(const BrepNumField *nf,
                                      const CubicMeridianProfile &prof,
                                      int ex, int ey) {
    u32 d = nf->deg;
    RatCurve3D crv;
    crv.init(d, 3);
    crv.is_rational = false;
    for (int j = 0; j <= 3; j++) {
        Nf rj(d, prof.r[j]), zj(d, prof.z[j]);
        crv.ctrl[j] = Vec3Nf(nf_mul(nf, rj, Nf(d, ex, 1)),
                             nf_mul(nf, rj, Nf(d, ey, 1)), zj);
    }
    return crv;
}

static RatCurve3D make_line_curve_3d(const BrepNumField *nf, const Vec3Nf &a, const Vec3Nf &b) {
    RatCurve3D crv;
    crv.init(nf->deg, 1);
    crv.is_rational = false;
    crv.ctrl[0] = a;
    crv.ctrl[1] = b;
    return crv;
}

// Triangulate a trimmed UV strip patch [u_lo(v), u_hi(v)] x [0, 1] using BIT-IDENTICAL boundary
// vertices from the face's 4 canonical bounding curves (bot: nu segs, right: nv segs, top: nu segs, left: nv segs).
static void triangulate_trimmed_strip_face(RatBrep &brep, u32 face_idx, u32 nu, u32 nv,
                                           const std::function<double(double)> &u_lo_fn,
                                           const std::function<double(double)> &u_hi_fn) {
    if (nu < 1u || nv < 1u || face_idx >= brep.faces.size()) return;
    RatFace &f = brep.faces[face_idx];
    if (f.patch_id >= brep.patches.size()) return;
    const RatPatch &p = brep.patches[f.patch_id];
    f.tris.clear();
    if (f.loops.empty() || f.loops[0].curve_ids.size() != 4u) return;

    auto extract_edge = [&](size_t edge_i, u32 nsegs, std::vector<std::array<double, 3>> &pts) -> bool {
        u32 cid = f.loops[0].curve_ids[edge_i];
        if (cid >= brep.gcurves.size()) return false;
        bool rev = f.loops[0].reversed[edge_i];
        const RatGeomCurve &gc = brep.gcurves[cid];
        if (gc.v0 >= brep.gverts.size() || gc.v1 >= brep.gverts.size()) return false;
        pts.resize((size_t)nsegs + 1u);
        u32 np = gc.numPts();
        if (np == nsegs + 1u && gc.pts_xyz.size() >= (size_t)np * 3u) {
            for (u32 k = 0; k <= nsegs; k++) {
                u32 idx = rev ? (nsegs - k) : k;
                pts[k] = { gc.pts_xyz[3u * idx], gc.pts_xyz[3u * idx + 1u], gc.pts_xyz[3u * idx + 2u] };
            }
        } else {
            if (!gc.has_exact_curve && (np < 2u || gc.pts_xyz.size() < (size_t)np * 3u)) return false;
            for (u32 k = 0; k <= nsegs; k++) {
                double frac = rev ? (1.0 - (double)k / (double)nsegs) : ((double)k / (double)nsegs);
                if (k == 0u) {
                    u32 v = rev ? gc.v1 : gc.v0;
                    pts[k] = { brep.gverts[v].x, brep.gverts[v].y, brep.gverts[v].z };
                } else if (k == nsegs) {
                    u32 v = rev ? gc.v0 : gc.v1;
                    pts[k] = { brep.gverts[v].x, brep.gverts[v].y, brep.gverts[v].z };
                } else if (gc.has_exact_curve) {
                    double q[3]; gc.exact_curve.evalDouble(&brep.nf, frac, q);
                    pts[k] = { q[0], q[1], q[2] };
                } else {
                    double pos = frac * (double)(np - 1u);
                    u32 i0 = (u32)std::floor(pos);
                    if (i0 + 1u >= np) i0 = np - 2u;
                    double al = pos - (double)i0;
                    pts[k] = {
                        (1.0 - al) * gc.pts_xyz[3u * i0]      + al * gc.pts_xyz[3u * (i0 + 1u)],
                        (1.0 - al) * gc.pts_xyz[3u * i0 + 1u] + al * gc.pts_xyz[3u * (i0 + 1u) + 1u],
                        (1.0 - al) * gc.pts_xyz[3u * i0 + 2u] + al * gc.pts_xyz[3u * (i0 + 1u) + 2u]
                    };
                }
            }
        }
        return true;
    };

    std::vector<std::array<double, 3>> e_bot, e_right, e_top, e_left;
    if (!extract_edge(0, nu, e_bot) || !extract_edge(1, nv, e_right) ||
        !extract_edge(2, nu, e_top) || !extract_edge(3, nv, e_left)) {
        return;
    }

    std::vector<std::array<double, 3>> grid((size_t)(nu + 1u) * (size_t)(nv + 1u));
    auto at = [&](u32 i, u32 j) -> std::array<double, 3> & { return grid[(size_t)j * (nu + 1u) + i]; };

    for (u32 j = 0; j <= nv; j++) {
        double v = (double)j / (double)nv;
        double ulo = u_lo_fn(v), uhi = u_hi_fn(v);
        for (u32 i = 0; i <= nu; i++) {
            if (j == 0u)      at(i, j) = e_bot[i];
            else if (j == nv) at(i, j) = e_top[nu - i];
            else if (i == 0u) at(i, j) = e_left[nv - j];
            else if (i == nu) at(i, j) = e_right[j];
            else {
                double s = (double)i / (double)nu;
                double u = ulo + s * (uhi - ulo);
                double pos[3];
                p.evalBezierDouble(&brep.nf, u, v, pos, nullptr);
                at(i, j) = { pos[0], pos[1], pos[2] };
            }
        }
    }

    f.uv_want_sign = (f.orient >= 0) ? 1LL : -1LL;
    auto push_tri = [&](const std::array<double, 3> &p0, double u0, double v0,
                        const std::array<double, 3> &p1, double u1, double v1,
                        const std::array<double, 3> &p2, double u2, double v2) {
        if (p0 == p1 || p1 == p2 || p2 == p0) return;
        RatTri t;
        const auto *va = &p0;
        const auto *vb = (f.orient >= 0) ? &p1 : &p2;
        const auto *vc = (f.orient >= 0) ? &p2 : &p1;
        for (int c = 0; c < 3; c++) { t.a[c] = (*va)[c]; t.b[c] = (*vb)[c]; t.c[c] = (*vc)[c]; }
        t.ua = u0; t.va = v0;
        t.ub = (f.orient >= 0) ? u1 : u2; t.vb = (f.orient >= 0) ? v1 : v2;
        t.uc = (f.orient >= 0) ? u2 : u1; t.vc = (f.orient >= 0) ? v2 : v1;
        t.has_uv = true;
        double ux = t.b[0] - t.a[0], uy = t.b[1] - t.a[1], uz = t.b[2] - t.a[2];
        double vx = t.c[0] - t.a[0], vy = t.c[1] - t.a[1], vz = t.c[2] - t.a[2];
        double nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
        double len = std::sqrt(nx * nx + ny * ny + nz * nz);
        if (len < 1e-30) return;
        t.n[0] = nx / len; t.n[1] = ny / len; t.n[2] = nz / len;
        f.tris.push_back(t);
    };

    for (u32 j = 0; j < nv; j++) {
        double v0 = (double)j / (double)nv;
        double v1 = (double)(j + 1u) / (double)nv;
        double ulo0 = u_lo_fn(v0), uhi0 = u_hi_fn(v0);
        double ulo1 = u_lo_fn(v1), uhi1 = u_hi_fn(v1);
        for (u32 i = 0; i < nu; i++) {
            double s0 = (double)i / (double)nu;
            double s1 = (double)(i + 1u) / (double)nu;
            double u00 = ulo0 + s0 * (uhi0 - ulo0), u10 = ulo0 + s1 * (uhi0 - ulo0);
            double u01 = ulo1 + s0 * (uhi1 - ulo1), u11 = ulo1 + s1 * (uhi1 - ulo1);
            const auto &p00 = at(i, j);
            const auto &p10 = at(i + 1u, j);
            const auto &p11 = at(i + 1u, j + 1u);
            const auto &p01 = at(i, j + 1u);
            push_tri(p00, u00, v0, p10, u10, v0, p11, u11, v1);
            push_tri(p00, u00, v0, p11, u11, v1, p01, u01, v1);
        }
    }
}

// Triangulate a planar RatFace from its canonical gcurves[] polylines (bit-identical boundary vertices!)
static bool triangulate_planar_face(RatBrep &brep, u32 face_idx) {
    RatFace &f = brep.faces[face_idx];
    const RatPatch &p = brep.patches[f.patch_id];
    f.tris.clear();
    double o[3], e1[3], e2[3], ax[3];
    v3_to_dbl(&brep.nf, p.origin, o);
    v3_to_dbl(&brep.nf, p.e1, e1);
    v3_to_dbl(&brep.nf, p.e2, e2);
    v3_to_dbl(&brep.nf, p.axis, ax);
    double al = std::sqrt(ax[0]*ax[0] + ax[1]*ax[1] + ax[2]*ax[2]);
    if (al > 1e-30) { ax[0] /= al; ax[1] /= al; ax[2] /= al; }
    if (f.orient < 0) { ax[0] = -ax[0]; ax[1] = -ax[1]; ax[2] = -ax[2]; }

    std::vector<PolyLoop2D> ploops;
    ploops.reserve(f.loops.size());
    for (const auto &lp : f.loops) {
        PolyLoop2D pl;
        for (size_t k = 0; k < lp.curve_ids.size(); k++) {
            const RatGeomCurve &gc = brep.gcurves[lp.curve_ids[k]];
            if (gc.is_pole) continue;
            bool rev = lp.reversed[k];
            u32 np = gc.numPts();
            if (np < 2u) continue;
            for (u32 s = 0; s + 1u < np; s++) {
                u32 idx = rev ? (np - 1u - s) : s;
                std::array<double, 3> pt = {
                    gc.pts_xyz[3u * idx], gc.pts_xyz[3u * idx + 1u], gc.pts_xyz[3u * idx + 2u]
                };
                double dx = pt[0] - o[0], dy = pt[1] - o[1], dz = pt[2] - o[2];
                double u = dx * e1[0] + dy * e1[1] + dz * e1[2];
                double v = dx * e2[0] + dy * e2[1] + dz * e2[2];
                pl.uv.push_back({ u, v });
                pl.xyz.push_back(pt);
            }
        }
        ploops.push_back(std::move(pl));
    }
    return triangulatePlanarLoopsWithHoles(ploops, ax, &f.tris);
}

static u32 add_planar_face_to_brep(RatBrep &brep, u32 sheet_id,
                                   const Vec3Nf &orig, const Vec3Nf &e1,
                                   const Vec3Nf &e2, const Vec3Nf &axis,
                                   const RatFaceLoop &outer_loop) {
    u32 pid = (u32)brep.patches.size();
    brep.patches.push_back(make_planar_patch(&brep.nf, orig, e1, e2, axis));
    RatFace f;
    f.patch_id = pid;
    f.orient = 1;
    f.sheet_id = sheet_id;
    f.loops.push_back(outer_loop);
    u32 fid = (u32)brep.faces.size();
    brep.faces.push_back(std::move(f));
    triangulate_planar_face(brep, fid);
    return fid;
}

} // namespace

// ============================================================================
// R06 Implementation
// ============================================================================

double CubicMeridianProfile::evalR(double v) const {
    double B[4], dB[4];
    bernstein_eval(3, v, B, dB);
    double val = 0.0;
    for (int i = 0; i < 4; i++) val += B[i] * r[i].toDouble();
    return val;
}

double CubicMeridianProfile::evalZ(double v) const {
    double B[4], dB[4];
    bernstein_eval(3, v, B, dB);
    double val = 0.0;
    for (int i = 0; i < 4; i++) val += B[i] * z[i].toDouble();
    return val;
}

double CubicMeridianProfile::evalDZ(double v) const {
    double B[4], dB[4];
    bernstein_eval(3, v, B, dB);
    double val = 0.0;
    for (int i = 0; i < 4; i++) val += dB[i] * z[i].toDouble();
    return val;
}

double CubicMeridianProfile::exactFullLatheVolume() const {
    return kPi * integrate_01([&](double v) {
        double rv = evalR(v);
        return rv * rv * evalDZ(v);
    });
}

CubicMeridianProfile MakeDefaultVaseProfile() {
    CubicMeridianProfile p;
    p.r[0] = Rat(8);  p.z[0] = Rat(0);
    p.r[1] = Rat(12); p.z[1] = Rat(4);
    p.r[2] = Rat(6);  p.z[2] = Rat(8);
    p.r[3] = Rat(9);  p.z[3] = Rat(12);
    return p;
}

bool BuildCubicLathe(const CubicMeridianProfile &prof, RatBrep *out,
                     CagDiagnostic *diag, u32 nu, u32 nv) {
    if (!out) return false;
    if (prof.r[0].sign() <= 0 || prof.r[3].sign() <= 0) {
        if (diag) diag->setError(CagStatus::ERR_DEGENERATE_PINCH, "R06_PINCH",
                                 "Use BuildHourglassCubicRatBrep for r=0 pinch profiles");
        return false;
    }
    out->reset(BREP_NF_Q);
    const BrepNumField *nf = &out->nf;
    const u32 d = nf->deg;
    const int dirs[4][2] = { {1, 0}, {0, 1}, {-1, 0}, {0, -1} };

    u32 vb[4], vt[4];
    for (int q = 0; q < 4; q++) {
        vb[q] = out->addOrFindVert(Vec3Nf(d, r_mul(prof.r[0], Rat(dirs[q][0])),
                                          r_mul(prof.r[0], Rat(dirs[q][1])), prof.z[0]));
        vt[q] = out->addOrFindVert(Vec3Nf(d, r_mul(prof.r[3], Rat(dirs[q][0])),
                                          r_mul(prof.r[3], Rat(dirs[q][1])), prof.z[3]));
    }
    u32 c_bot[4], c_top[4], c_mer[4];
    for (int q = 0; q < 4; q++) {
        int qn = (q + 1) & 3;
        c_bot[q] = out->addRatCurve(vb[q], vb[qn],
                                    make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[0], prof.z[0],
                                                        dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]), nu);
        c_top[q] = out->addRatCurve(vt[q], vt[qn],
                                    make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[3], prof.z[3],
                                                        dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]), nu);
        c_mer[q] = out->addRatCurve(vb[q], vt[q],
                                    make_meridian_curve(nf, prof, dirs[q][0], dirs[q][1]), nv);
    }
    for (int q = 0; q < 4; q++) {
        int qn = (q + 1) & 3;
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof,
                                                     dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]));
        RatFace f;
        f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_bot[q], c_mer[qn], c_top[q], c_mer[q] };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, nu, nv);
    }
    // Bottom disk (z = z0, normal -Z, e1=+X, e2=-Y)
    RatFaceLoop bot_lp;
    bot_lp.curve_ids = { c_bot[3], c_bot[2], c_bot[1], c_bot[0] };
    bot_lp.reversed  = { true, true, true, true };
    add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), prof.z[0]),
                            Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                            Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                            Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), bot_lp);
    // Top disk (z = z3, normal +Z, e1=+X, e2=+Y)
    RatFaceLoop top_lp;
    top_lp.curve_ids = { c_top[0], c_top[1], c_top[2], c_top[3] };
    top_lp.reversed  = { false, false, false, false };
    add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), prof.z[3]),
                            Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                            Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                            Vec3Nf(d, Rat(0), Rat(0), Rat(1)), top_lp);
    if (diag) diag->setOk();
    return true;
}

bool BuildCubicLatheMinusBox(const CubicMeridianProfile &prof, const BoxSpec &box,
                             RatBrep *out, double *analytical_vol_out,
                             CagDiagnostic *diag, u32 nu, u32 nv) {
    if (!out) return false;
    double x0d = box.x0.toDouble(), x1d = box.x1.toDouble();
    double y0d = box.y0.toDouble(), y1d = box.y1.toDouble();
    double z0d = box.z0.toDouble(), z1d = box.z1.toDouble();
    double pz0 = prof.z[0].toDouble(), pz3 = prof.z[3].toDouble();
    // Validate clean notch geometry: box cuts through +X wall spanning full height
    double r_min = 1e300, r_max = 0.0;
    for (int k = 0; k <= 200; k++) {
        double rv = prof.evalR((double)k / 200.0);
        r_min = std::min(r_min, rv);
        r_max = std::max(r_max, rv);
    }
    double corner_r = std::hypot(x0d, std::max(std::fabs(y0d), std::fabs(y1d)));
    if (!(x0d > 0.0 && x1d > r_max && y0d < 0.0 && y1d > 0.0 &&
          z0d <= pz0 && z1d >= pz3 && corner_r < r_min)) {
        if (diag) diag->setError(CagStatus::ERR_BOOLEAN_FAIL, "R06A_DOMAIN",
                                 "Box must cleanly notch the +X wall across full lathe height");
        return false;
    }

    // Determine exact biquadratic field for SSI endpoints x_+(0), x_+(1), x_-(0), x_-(1)
    Rat rad_p0 = r_sub(r_mul(prof.r[0], prof.r[0]), r_mul(box.y1, box.y1));
    Rat rad_p1 = r_sub(r_mul(prof.r[3], prof.r[3]), r_mul(box.y1, box.y1));
    Rat rad_m0 = r_sub(r_mul(prof.r[0], prof.r[0]), r_mul(box.y0, box.y0));
    Rat rad_m1 = r_sub(r_mul(prof.r[3], prof.r[3]), r_mul(box.y0, box.y0));
    std::set<u64> sfs;
    const Rat *rads[4] = { &rad_p0, &rad_p1, &rad_m0, &rad_m1 };
    bool all_fit = true;
    for (const Rat *rq : rads) {
        u64 sf = 1ULL, mn = 0ULL, md = 1ULL;
        if (!extract_rat_sqrt_radicand(*rq, &sf, &mn, &md)) { all_fit = false; break; }
        if (sf > 1ULL) sfs.insert(sf);
    }
    if (all_fit && sfs.size() <= 2u) {
        u64 s1 = 1ULL, s2 = 1ULL;
        auto it = sfs.begin();
        if (it != sfs.end()) { s1 = *it; ++it; }
        if (it != sfs.end()) { s2 = *it; }
        reset_brep_biquad(*out, s1, s2);
    } else {
        out->reset(BREP_NF_Q);
    }

    const BrepNumField *nf = &out->nf;
    const u32 d = nf->deg;

    // Exact endpoint coordinates
    Nf xp0 = make_sqrt_rat_in_field(nf, rad_p0);
    Nf xp1 = make_sqrt_rat_in_field(nf, rad_p1);
    Nf xm0 = make_sqrt_rat_in_field(nf, rad_m0);
    Nf xm1 = make_sqrt_rat_in_field(nf, rad_m1);
    Nf nz0(d, prof.z[0]), nz1(d, prof.z[3]);
    Nf nx0(d, box.x0), ny0(d, box.y0), ny1(d, box.y1);

    // 14 canonical GeomVerts (7 bottom + 7 top)
    u32 v_q1_b = out->addOrFindVert(Vec3Nf(d, Rat(0), prof.r[0], prof.z[0]));
    u32 v_q2_b = out->addOrFindVert(Vec3Nf(d, r_neg(prof.r[0]), Rat(0), prof.z[0]));
    u32 v_q3_b = out->addOrFindVert(Vec3Nf(d, Rat(0), r_neg(prof.r[0]), prof.z[0]));
    u32 v_pp_b = out->addOrFindVert(Vec3Nf(xp0, ny1, nz0));
    u32 v_pm_b = out->addOrFindVert(Vec3Nf(xm0, ny0, nz0));
    u32 v_bp   = out->addOrFindVert(Vec3Nf(nx0, ny1, nz0));
    u32 v_bm   = out->addOrFindVert(Vec3Nf(nx0, ny0, nz0));

    u32 v_q1_t = out->addOrFindVert(Vec3Nf(d, Rat(0), prof.r[3], prof.z[3]));
    u32 v_q2_t = out->addOrFindVert(Vec3Nf(d, r_neg(prof.r[3]), Rat(0), prof.z[3]));
    u32 v_q3_t = out->addOrFindVert(Vec3Nf(d, Rat(0), r_neg(prof.r[3]), prof.z[3]));
    u32 v_pp_t = out->addOrFindVert(Vec3Nf(xp1, ny1, nz1));
    u32 v_pm_t = out->addOrFindVert(Vec3Nf(xm1, ny0, nz1));
    u32 v_up   = out->addOrFindVert(Vec3Nf(nx0, ny1, nz1));
    u32 v_um   = out->addOrFindVert(Vec3Nf(nx0, ny0, nz1));

    Vec3Nf c_bot_pt(d, Rat(0), Rat(0), prof.z[0]);
    Vec3Nf c_top_pt(d, Rat(0), Rat(0), prof.z[3]);

    // Exact circular arcs on bottom & top caps
    u32 c_arc_q0_b = out->addRatCurve(v_pp_b, v_q1_b,
        make_sub_arc_curve(nf, c_bot_pt, prof.r[0], out->gverts[v_pp_b].pt, out->gverts[v_q1_b].pt), nu);
    u32 c_arc_q1_b = out->addRatCurve(v_q1_b, v_q2_b,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[0], prof.z[0], 0, 1, -1, 0), nu);
    u32 c_arc_q2_b = out->addRatCurve(v_q2_b, v_q3_b,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[0], prof.z[0], -1, 0, 0, -1), nu);
    u32 c_arc_q3_b = out->addRatCurve(v_q3_b, v_pm_b,
        make_sub_arc_curve(nf, c_bot_pt, prof.r[0], out->gverts[v_q3_b].pt, out->gverts[v_pm_b].pt), nu);

    u32 c_arc_q0_t = out->addRatCurve(v_pp_t, v_q1_t,
        make_sub_arc_curve(nf, c_top_pt, prof.r[3], out->gverts[v_pp_t].pt, out->gverts[v_q1_t].pt), nu);
    u32 c_arc_q1_t = out->addRatCurve(v_q1_t, v_q2_t,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[3], prof.z[3], 0, 1, -1, 0), nu);
    u32 c_arc_q2_t = out->addRatCurve(v_q2_t, v_q3_t,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[3], prof.z[3], -1, 0, 0, -1), nu);
    u32 c_arc_q3_t = out->addRatCurve(v_q3_t, v_pm_t,
        make_sub_arc_curve(nf, c_top_pt, prof.r[3], out->gverts[v_q3_t].pt, out->gverts[v_pm_t].pt), nu);

    // Exact cubic Bezier meridians at 90, 180, 270 deg
    u32 c_mer_1 = out->addRatCurve(v_q1_b, v_q1_t, make_meridian_curve(nf, prof, 0, 1), nv);
    u32 c_mer_2 = out->addRatCurve(v_q2_b, v_q2_t, make_meridian_curve(nf, prof, -1, 0), nv);
    u32 c_mer_3 = out->addRatCurve(v_q3_b, v_q3_t, make_meridian_curve(nf, prof, 0, -1), nv);

    // Exact algebraic SSI curves:
    // Gamma_+ on y = y1: r(v)*2u/(1+u^2) = y1 -> u_+(v) = y1 / (r(v) + sqrt(r(v)^2 - y1^2))
    // Gamma_- on y = y0: -r(v)*(1-u^2)/(1+u^2) = y0 -> u_-(v) = sqrt((r(v) + y0) / (r(v) - y0))
    auto u_plus_fn = [&](double v) -> double {
        double rv = prof.evalR(v);
        return y1d / (rv + std::sqrt(std::max(0.0, rv * rv - y1d * y1d)));
    };
    auto u_minus_fn = [&](double v) -> double {
        double rv = prof.evalR(v);
        double abs_y0 = -y0d;
        return std::sqrt(std::max(0.0, (rv - abs_y0) / (rv + abs_y0)));
    };

    std::vector<double> gp_pts((size_t)(nv + 1u) * 3u), gm_pts((size_t)(nv + 1u) * 3u);
    for (u32 k = 0; k <= nv; k++) {
        double v = (double)k / (double)nv;
        double rv = prof.evalR(v), zv = prof.evalZ(v);
        double xp = std::sqrt(std::max(0.0, rv * rv - y1d * y1d));
        double xm = std::sqrt(std::max(0.0, rv * rv - y0d * y0d));
        gp_pts[3u * k + 0u] = xp; gp_pts[3u * k + 1u] = y1d; gp_pts[3u * k + 2u] = zv;
        gm_pts[3u * k + 0u] = xm; gm_pts[3u * k + 1u] = y0d; gm_pts[3u * k + 2u] = zv;
    }
    u32 c_gamma_p = out->addPolyCurve(v_pp_b, v_pp_t, gp_pts);
    u32 c_gamma_m = out->addPolyCurve(v_pm_b, v_pm_t, gm_pts);

    // Notch straight boundary lines (exact LINE in STEP!)
    u32 c_nb_yp   = out->addLineCurve(v_bp, v_pp_b);
    u32 c_nt_yp   = out->addLineCurve(v_pp_t, v_up);
    u32 c_nv_p    = out->addLineCurve(v_bp, v_up);
    u32 c_nb_back = out->addLineCurve(v_bm, v_bp);
    u32 c_nt_back = out->addLineCurve(v_up, v_um);
    u32 c_nv_m    = out->addLineCurve(v_bm, v_um);
    u32 c_nb_ym   = out->addLineCurve(v_pm_b, v_bm);
    u32 c_nt_ym   = out->addLineCurve(v_um, v_pm_t);

    // Face 0: Trimmed q=0 lathe patch (u in [u_+(v), 1])
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 1, 0, 0, 1));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q0_b, c_mer_1, c_arc_q0_t, c_gamma_p };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, u_plus_fn, [](double) { return 1.0; });
    }
    // Face 1: Untrimmed q=1 lathe patch
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 0, 1, -1, 0));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q1_b, c_mer_2, c_arc_q1_t, c_mer_1 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, nu, nv);
    }
    // Face 2: Untrimmed q=2 lathe patch
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, -1, 0, 0, -1));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q2_b, c_mer_3, c_arc_q2_t, c_mer_2 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, nu, nv);
    }
    // Face 3: Trimmed q=3 lathe patch (u in [0, u_-(v)])
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 0, -1, 1, 0));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q3_b, c_gamma_m, c_arc_q3_t, c_mer_3 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, [](double) { return 0.0; }, u_minus_fn);
    }
    // Face 4: Notch wall y = y1 (normal (0, -1, 0), e1=+X, e2=+Z)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_nb_yp, c_gamma_p, c_nt_yp, c_nv_p };
        lp.reversed  = { false, false, false, true };
        add_planar_face_to_brep(*out, 0, Vec3Nf(nx0, ny1, nz0),
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)),
                                Vec3Nf(d, Rat(0), Rat(-1), Rat(0)), lp);
    }
    // Face 5: Notch back wall x = x0 (normal (+1, 0, 0), e1=+Y, e2=+Z)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_nb_back, c_nv_p, c_nt_back, c_nv_m };
        lp.reversed  = { false, false, false, true };
        add_planar_face_to_brep(*out, 0, Vec3Nf(nx0, ny0, nz0),
                                Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)),
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)), lp);
    }
    // Face 6: Notch wall y = y0 (normal (0, +1, 0), e1=-X, e2=+Z)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_nb_ym, c_nv_m, c_nt_ym, c_gamma_m };
        lp.reversed  = { false, false, false, true };
        add_planar_face_to_brep(*out, 0, Vec3Nf(nx0, ny0, nz0),
                                Vec3Nf(d, Rat(-1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)),
                                Vec3Nf(d, Rat(0), Rat(1), Rat(0)), lp);
    }
    // Face 7: Trimmed bottom disk z = z0 (normal (0, 0, -1), e1=+X, e2=-Y)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q0_b, c_nb_yp, c_nb_back, c_nb_ym, c_arc_q3_b, c_arc_q2_b, c_arc_q1_b };
        lp.reversed  = { true, true, true, true, true, true, true };
        add_planar_face_to_brep(*out, 0, c_bot_pt,
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), lp);
    }
    // Face 8: Trimmed top disk z = z3 (normal (0, 0, +1), e1=+X, e2=+Y)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_arc_q0_t, c_arc_q1_t, c_arc_q2_t, c_arc_q3_t, c_nt_ym, c_nt_back, c_nt_yp };
        lp.reversed  = { false, false, false, false, true, true, true };
        add_planar_face_to_brep(*out, 0, c_top_pt,
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)), lp);
    }

    if (analytical_vol_out) {
        auto half_cut = [](double r, double h, double x0) {
            return 0.5 * (h * std::sqrt(std::max(0.0, r * r - h * h)) + r * r * std::asin(h / r)) - h * x0;
        };
        *analytical_vol_out = integrate_01([&](double v) {
            double rv = prof.evalR(v);
            double area_cut = half_cut(rv, y1d, x0d) + half_cut(rv, -y0d, x0d);
            return (kPi * rv * rv - area_cut) * prof.evalDZ(v);
        });
    }
    if (diag) diag->setOk();
    return true;
}

bool BuildCubicLatheMinusCylinder(const CubicMeridianProfile &prof, const OffAxisCylSpec &cyl,
                                  RatBrep *out, double *analytical_vol_out,
                                  CagDiagnostic *diag, u32 nu, u32 nv) {
    if (!out) return false;
    if (!cyl.cy.isZero()) {
        if (diag) diag->setError(CagStatus::ERR_BOOLEAN_FAIL, "R06B_CY_NONZERO",
                                 "Cylinder axis must lie on X-axis (cy == 0) in canonical frame");
        return false;
    }
    double cxd = cyl.cx.toDouble(), rcd = cyl.radius.toDouble();
    double z0d = cyl.z0.toDouble(), z1d = cyl.z1.toDouble();
    double pz0 = prof.z[0].toDouble(), pz3 = prof.z[3].toDouble();
    double r_min = 1e300, r_max = 0.0;
    for (int k = 0; k <= 200; k++) {
        double rv = prof.evalR((double)k / 200.0);
        r_min = std::min(r_min, rv);
        r_max = std::max(r_max, rv);
    }
    // Check clean scallop crossing strictly in q=0 and q=3 and cylinder left half (x* < cx)
    double x_max_star = (r_max * r_max + cxd * cxd - rcd * rcd) / (2.0 * cxd);
    double x_min_star = (r_min * r_min + cxd * cxd - rcd * rcd) / (2.0 * cxd);
    if (!(cxd > 0.0 && rcd > 0.0 && cxd - rcd > 0.0 && cxd - rcd < r_min &&
          cxd + rcd > r_max && x_min_star > 0.0 && x_max_star < cxd &&
          z0d <= pz0 && z1d >= pz3)) {
        if (diag) diag->setError(CagStatus::ERR_BOOLEAN_FAIL, "R06B_DOMAIN",
                                 "Off-axis cylinder must cleanly scallop +X lathe wall across full height");
        return false;
    }

    // Exact algebraic endpoint coordinates at v = 0 and v = 1:
    // x*(v) = (r(v)^2 + cx^2 - Rc^2) / (2 * cx), y*(v) = sqrt(r(v)^2 - x*(v)^2)
    Rat cx2_m_rc2 = r_sub(r_mul(cyl.cx, cyl.cx), r_mul(cyl.radius, cyl.radius));
    Rat two_cx = r_mul(Rat(2), cyl.cx);
    Rat x0_star = r_div(r_add(r_mul(prof.r[0], prof.r[0]), cx2_m_rc2), two_cx);
    Rat x1_star = r_div(r_add(r_mul(prof.r[3], prof.r[3]), cx2_m_rc2), two_cx);
    Rat rad0 = r_sub(r_mul(prof.r[0], prof.r[0]), r_mul(x0_star, x0_star));
    Rat rad1 = r_sub(r_mul(prof.r[3], prof.r[3]), r_mul(x1_star, x1_star));

    u64 sf0 = 1ULL, sf1 = 1ULL, mn = 0ULL, md = 1ULL;
    if (extract_rat_sqrt_radicand(rad0, &sf0, &mn, &md) &&
        extract_rat_sqrt_radicand(rad1, &sf1, &mn, &md)) {
        reset_brep_biquad(*out, sf0, sf1);
    } else {
        out->reset(BREP_NF_Q);
    }

    const BrepNumField *nf = &out->nf;
    const u32 d = nf->deg;
    Nf nx0s(d, x0_star), nx1s(d, x1_star);
    Nf ny0s = make_sqrt_rat_in_field(nf, rad0);
    Nf ny1s = make_sqrt_rat_in_field(nf, rad1);
    Nf nz0(d, prof.z[0]), nz1(d, prof.z[3]);
    Rat mx_r = r_sub(cyl.cx, cyl.radius);

    // 12 canonical GeomVerts (6 bottom + 6 top)
    u32 v_q1_b = out->addOrFindVert(Vec3Nf(d, Rat(0), prof.r[0], prof.z[0]));
    u32 v_q2_b = out->addOrFindVert(Vec3Nf(d, r_neg(prof.r[0]), Rat(0), prof.z[0]));
    u32 v_q3_b = out->addOrFindVert(Vec3Nf(d, Rat(0), r_neg(prof.r[0]), prof.z[0]));
    u32 v_pp_b = out->addOrFindVert(Vec3Nf(nx0s, ny0s, nz0));
    u32 v_pm_b = out->addOrFindVert(Vec3Nf(nx0s, nf_neg(ny0s), nz0));
    u32 v_m_b  = out->addOrFindVert(Vec3Nf(d, mx_r, Rat(0), prof.z[0]));

    u32 v_q1_t = out->addOrFindVert(Vec3Nf(d, Rat(0), prof.r[3], prof.z[3]));
    u32 v_q2_t = out->addOrFindVert(Vec3Nf(d, r_neg(prof.r[3]), Rat(0), prof.z[3]));
    u32 v_q3_t = out->addOrFindVert(Vec3Nf(d, Rat(0), r_neg(prof.r[3]), prof.z[3]));
    u32 v_pp_t = out->addOrFindVert(Vec3Nf(nx1s, ny1s, nz1));
    u32 v_pm_t = out->addOrFindVert(Vec3Nf(nx1s, nf_neg(ny1s), nz1));
    u32 v_m_t  = out->addOrFindVert(Vec3Nf(d, mx_r, Rat(0), prof.z[3]));

    Vec3Nf lathe_cb(d, Rat(0), Rat(0), prof.z[0]);
    Vec3Nf lathe_ct(d, Rat(0), Rat(0), prof.z[3]);
    Vec3Nf cyl_cb(d, cyl.cx, Rat(0), prof.z[0]);
    Vec3Nf cyl_ct(d, cyl.cx, Rat(0), prof.z[3]);

    // Exact lathe boundary circular arcs
    u32 c_lq0_b = out->addRatCurve(v_pp_b, v_q1_b,
        make_sub_arc_curve(nf, lathe_cb, prof.r[0], out->gverts[v_pp_b].pt, out->gverts[v_q1_b].pt), nu);
    u32 c_lq1_b = out->addRatCurve(v_q1_b, v_q2_b,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[0], prof.z[0], 0, 1, -1, 0), nu);
    u32 c_lq2_b = out->addRatCurve(v_q2_b, v_q3_b,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[0], prof.z[0], -1, 0, 0, -1), nu);
    u32 c_lq3_b = out->addRatCurve(v_q3_b, v_pm_b,
        make_sub_arc_curve(nf, lathe_cb, prof.r[0], out->gverts[v_q3_b].pt, out->gverts[v_pm_b].pt), nu);

    u32 c_lq0_t = out->addRatCurve(v_pp_t, v_q1_t,
        make_sub_arc_curve(nf, lathe_ct, prof.r[3], out->gverts[v_pp_t].pt, out->gverts[v_q1_t].pt), nu);
    u32 c_lq1_t = out->addRatCurve(v_q1_t, v_q2_t,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[3], prof.z[3], 0, 1, -1, 0), nu);
    u32 c_lq2_t = out->addRatCurve(v_q2_t, v_q3_t,
        make_quad_arc_curve(nf, Rat(0), Rat(0), prof.r[3], prof.z[3], -1, 0, 0, -1), nu);
    u32 c_lq3_t = out->addRatCurve(v_q3_t, v_pm_t,
        make_sub_arc_curve(nf, lathe_ct, prof.r[3], out->gverts[v_q3_t].pt, out->gverts[v_pm_t].pt), nu);

    // Exact cylinder scallop boundary circular arcs
    u32 c_c1_b = out->addRatCurve(v_m_b, v_pp_b,
        make_sub_arc_curve(nf, cyl_cb, cyl.radius, out->gverts[v_m_b].pt, out->gverts[v_pp_b].pt), nu);
    u32 c_c1_t = out->addRatCurve(v_m_t, v_pp_t,
        make_sub_arc_curve(nf, cyl_ct, cyl.radius, out->gverts[v_m_t].pt, out->gverts[v_pp_t].pt), nu);
    u32 c_c2_b = out->addRatCurve(v_pm_b, v_m_b,
        make_sub_arc_curve(nf, cyl_cb, cyl.radius, out->gverts[v_pm_b].pt, out->gverts[v_m_b].pt), nu);
    u32 c_c2_t = out->addRatCurve(v_pm_t, v_m_t,
        make_sub_arc_curve(nf, cyl_ct, cyl.radius, out->gverts[v_pm_t].pt, out->gverts[v_m_t].pt), nu);

    // Meridians + vertical cylinder seam line (sampled with nv segs so C1 & C2 match bit-for-bit!)
    u32 c_mer_1 = out->addRatCurve(v_q1_b, v_q1_t, make_meridian_curve(nf, prof, 0, 1), nv);
    u32 c_mer_2 = out->addRatCurve(v_q2_b, v_q2_t, make_meridian_curve(nf, prof, -1, 0), nv);
    u32 c_mer_3 = out->addRatCurve(v_q3_b, v_q3_t, make_meridian_curve(nf, prof, 0, -1), nv);
    u32 c_cyl_m = out->addRatCurve(v_m_b, v_m_t,
        make_line_curve_3d(nf, out->gverts[v_m_b].pt, out->gverts[v_m_t].pt), nv);

    // Exact algebraic deg-(2,6) SSI curves Gamma_+ and Gamma_-
    auto eval_ssi_xy = [&](double v, double &xs, double &ys) {
        double rv = prof.evalR(v);
        xs = (rv * rv + cxd * cxd - rcd * rcd) / (2.0 * cxd);
        ys = std::sqrt(std::max(0.0, rv * rv - xs * xs));
    };
    auto u_lathe_q0 = [&](double v) -> double {
        double rv = prof.evalR(v), xs = 0.0, ys = 0.0;
        eval_ssi_xy(v, xs, ys);
        return ys / (rv + xs);
    };
    auto u_lathe_q3 = [&](double v) -> double {
        double rv = prof.evalR(v), xs = 0.0, ys = 0.0;
        eval_ssi_xy(v, xs, ys);
        return xs / (rv + ys);
    };
    auto u_cyl_c1 = [&](double v) -> double {
        double xs = 0.0, ys = 0.0;
        eval_ssi_xy(v, xs, ys);
        return ys / (rcd + (cxd - xs));
    };
    auto u_cyl_c2 = [&](double v) -> double {
        double xs = 0.0, ys = 0.0;
        eval_ssi_xy(v, xs, ys);
        return (cxd - xs) / (rcd + ys);
    };

    std::vector<double> gp_pts((size_t)(nv + 1u) * 3u), gm_pts((size_t)(nv + 1u) * 3u);
    for (u32 k = 0; k <= nv; k++) {
        double v = (double)k / (double)nv;
        double xs = 0.0, ys = 0.0, zv = prof.evalZ(v);
        eval_ssi_xy(v, xs, ys);
        gp_pts[3u * k + 0u] = xs; gp_pts[3u * k + 1u] =  ys; gp_pts[3u * k + 2u] = zv;
        gm_pts[3u * k + 0u] = xs; gm_pts[3u * k + 1u] = -ys; gm_pts[3u * k + 2u] = zv;
    }
    u32 c_gamma_p = out->addPolyCurve(v_pp_b, v_pp_t, gp_pts);
    u32 c_gamma_m = out->addPolyCurve(v_pm_b, v_pm_t, gm_pts);

    // 4 Lathe patches (q=0 trimmed, q=1 full, q=2 full, q=3 trimmed)
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 1, 0, 0, 1));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_lq0_b, c_mer_1, c_lq0_t, c_gamma_p };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, u_lathe_q0, [](double) { return 1.0; });
    }
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 0, 1, -1, 0));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_lq1_b, c_mer_2, c_lq1_t, c_mer_1 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, nu, nv);
    }
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, -1, 0, 0, -1));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_lq2_b, c_mer_3, c_lq2_t, c_mer_2 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        out->triangulateRectPatchFace(fid, nu, nv);
    }
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_lathe_quad_patch(nf, prof, 0, -1, 1, 0));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_lq3_b, c_gamma_m, c_lq3_t, c_mer_3 };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, [](double) { return 0.0; }, u_lathe_q3);
    }

    // 2 Concave cylindrical scallop patches (C1: 180->phi_+(v), C2: phi_-(v)->180; natural normal = radially inward!)
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_cyl_quad_patch(nf, cyl.cx, Rat(0), cyl.radius, prof.z[0], prof.z[3],
                                                   -1, 0, 0, 1));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_c1_b, c_gamma_p, c_c1_t, c_cyl_m };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, [](double) { return 0.0; }, u_cyl_c1);
    }
    {
        u32 pid = (u32)out->patches.size();
        out->patches.push_back(make_cyl_quad_patch(nf, cyl.cx, Rat(0), cyl.radius, prof.z[0], prof.z[3],
                                                   0, -1, -1, 0));
        RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
        RatFaceLoop lp;
        lp.curve_ids = { c_c2_b, c_cyl_m, c_c2_t, c_gamma_m };
        lp.reversed  = { false, false, true, true };
        f.loops.push_back(std::move(lp));
        u32 fid = (u32)out->faces.size();
        out->faces.push_back(std::move(f));
        triangulate_trimmed_strip_face(*out, fid, nu, nv, u_cyl_c2, [](double) { return 1.0; });
    }

    // Trimmed bottom disk (normal -Z)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_lq0_b, c_c1_b, c_c2_b, c_lq3_b, c_lq2_b, c_lq1_b };
        lp.reversed  = { true, true, true, true, true, true };
        add_planar_face_to_brep(*out, 0, lathe_cb,
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), lp);
    }
    // Trimmed top disk (normal +Z)
    {
        RatFaceLoop lp;
        lp.curve_ids = { c_lq0_t, c_lq1_t, c_lq2_t, c_lq3_t, c_c2_t, c_c1_t };
        lp.reversed  = { false, false, false, false, false, false };
        add_planar_face_to_brep(*out, 0, lathe_ct,
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)), lp);
    }

    if (analytical_vol_out) {
        *analytical_vol_out = integrate_01([&](double v) {
            double r = prof.evalR(v);
            double a1 = std::acos(std::clamp((cxd * cxd + r * r - rcd * rcd) / (2.0 * cxd * r), -1.0, 1.0));
            double a2 = std::acos(std::clamp((cxd * cxd + rcd * rcd - r * r) / (2.0 * cxd * rcd), -1.0, 1.0));
            double heron = std::max(0.0, (-cxd + r + rcd) * (cxd + r - rcd) * (cxd - r + rcd) * (cxd + r + rcd));
            double lens = r * r * a1 + rcd * rcd * a2 - 0.5 * std::sqrt(heron);
            return (kPi * r * r - lens) * prof.evalDZ(v);
        });
    }
    if (diag) diag->setOk();
    return true;
}
