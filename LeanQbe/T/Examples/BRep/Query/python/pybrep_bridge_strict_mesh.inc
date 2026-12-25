/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Smooth curved & watertight tessellation + exact rational point-in-solid
 * classifiers for `pybrep_bridge_strict.c` (Stages V1a-V5d, zero brep_exact_core.c).
 */
#ifndef PYBREP_BRIDGE_STRICT_MESH_INC
#define PYBREP_BRIDGE_STRICT_MESH_INC

/* ============================================================================
 * 1. Exact Rational Point-in-Solid Classifiers (Fillet all 3 modes & Analytic)
 * ============================================================================ */

static int32_t s_fillet_classify_rat(const PybsFilletShell *f,
                                     int64_t xn, int64_t xd,
                                     int64_t yn, int64_t yd,
                                     int64_t zn, int64_t zd) {
    if (!f || xd <= 0LL || yd <= 0LL || zd <= 0LL || f->scale_den < 1LL) return -1;
    const BrepVkFilletBox *b = &f->box;
    /* Fast path: exact integer grid point on MODE_ROUNDED -> invoke verified x64 SDF live! */
    if (b->mode == BREP_VKFILLET_MODE_ROUNDED) {
        int64_t px = 0, py = 0, pz = 0;
        if (s_scale_rat_i64(xn, xd, f->scale_den, &px) &&
            s_scale_rat_i64(yn, yd, f->scale_den, &py) &&
            s_scale_rat_i64(zn, zd, f->scale_den, &pz)) {
            s_bump(PYBS_FAM_VKERNEL_FILLET);
            int64_t sgn = leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(b, px, py, pz);
            if (sgn == -1LL) return 1;
            if (sgn == 0LL)  return 2;
            if (sgn == 1LL)  return 0;
            return -1;
        }
    }

    /* Upfront magnitude guard + post-scale bound so __int128 squaring (d2 = dx^2+dy^2+dz^2) never overflows. */
    if (s_uabs64(xn) > 1000000000ULL || s_uabs64(yn) > 1000000000ULL || s_uabs64(zn) > 1000000000ULL ||
        xd > 1000000LL || yd > 1000000LL || zd > 1000000LL) return -1;

    /* General exact rational path using __int128 common denominator L = lcm(xd, yd, zd). */
    uint64_t L = s_lcm_capped((uint64_t)xd, (uint64_t)yd, 1073741824ULL);
    if (L) L = s_lcm_capped(L, (uint64_t)zd, 1073741824ULL);
    if (!L) return -1;

    __int128 sd = (__int128)f->scale_den;
    __int128 sx = (__int128)xn * (__int128)(L / (uint64_t)xd) * sd;
    __int128 sy = (__int128)yn * (__int128)(L / (uint64_t)yd) * sd;
    __int128 sz = (__int128)zn * (__int128)(L / (uint64_t)zd) * sd;
    const __int128 kLim128 = (__int128)2000000000000000000LL;
    if (sx < -kLim128 || sx > kLim128 || sy < -kLim128 || sy > kLim128 || sz < -kLim128 || sz > kLim128)
        return -1;
    __int128 x0 = (__int128)b->x0 * (__int128)L, x1 = (__int128)b->x1 * (__int128)L;
    __int128 y0 = (__int128)b->y0 * (__int128)L, y1 = (__int128)b->y1 * (__int128)L;
    __int128 z0 = (__int128)b->z0 * (__int128)L, z1 = (__int128)b->z1 * (__int128)L;
    __int128 r  = (__int128)b->r  * (__int128)L;
    __int128 r2 = r * r;

    if (b->mode == BREP_VKFILLET_MODE_ROUNDED) {
        __int128 dx = (sx < x0) ? (x0 - sx) : ((sx > x1) ? (sx - x1) : 0);
        __int128 dy = (sy < y0) ? (y0 - sy) : ((sy > y1) ? (sy - y1) : 0);
        __int128 dz = (sz < z0) ? (z0 - sz) : ((sz > z1) ? (sz - z1) : 0);
        __int128 d2 = dx * dx + dy * dy + dz * dz;
        if (d2 < r2) return 1;
        if (d2 == r2) return 2;
        return 0;
    }

    if (b->mode == BREP_VKFILLET_MODE_FILLET1) {
        /* Box [x0,x1]x[y0,y1]x[z0,z1] minus quarter-cylinder cut at (+X, +Z) edge (x1-r, y, z1-r). */
        if (sx < x0 || sx > x1 || sy < y0 || sy > y1 || sz < z0 || sz > z1) return 0;
        __int128 cx = x1 - r, cz = z1 - r;
        if (sx > cx && sz > cz) {
            __int128 dx = sx - cx, dz = sz - cz;
            __int128 d2 = dx * dx + dz * dz;
            if (d2 > r2) return 0;
            if (d2 == r2) return 2;
        }
        if (sx == x0 || sx == x1 || sy == y0 || sy == y1 || sz == z0 || sz == z1) return 2;
        return 1;
    }

    if (b->mode == BREP_VKFILLET_MODE_FILLET4TOP) {
        /* 8-edge (4 vertical + 4 top + 4 top corner spheres, flat bottom z=z0) filleted box:
         * exact region { z >= z0 && dist2((x,y,z), [x0+r,x1-r]x[y0+r,y1-r]x[-inf,z1-r]) <= r^2 }. */
        if (sz < z0) return 0;
        __int128 ax0 = x0 + r, ax1 = x1 - r, ay0 = y0 + r, ay1 = y1 - r, az1 = z1 - r;
        __int128 dx = (sx < ax0) ? (ax0 - sx) : ((sx > ax1) ? (sx - ax1) : 0);
        __int128 dy = (sy < ay0) ? (ay0 - sy) : ((sy > ay1) ? (sy - ay1) : 0);
        __int128 dz = (sz > az1) ? (sz - az1) : 0;
        __int128 d2 = dx * dx + dy * dy + dz * dz;
        if (d2 > r2) return 0;
        if (d2 == r2 || sz == z0) return 2;
        return 1;
    }
    return -1;
}

static int32_t s_analytic_classify_rat(const PybsAnalyticShell *a,
                                       int64_t xn, int64_t xd,
                                       int64_t yn, int64_t yd,
                                       int64_t zn, int64_t zd) {
    if (!a || a->csg_n_nodes == 0ULL || xd <= 0LL || yd <= 0LL || zd <= 0LL) return -1;
    int64_t cs = (a->csg_scale > 0LL) ? a->csg_scale : 1LL;
    uint64_t gx = s_gcd_u64((uint64_t)cs, (uint64_t)xd);
    uint64_t gy = s_gcd_u64((uint64_t)cs, (uint64_t)yd);
    uint64_t gz = s_gcd_u64((uint64_t)cs, (uint64_t)zd);
    uint64_t xd_r = (uint64_t)xd / gx, yd_r = (uint64_t)yd / gy, zd_r = (uint64_t)zd / gz;
    uint64_t L = s_lcm_capped(xd_r, yd_r, BREP_VKAB_COORD_BOUND);
    if (L) L = s_lcm_capped(L, zd_r, BREP_VKAB_COORD_BOUND);
    if (!L) return -1;

    __int128 px128 = (__int128)xn * (__int128)((uint64_t)cs / gx) * (__int128)(L / xd_r);
    __int128 py128 = (__int128)yn * (__int128)((uint64_t)cs / gy) * (__int128)(L / yd_r);
    __int128 pz128 = (__int128)zn * (__int128)((uint64_t)cs / gz) * (__int128)(L / zd_r);
    if (px128 < -(int64_t)BREP_VKAB_COORD_BOUND || px128 > (int64_t)BREP_VKAB_COORD_BOUND ||
        py128 < -(int64_t)BREP_VKAB_COORD_BOUND || py128 > (int64_t)BREP_VKAB_COORD_BOUND ||
        pz128 < -(int64_t)BREP_VKAB_COORD_BOUND || pz128 > (int64_t)BREP_VKAB_COORD_BOUND) return -1;

    BrepVkabSurf scaled_s[16];
    BrepVkabCsgNode scaled_n[32];
    for (uint64_t i = 0; i < a->csg_n_surfs; i++) {
        scaled_s[i] = a->csg_surfs[i];
        __int128 cx = (__int128)scaled_s[i].cx * (__int128)L;
        __int128 cy = (__int128)scaled_s[i].cy * (__int128)L;
        __int128 cz = (__int128)scaled_s[i].cz * (__int128)L;
        __int128 r1 = (scaled_s[i].kind == BREP_VKAB_SURF_CONE || scaled_s[i].kind == BREP_VKAB_SURF_PLANE)
                      ? (__int128)scaled_s[i].r1 : ((__int128)scaled_s[i].r1 * (__int128)L);
        __int128 r2 = (scaled_s[i].kind == BREP_VKAB_SURF_TORUS)
                      ? ((__int128)scaled_s[i].r2 * (__int128)L) : (__int128)scaled_s[i].r2;
        if (cx < -(int64_t)BREP_VKAB_COORD_BOUND || cx > (int64_t)BREP_VKAB_COORD_BOUND ||
            cy < -(int64_t)BREP_VKAB_COORD_BOUND || cy > (int64_t)BREP_VKAB_COORD_BOUND ||
            cz < -(int64_t)BREP_VKAB_COORD_BOUND || cz > (int64_t)BREP_VKAB_COORD_BOUND ||
            r1 < 0 || r1 > (int64_t)BREP_VKAB_COORD_BOUND ||
            r2 < 0 || r2 > (int64_t)BREP_VKAB_COORD_BOUND) return -1;
        scaled_s[i].cx = (int64_t)cx; scaled_s[i].cy = (int64_t)cy; scaled_s[i].cz = (int64_t)cz;
        scaled_s[i].r1 = (int64_t)r1; scaled_s[i].r2 = (int64_t)r2;
    }
    for (uint64_t i = 0; i < a->csg_n_nodes; i++) {
        scaled_n[i] = a->csg_nodes[i];
        if (scaled_n[i].has_slab) {
            __int128 zlo = (__int128)scaled_n[i].z_lo * (__int128)L;
            __int128 zhi = (__int128)scaled_n[i].z_hi * (__int128)L;
            if (zlo < -(int64_t)BREP_VKAB_COORD_BOUND || zhi > (int64_t)BREP_VKAB_COORD_BOUND) return -1;
            scaled_n[i].z_lo = (int64_t)zlo; scaled_n[i].z_hi = (int64_t)zhi;
        }
    }
    BrepVkabSolidDesc sdesc = { scaled_s, a->csg_n_surfs, scaled_n, a->csg_n_nodes };
    BrepVkabPt3 pt = { (int64_t)px128, (int64_t)py128, (int64_t)pz128, 0ULL };
    int64_t scr[32];
    uint64_t cls = 99ULL;
    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
    if (leanqbe_brep_vkab_classify_point_csg(&sdesc, &pt, scr, 32ULL, &cls) != BREP_VKAB_OK) return -1;
    return (int32_t)cls;
}

/* ============================================================================
 * 2. Smooth Curved Tessellation Helpers (Fillet & Analytic Solids)
 * ============================================================================ */

static void s_tri_quad(PybsTriAcc *acc, const double p00[3], const double p10[3],
                       const double p11[3], const double p01[3], uint32_t fid, int flip) {
    if (!flip) {
        s_tri_push(acc, p00, p10, p11, fid);
        s_tri_push(acc, p00, p11, p01, fid);
    } else {
        s_tri_push(acc, p00, p11, p10, fid);
        s_tri_push(acc, p00, p01, p11, fid);
    }
}

static void s_tri_sphere_uv(PybsTriAcc *acc, double cx, double cy, double cz, double R,
                            uint32_t n_quad, uint32_t base_fid, int inward) {
    static const double kPi = 3.14159265358979323846;
    uint32_t nlat = 2u * n_quad, nlon = 4u * n_quad;
    for (uint32_t i = 0; i < nlat; i++) {
        double th0 = -0.5 * kPi + kPi * (double)i / (double)nlat;
        double th1 = -0.5 * kPi + kPi * (double)(i + 1u) / (double)nlat;
        double ct0 = cos(th0), st0 = sin(th0), ct1 = cos(th1), st1 = sin(th1);
        for (uint32_t j = 0; j < nlon; j++) {
            double ph0 = 2.0 * kPi * (double)j / (double)nlon;
            double ph1 = 2.0 * kPi * (double)(j + 1u) / (double)nlon;
            double p00[3] = { cx + R*ct0*cos(ph0), cy + R*ct0*sin(ph0), cz + R*st0 };
            double p10[3] = { cx + R*ct0*cos(ph1), cy + R*ct0*sin(ph1), cz + R*st0 };
            double p11[3] = { cx + R*ct1*cos(ph1), cy + R*ct1*sin(ph1), cz + R*st1 };
            double p01[3] = { cx + R*ct1*cos(ph0), cy + R*ct1*sin(ph0), cz + R*st1 };
            if (i == 0u) {
                if (!inward) s_tri_push(acc, p00, p11, p01, base_fid);
                else         s_tri_push(acc, p00, p01, p11, base_fid);
            } else if (i + 1u == nlat) {
                if (!inward) s_tri_push(acc, p00, p10, p01, base_fid);
                else         s_tri_push(acc, p00, p01, p10, base_fid);
            } else {
                s_tri_quad(acc, p00, p10, p11, p01, base_fid, inward);
            }
        }
    }
}

static void s_tri_cyl_z(PybsTriAcc *acc, double cx, double cy, double z0, double z1, double R,
                        uint32_t n_quad, uint32_t base_fid) {
    static const double kPi = 3.14159265358979323846;
    uint32_t nseg = 4u * n_quad;
    double cb[3] = { cx, cy, z0 }, ct[3] = { cx, cy, z1 };
    for (uint32_t i = 0; i < nseg; i++) {
        double a0 = 2.0 * kPi * (double)i / (double)nseg;
        double a1 = 2.0 * kPi * (double)(i + 1u) / (double)nseg;
        double b0[3] = { cx + R*cos(a0), cy + R*sin(a0), z0 };
        double b1[3] = { cx + R*cos(a1), cy + R*sin(a1), z0 };
        double t0[3] = { cx + R*cos(a0), cy + R*sin(a0), z1 };
        double t1[3] = { cx + R*cos(a1), cy + R*sin(a1), z1 };
        s_tri_push(acc, cb, b1, b0, base_fid);
        s_tri_push(acc, ct, t0, t1, base_fid + 1u);
        s_tri_quad(acc, b0, b1, t1, t0, base_fid + 2u, 0);
    }
}

static void s_tri_fillet_octant(PybsTriAcc *acc, const double c[3], double r,
                                double sx, double sy, double sz, uint32_t n, uint32_t fid) {
    static const double kPi = 3.14159265358979323846;
    int flip = ((sx * sy * sz) < 0.0) ? 1 : 0;
    for (uint32_t i = 0; i < n; i++) {
        double t0 = 0.5 * kPi * (double)i / (double)n;
        double t1 = 0.5 * kPi * (double)(i + 1u) / (double)n;
        double ct0 = cos(t0), st0 = sin(t0), ct1 = cos(t1), st1 = sin(t1);
        for (uint32_t j = 0; j < n; j++) {
            double p0 = 0.5 * kPi * (double)j / (double)n;
            double p1 = 0.5 * kPi * (double)(j + 1u) / (double)n;
            double q00[3] = { c[0] + sx*r*ct0*cos(p0), c[1] + sy*r*ct0*sin(p0), c[2] + sz*r*st0 };
            double q10[3] = { c[0] + sx*r*ct0*cos(p1), c[1] + sy*r*ct0*sin(p1), c[2] + sz*r*st0 };
            double q11[3] = { c[0] + sx*r*ct1*cos(p1), c[1] + sy*r*ct1*sin(p1), c[2] + sz*r*st1 };
            double q01[3] = { c[0] + sx*r*ct1*cos(p0), c[1] + sy*r*ct1*sin(p0), c[2] + sz*r*st1 };
            if (i + 1u == n) {
                if (!flip) s_tri_push(acc, q00, q10, q01, fid);
                else       s_tri_push(acc, q00, q01, q10, fid);
            } else {
                s_tri_quad(acc, q00, q10, q11, q01, fid, flip);
            }
        }
    }
}

static void s_tri_fillet_qcyl(PybsTriAcc *acc, const double o0[3], const double o1[3],
                              const double u[3], const double v[3], double r,
                              uint32_t n, uint32_t fid) {
    static const double kPi = 3.14159265358979323846;
    /* Determine outward orientation from axis x radial */
    double ax[3] = { o1[0]-o0[0], o1[1]-o0[1], o1[2]-o0[2] };
    double uv[3]; s_v3_cross(u, v, uv);
    int flip = (s_v3_dot(ax, uv) < 0.0) ? 1 : 0;
    for (uint32_t i = 0; i < n; i++) {
        double a0 = 0.5 * kPi * (double)i / (double)n;
        double a1 = 0.5 * kPi * (double)(i + 1u) / (double)n;
        double c0 = cos(a0), s0 = sin(a0), c1 = cos(a1), s1 = sin(a1);
        double p00[3], p10[3], p11[3], p01[3];
        for (int k = 0; k < 3; k++) {
            p00[k] = o0[k] + r*(c0*u[k] + s0*v[k]);
            p10[k] = o0[k] + r*(c1*u[k] + s1*v[k]);
            p11[k] = o1[k] + r*(c1*u[k] + s1*v[k]);
            p01[k] = o1[k] + r*(c0*u[k] + s0*v[k]);
        }
        s_tri_quad(acc, p00, p10, p11, p01, fid, flip);
    }
}

static void s_tri_fillet_shell(PybsTriAcc *acc, const PybsFilletShell *f, uint32_t segs) {
    static const double kPi = 3.14159265358979323846;
    uint32_t n = (segs < 4u) ? 4u : ((segs > 64u) ? 64u : segs);
    double inv = 1.0 / (double)f->scale_den;
    double x0 = (double)f->box.x0 * inv, x1 = (double)f->box.x1 * inv;
    double y0 = (double)f->box.y0 * inv, y1 = (double)f->box.y1 * inv;
    double z0 = (double)f->box.z0 * inv, z1 = (double)f->box.z1 * inv;
    double r  = (double)f->box.r  * inv;

    if (f->box.mode == BREP_VKFILLET_MODE_ROUNDED) {
        /* 6 shifted planar faces */
        double b0[4][3]={{x0,y0,z0-r},{x0,y1,z0-r},{x1,y1,z0-r},{x1,y0,z0-r}};
        double b1[4][3]={{x0,y0,z1+r},{x1,y0,z1+r},{x1,y1,z1+r},{x0,y1,z1+r}};
        double b2[4][3]={{x0,y0-r,z0},{x1,y0-r,z0},{x1,y0-r,z1},{x0,y0-r,z1}};
        double b3[4][3]={{x1,y1+r,z0},{x0,y1+r,z0},{x0,y1+r,z1},{x1,y1+r,z1}};
        double b4[4][3]={{x0-r,y1,z0},{x0-r,y0,z0},{x0-r,y0,z1},{x0-r,y1,z1}};
        double b5[4][3]={{x1+r,y0,z0},{x1+r,y1,z0},{x1+r,y1,z1},{x1+r,y0,z1}};
        s_tri_quad(acc,b0[0],b0[1],b0[2],b0[3],0,0); s_tri_quad(acc,b1[0],b1[1],b1[2],b1[3],1,0);
        s_tri_quad(acc,b2[0],b2[1],b2[2],b2[3],2,0); s_tri_quad(acc,b3[0],b3[1],b3[2],b3[3],3,0);
        s_tri_quad(acc,b4[0],b4[1],b4[2],b4[3],4,0); s_tri_quad(acc,b5[0],b5[1],b5[2],b5[3],5,0);
        /* 12 quarter-cylinders */
        double xs[2]={x0,x1}, ys[2]={y0,y1}, zs[2]={z0,z1}, sgn[2]={-1.0,1.0};
        uint32_t fid = 6u;
        for (int ix=0;ix<2;ix++) for (int iy=0;iy<2;iy++) {
            double o0[3]={xs[ix],ys[iy],z0}, o1[3]={xs[ix],ys[iy],z1}, u[3]={sgn[ix],0,0}, v[3]={0,sgn[iy],0};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        for (int iy=0;iy<2;iy++) for (int iz=0;iz<2;iz++) {
            double o0[3]={x0,ys[iy],zs[iz]}, o1[3]={x1,ys[iy],zs[iz]}, u[3]={0,sgn[iy],0}, v[3]={0,0,sgn[iz]};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        for (int ix=0;ix<2;ix++) for (int iz=0;iz<2;iz++) {
            double o0[3]={xs[ix],y0,zs[iz]}, o1[3]={xs[ix],y1,zs[iz]}, u[3]={sgn[ix],0,0}, v[3]={0,0,sgn[iz]};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        /* 8 corner octant spheres */
        for (int ix=0;ix<2;ix++) for (int iy=0;iy<2;iy++) for (int iz=0;iz<2;iz++) {
            double c[3]={xs[ix],ys[iy],zs[iz]};
            s_tri_fillet_octant(acc, c, r, sgn[ix], sgn[iy], sgn[iz], n, fid++);
        }
        return;
    }

    if (f->box.mode == BREP_VKFILLET_MODE_FILLET1) {
        double cx = x1 - r, cz = z1 - r;
        /* Bottom, top, -X, +X planar quads */
        double fb[4][3]={{x0,y0,z0},{x0,y1,z0},{x1,y1,z0},{x1,y0,z0}};
        double ft[4][3]={{x0,y0,z1},{cx,y0,z1},{cx,y1,z1},{x0,y1,z1}};
        double fl[4][3]={{x0,y1,z0},{x0,y0,z0},{x0,y0,z1},{x0,y1,z1}};
        double fr[4][3]={{x1,y0,z0},{x1,y1,z0},{x1,y1,cz},{x1,y0,cz}};
        s_tri_quad(acc,fb[0],fb[1],fb[2],fb[3],0,0); s_tri_quad(acc,ft[0],ft[1],ft[2],ft[3],1,0);
        s_tri_quad(acc,fl[0],fl[1],fl[2],fl[3],4,0); s_tri_quad(acc,fr[0],fr[1],fr[2],fr[3],5,0);
        /* -Y (y=y0) and +Y (y=y1) rounded-corner faces fanned cleanly from (x0,y,z0) */
        for (int side = 0; side < 2; side++) {
            double y = side ? y1 : y0;
            uint32_t fid = side ? 3u : 2u;
            double piv[3] = { x0, y, z0 }, p_br[3] = { x1, y, z0 }, p_tl[3] = { x0, y, z1 };
            double p_tr1[3] = { x1, y, cz }, p_tr2[3] = { cx, y, z1 };
            if (!side) {
                s_tri_push(acc, piv, p_br, p_tr1, fid);
                s_tri_push(acc, piv, p_tr2, p_tl, fid);
            } else {
                s_tri_push(acc, piv, p_tr1, p_br, fid);
                s_tri_push(acc, piv, p_tl, p_tr2, fid);
            }
            for (uint32_t i = 0; i < n; i++) {
                double a0 = 0.5 * kPi * (double)i / (double)n;
                double a1 = 0.5 * kPi * (double)(i + 1u) / (double)n;
                double q0[3] = { cx + r*cos(a0), y, cz + r*sin(a0) };
                double q1[3] = { cx + r*cos(a1), y, cz + r*sin(a1) };
                if (!side) s_tri_push(acc, piv, q0, q1, fid);
                else       s_tri_push(acc, piv, q1, q0, fid);
            }
        }
        /* +X/+Z quarter-cylinder fillet */
        double o0[3]={cx,y0,cz}, o1[3]={cx,y1,cz}, u[3]={1,0,0}, v[3]={0,0,1};
        s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, 6u);
        return;
    }

    if (f->box.mode == BREP_VKFILLET_MODE_FILLET4TOP) {
        double ax0 = x0 + r, ax1 = x1 - r, ay0 = y0 + r, ay1 = y1 - r, az1 = z1 - r;
        double mx = 0.5*(x0 + x1), my = 0.5*(y0 + y1);
        /* Bottom rounded-rectangle at z=z0 (normal -Z) */
        double bc[3] = { mx, my, z0 };
        double bxs[4]={ax1,ax0,ax0,ax1}, bys[4]={ay1,ay1,ay0,ay0};
        double a_st[4]={0.0, 0.5*kPi, kPi, 1.5*kPi};
        double prev[3] = { ax1 + r, ay1, z0 };
        for (int c = 0; c < 4; c++) {
            for (uint32_t i = 0; i <= n; i++) {
                double ang = a_st[c] + 0.5 * kPi * (double)i / (double)n;
                double cur[3] = { bxs[c] + r*cos(ang), bys[c] + r*sin(ang), z0 };
                if (c > 0 || i > 0) s_tri_push(acc, bc, cur, prev, 0u);
                memcpy(prev, cur, sizeof(prev));
            }
        }
        double pclose[3] = { ax1 + r, ay1, z0 };
        s_tri_push(acc, bc, pclose, prev, 0u);

        /* Top flat + 4 side flat quads */
        double ft[4][3]={{ax0,ay0,z1},{ax1,ay0,z1},{ax1,ay1,z1},{ax0,ay1,z1}};
        double f2[4][3]={{ax0,y0,z0},{ax1,y0,z0},{ax1,y0,az1},{ax0,y0,az1}};
        double f3[4][3]={{ax1,y1,z0},{ax0,y1,z0},{ax0,y1,az1},{ax1,y1,az1}};
        double f4[4][3]={{x0,ay1,z0},{x0,ay0,z0},{x0,ay0,az1},{x0,ay1,az1}};
        double f5[4][3]={{x1,ay0,z0},{x1,ay1,z0},{x1,ay1,az1},{x1,ay0,az1}};
        s_tri_quad(acc,ft[0],ft[1],ft[2],ft[3],1,0);
        s_tri_quad(acc,f2[0],f2[1],f2[2],f2[3],2,0); s_tri_quad(acc,f3[0],f3[1],f3[2],f3[3],3,0);
        s_tri_quad(acc,f4[0],f4[1],f4[2],f4[3],4,0); s_tri_quad(acc,f5[0],f5[1],f5[2],f5[3],5,0);

        /* 4 vertical Z quarter-cylinders (z0..az1) */
        double xs[2]={ax0,ax1}, ys[2]={ay0,ay1}, sgn[2]={-1.0,1.0};
        uint32_t fid = 6u;
        for (int ix=0;ix<2;ix++) for (int iy=0;iy<2;iy++) {
            double o0[3]={xs[ix],ys[iy],z0}, o1[3]={xs[ix],ys[iy],az1}, u[3]={sgn[ix],0,0}, v[3]={0,sgn[iy],0};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        /* 4 top horizontal quarter-cylinders */
        for (int iy=0;iy<2;iy++) {
            double o0[3]={ax0,ys[iy],az1}, o1[3]={ax1,ys[iy],az1}, u[3]={0,sgn[iy],0}, v[3]={0,0,1};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        for (int ix=0;ix<2;ix++) {
            double o0[3]={xs[ix],ay0,az1}, o1[3]={xs[ix],ay1,az1}, u[3]={sgn[ix],0,0}, v[3]={0,0,1};
            s_tri_fillet_qcyl(acc, o0, o1, u, v, r, n, fid++);
        }
        /* 4 top corner octant spheres */
        for (int ix=0;ix<2;ix++) for (int iy=0;iy<2;iy++) {
            double c[3]={xs[ix],ys[iy],az1};
            s_tri_fillet_octant(acc, c, r, sgn[ix], sgn[iy], 1.0, n, fid++);
        }
    }
}

static void s_tri_analytic_shell(PybsTriAcc *acc, const PybsAnalyticShell *a, uint32_t segs) {
    static const double kPi = 3.14159265358979323846;
    uint32_t n = (segs < 4u) ? 4u : ((segs > 64u) ? 64u : segs);

    if (a->preset_tag == 0u) {
        /* Direct primitive: Sphere or Cylinder */
        if (a->n_surfs == 1u && a->surfs[0].kind == BREP_VKAB_SURF_SPHERE) {
            s_tri_sphere_uv(acc, (double)a->surfs[0].cx, (double)a->surfs[0].cy,
                            (double)a->surfs[0].cz, (double)a->surfs[0].r1, n, 0u, 0);
            return;
        }
        if (a->n_surfs >= 3u && a->surfs[2].kind == BREP_VKAB_SURF_CYLINDER) {
            s_tri_cyl_z(acc, (double)a->surfs[2].cx, (double)a->surfs[2].cy,
                        (double)a->surfs[0].cz, (double)a->surfs[1].cz,
                        (double)a->surfs[2].r1, n, 0u);
            return;
        }
    }

    if (a->preset_tag == 1u) {
        /* Steinmetz Bicylinder (CylX ∩ CylY, R=p0): 4 curved cylindrical patches! */
        double R = (double)a->p0;
        uint32_t np = 2u * n, ns = n;
        for (int face = 0; face < 4; face++) {
            /* face 0: CylX y>0, face 1: CylX y<0, face 2: CylY x>0, face 3: CylY x<0 */
            double sgn = (face & 1) ? -1.0 : 1.0;
            int is_cy = (face >= 2);
            for (uint32_t i = 0; i < np; i++) {
                double ph0 = -0.5 * kPi + kPi * (double)i / (double)np;
                double ph1 = -0.5 * kPi + kPi * (double)(i + 1u) / (double)np;
                double r0 = (i == 0u) ? 0.0 : (R * cos(ph0));
                double z0 = (i == 0u) ? -R  : (R * sin(ph0));
                double r1 = (i + 1u == np) ? 0.0 : (R * cos(ph1));
                double z1 = (i + 1u == np) ? R   : (R * sin(ph1));
                int flip = (!is_cy) ? ((sgn > 0.0) ? 1 : 0) : ((sgn > 0.0) ? 0 : 1);
                for (uint32_t j = 0; j < ns; j++) {
                    double u0 = -1.0 + 2.0 * (double)j / (double)ns;
                    double u1 = -1.0 + 2.0 * (double)(j + 1u) / (double)ns;
                    double q00[3], q10[3], q11[3], q01[3];
                    if (!is_cy) {
                        /* y = sgn * r, x = u * r, z = z */
                        q00[0]=u0*r0; q00[1]=sgn*r0; q00[2]=z0;
                        q10[0]=u1*r0; q10[1]=sgn*r0; q10[2]=z0;
                        q11[0]=u1*r1; q11[1]=sgn*r1; q11[2]=z1;
                        q01[0]=u0*r1; q01[1]=sgn*r1; q01[2]=z1;
                    } else {
                        /* x = sgn * r, y = u * r, z = z */
                        q00[0]=sgn*r0; q00[1]=u0*r0; q00[2]=z0;
                        q10[0]=sgn*r0; q10[1]=u1*r0; q10[2]=z0;
                        q11[0]=sgn*r1; q11[1]=u1*r1; q11[2]=z1;
                        q01[0]=sgn*r1; q01[1]=u0*r1; q01[2]=z1;
                    }
                    if (i == 0u) {
                        if (!flip) s_tri_push(acc, q00, q11, q01, (uint32_t)face);
                        else       s_tri_push(acc, q00, q01, q11, (uint32_t)face);
                    } else if (i + 1u == np) {
                        if (!flip) s_tri_push(acc, q00, q10, q11, (uint32_t)face);
                        else       s_tri_push(acc, q00, q11, q10, (uint32_t)face);
                    } else {
                        s_tri_quad(acc, q00, q10, q11, q01, (uint32_t)face, flip);
                    }
                }
            }
        }
        return;
    }

    if (a->preset_tag == 2u) {
        /* Sphere-in-Box hollow cavity: outer box outward + inner sphere INWARD! */
        s_tri_push_bbox_box(acc, a->bbox, 0u);
        s_tri_sphere_uv(acc, 0.0, 0.0, 0.0, (double)a->p1, n, 6u, 1);
        return;
    }

    if (a->preset_tag == 3u) {
        /* Concentric Hollow Sphere: outer sphere outward + inner sphere INWARD! */
        s_tri_sphere_uv(acc, 0.0, 0.0, 0.0, (double)a->p0, n, 0u, 0);
        s_tri_sphere_uv(acc, 0.0, 0.0, 0.0, (double)a->p1, n, 8u, 1);
        return;
    }

    if (a->preset_tag == 4u) {
        /* Sphere(20) - Torus(21,13): top/bottom spherical caps (lat in [asin(12/20), pi/2]) + inward torus throat */
        uint32_t nlon = 4u * n, nlat = n;
        double lat_c = asin(12.0 / 20.0);
        for (int is_bot = 0; is_bot < 2; is_bot++) {
            for (uint32_t i = 0; i < nlat; i++) {
                double th0 = lat_c + (0.5*kPi - lat_c)*(double)i/(double)nlat;
                double th1 = lat_c + (0.5*kPi - lat_c)*(double)(i+1u)/(double)nlat;
                if (is_bot) { th0 = -th0; th1 = -th1; }
                double ct0 = cos(th0), st0 = sin(th0);
                double ct1 = (i + 1u == nlat) ? 0.0 : cos(th1);
                double st1 = (i + 1u == nlat) ? (is_bot ? -1.0 : 1.0) : sin(th1);
                for (uint32_t j = 0; j < nlon; j++) {
                    double ph0=2.0*kPi*(double)j/(double)nlon, ph1=2.0*kPi*(double)(j+1u)/(double)nlon;
                    double p00[3]={20*ct0*cos(ph0),20*ct0*sin(ph0),20*st0};
                    double p10[3]={20*ct0*cos(ph1),20*ct0*sin(ph1),20*st0};
                    double p11[3]={20*ct1*cos(ph1),20*ct1*sin(ph1),20*st1};
                    double p01[3]={20*ct1*cos(ph0),20*ct1*sin(ph0),20*st1};
                    if (i + 1u == nlat) {
                        if (!is_bot) s_tri_push(acc, p00, p10, p11, 0u);
                        else         s_tri_push(acc, p00, p11, p10, 4u);
                    } else {
                        s_tri_quad(acc, p00, p10, p11, p01, is_bot ? 4u : 0u, is_bot);
                    }
                }
            }
        }
        /* Inner toroidal throat: v in [-asin(12/13), +asin(12/13)], rho = 21 - 13*cos(v), z = 13*sin(v) */
        double vc = asin(12.0 / 13.0);
        for (uint32_t i = 0; i < nlat; i++) {
            double v0 = -vc + 2.0*vc*(double)i/(double)nlat;
            double v1 = -vc + 2.0*vc*(double)(i+1u)/(double)nlat;
            double r0 = 21.0 - 13.0*cos(v0), z0 = 13.0*sin(v0);
            double r1 = 21.0 - 13.0*cos(v1), z1 = 13.0*sin(v1);
            for (uint32_t j = 0; j < nlon; j++) {
                double ph0=2.0*kPi*(double)j/(double)nlon, ph1=2.0*kPi*(double)(j+1u)/(double)nlon;
                double p00[3]={r0*cos(ph0),r0*sin(ph0),z0}, p10[3]={r0*cos(ph1),r0*sin(ph1),z0};
                double p11[3]={r1*cos(ph1),r1*sin(ph1),z1}, p01[3]={r1*cos(ph0),r1*sin(ph0),z1};
                /* Outward from solid = radially outward (+rho) */
                s_tri_quad(acc, p00, p10, p11, p01, 8u, 0);
            }
        }
        return;
    }

    if (a->preset_tag == 5u) {
        /* Cone-Cylinder intersection: bottom disk + cyl [0,z_mid] + cone frustum [z_mid,z_top] + top disk */
        double Rc = (double)a->p0, zm = (double)a->p1, zt = (double)a->p2, rt = Rc - (zt - zm);
        uint32_t nseg = 4u * n;
        double cb[3]={0,0,0}, ct[3]={0,0,zt};
        for (uint32_t i = 0; i < nseg; i++) {
            double a0=2.0*kPi*(double)i/(double)nseg, a1=2.0*kPi*(double)(i+1u)/(double)nseg;
            double b0[3]={Rc*cos(a0),Rc*sin(a0),0},  b1[3]={Rc*cos(a1),Rc*sin(a1),0};
            double m0[3]={Rc*cos(a0),Rc*sin(a0),zm}, m1[3]={Rc*cos(a1),Rc*sin(a1),zm};
            double t0[3]={rt*cos(a0),rt*sin(a0),zt}, t1[3]={rt*cos(a1),rt*sin(a1),zt};
            s_tri_push(acc, cb, b1, b0, 0u);
            s_tri_quad(acc, b0, b1, m1, m0, 2u, 0);
            s_tri_quad(acc, m0, m1, t1, t0, 4u, 0);
            s_tri_push(acc, ct, t0, t1, 1u);
        }
        return;
    }

    if (a->preset_tag == 6u) {
        /* Oblique (7,24,25) Plane-Cylinder ELLIPSE: Re=4.8, Z(theta) = 10 + 1.4*cos(theta) */
        const double Re = 4.8, Ae = 1.4, Z0 = 10.0;
        uint32_t nseg = 4u * n;
        double cb[3]={0,0,0}, ct[3]={0,0,Z0};
        for (uint32_t i = 0; i < nseg; i++) {
            double a0=2.0*kPi*(double)i/(double)nseg, a1=2.0*kPi*(double)(i+1u)/(double)nseg;
            double b0[3]={Re*cos(a0),Re*sin(a0),0}, b1[3]={Re*cos(a1),Re*sin(a1),0};
            double t0[3]={Re*cos(a0),Re*sin(a0),Z0+Ae*cos(a0)};
            double t1[3]={Re*cos(a1),Re*sin(a1),Z0+Ae*cos(a1)};
            s_tri_push(acc, cb, b1, b0, 0u);
            s_tri_quad(acc, b0, b1, t1, t0, 2u, 0);
            s_tri_push(acc, ct, t0, t1, 1u);
        }
        return;
    }
}

/* ============================================================================
 * 3. Polyhedral Earclip Helper (Common w==1 Rescale + Fail-Closed on Any Face)
 * ============================================================================ */

static int s_earclip_poly_face(const PybsPolyShell *p, uint64_t f,
                               uint64_t **out_v0, uint64_t **out_v1, uint64_t **out_v2,
                               uint64_t *out_ntris) {
    *out_v0 = *out_v1 = *out_v2 = NULL; *out_ntris = 0ULL;
    const VkPolyFace *fc = &p->faces[f];
    const VkPolySurf *sf = &p->surfs[fc->surf_id];
    int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2;
    if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
    int64_t aa = llabs(pa), ab = llabs(pb), ac = llabs(pc);
    uint64_t proj = (ac >= aa && ac >= ab) ? (pc > 0 ? 0ULL : 1ULL)
                  : (ab >= aa && ab > ac)  ? (pb > 0 ? 2ULL : 3ULL)
                                           : (pa > 0 ? 4ULL : 5ULL);
    static const int ku[6] = { 0,1,2,0,1,2 }, kv[6] = { 1,0,0,2,2,1 };

    uint64_t tot_pts = 0ULL;
    for (uint64_t li = 0; li < fc->n_loops; li++) tot_pts += p->loops[fc->first_loop + li].n_hes;
    if (tot_pts < 3ULL || fc->n_loops == 0ULL) return 0;

    VkPolyPt2   *pts  = (VkPolyPt2 *)calloc((size_t)tot_pts + 4u, sizeof(VkPolyPt2));
    uint64_t    *vids = (uint64_t *)calloc((size_t)tot_pts + 4u, sizeof(uint64_t));
    VkPolyLoop2 *lps  = (VkPolyLoop2 *)calloc((size_t)fc->n_loops + 2u, sizeof(VkPolyLoop2));
    uint64_t rcap = tot_pts + 2ULL * fc->n_loops + 32ULL;
    uint64_t *ring = (uint64_t *)calloc((size_t)rcap, sizeof(uint64_t));
    uint64_t *ho   = (uint64_t *)calloc((size_t)fc->n_loops + 8u, sizeof(uint64_t));
    uint64_t *hr   = (uint64_t *)calloc((size_t)fc->n_loops + 8u, sizeof(uint64_t));
    VkPolyTri2 *tris = (VkPolyTri2 *)calloc((size_t)rcap + 16u, sizeof(VkPolyTri2));
    int ok = 0;
    if (pts && vids && lps && ring && ho && hr && tris) {
        uint64_t idx = 0ULL;
        for (uint64_t li = 0; li < fc->n_loops; li++) {
            const VkPolyLoop *lp = &p->loops[fc->first_loop + li];
            lps[li] = (VkPolyLoop2){ idx, lp->n_hes };
            uint64_t cur = lp->first_he;
            for (uint64_t hk = 0; hk < lp->n_hes; hk++, cur = p->hes[cur].next) {
                uint64_t vid = p->hes[cur].v0;
                const VkPolyVert *v = &p->verts[vid];
                int64_t c3[3] = { v->x, v->y, v->z };
                pts[idx] = (VkPolyPt2){ c3[ku[proj]], c3[kv[proj]] };
                vids[idx++] = vid;
            }
        }
        VkPolyEarOut eo = { ring, rcap, ho, hr, fc->n_loops + 8ULL, tris, rcap + 16ULL, 0ULL, 0LL, 0ULL };
        s_bump(PYBS_FAM_VKERNEL_POLY);
        if (leanqbe_brep_vk_bridge_and_earclip_face(pts, idx, lps, fc->n_loops, &eo) == BREP_OK && eo.n_tris > 0ULL) {
            uint64_t *rv0 = (uint64_t *)malloc((size_t)eo.n_tris * sizeof(uint64_t));
            uint64_t *rv1 = (uint64_t *)malloc((size_t)eo.n_tris * sizeof(uint64_t));
            uint64_t *rv2 = (uint64_t *)malloc((size_t)eo.n_tris * sizeof(uint64_t));
            if (rv0 && rv1 && rv2) {
                for (uint64_t t = 0; t < eo.n_tris; t++) {
                    rv0[t] = vids[tris[t].i0];
                    rv1[t] = vids[tris[t].i1];
                    rv2[t] = vids[tris[t].i2];
                }
                *out_v0 = rv0; *out_v1 = rv1; *out_v2 = rv2; *out_ntris = eo.n_tris;
                ok = 1;
            } else {
                free(rv0); free(rv1); free(rv2);
            }
        }
    }
    free(pts); free(vids); free(lps); free(ring); free(ho); free(hr); free(tris);
    return ok;
}

#endif /* PYBREP_BRIDGE_STRICT_MESH_INC */
