#include "cag_bridge.h"
#include <cmath>
#include <cstdio>

namespace SolveSpace {

u64 CagOpFromSolveSpace(SSurface::CombineAs op) {
    switch (op) {
        case SSurface::CombineAs::UNION:        return BREP_OP_UNION;
        case SSurface::CombineAs::INTERSECTION: return BREP_OP_INTERSECTION;
        case SSurface::CombineAs::DIFFERENCE:   return BREP_OP_DIFFERENCE;
    }
    return BREP_OP_UNION;
}

CagShell CagMakeBox(i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1) {
    CagShell c;
    brep_make_box_i64(&c.sh, x0, y0, z0, x1, y1, z1);
    c.initialized = true;
    return c;
}

CagShell CagMakeBoxExactF64(double x0, double y0, double z0, double x1, double y1, double z1) {
    CagShell c;
    brep_make_box_f64_exact(&c.sh, x0, y0, z0, x1, y1, z1);
    c.initialized = true;
    return c;
}

CagShell CagMakeBoxRat(i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
                       i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d) {
    CagShell c;
    BrepBigRat rx0, ry0, rz0, rx1, ry1, rz1;
    br_init(&rx0); br_init(&ry0); br_init(&rz0);
    br_init(&rx1); br_init(&ry1); br_init(&rz1);
    br_set_i64(&rx0, x0n, x0d); br_set_i64(&ry0, y0n, y0d); br_set_i64(&rz0, z0n, z0d);
    br_set_i64(&rx1, x1n, x1d); br_set_i64(&ry1, y1n, y1d); br_set_i64(&rz1, z1n, z1d);
    brep_make_box_rat(&c.sh, rx0, ry0, rz0, rx1, ry1, rz1);
    c.initialized = true;
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0);
    br_clear(&rx1); br_clear(&ry1); br_clear(&rz1);
    return c;
}

CagShell CagMakeExtrudedPolyZ(const i64 *xs, const i64 *ys, u32 n_verts, i64 z0, i64 z1) {
    CagShell c;
    brep_make_extruded_poly_z_i64(&c.sh, xs, ys, n_verts, z0, z1);
    c.initialized = true;
    return c;
}

static u32 deg_of_nf(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3) return 2;
    return 4;
}

CagShell CagMakeCylinderZ(BrepNfKind nf_kind, i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i32 phase_deg_mul_15) {
    CagShell c;
    u32 d = deg_of_nf(nf_kind);
    BrepNfElem ecx, ecy, ez0, ez1, er, cp, sp;
    nfe_init(&ecx, d); nfe_init(&ecy, d); nfe_init(&ez0, d); nfe_init(&ez1, d);
    nfe_init(&er, d); nfe_init(&cp, d); nfe_init(&sp, d);
    nfe_set_i64(&ecx, d, cx, 1); nfe_set_i64(&ecy, d, cy, 1);
    nfe_set_i64(&ez0, d, z0, 1); nfe_set_i64(&ez1, d, z1, 1);
    nfe_set_i64(&er, d, r, 1);
    brep_exact_angle_trig(nf_kind, phase_deg_mul_15, &cp, &sp);
    brep_make_cyl_z_nf(&c.sh, nf_kind, ecx, ecy, ez0, ez1, er, cp, sp);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeCylinderZNf(BrepNfKind nf_kind, const BrepNfElem &cx, const BrepNfElem &cy,
                            i64 z0, i64 z1, const BrepNfElem &r, i32 phase_deg_mul_15) {
    CagShell c;
    u32 d = deg_of_nf(nf_kind);
    BrepNfElem ez0, ez1, cp, sp;
    nfe_init(&ez0, d); nfe_init(&ez1, d); nfe_init(&cp, d); nfe_init(&sp, d);
    nfe_set_i64(&ez0, d, z0, 1); nfe_set_i64(&ez1, d, z1, 1);
    brep_exact_angle_trig(nf_kind, phase_deg_mul_15, &cp, &sp);
    brep_make_cyl_z_nf(&c.sh, nf_kind, cx, cy, ez0, ez1, r, cp, sp);
    c.initialized = true;
    nfe_clear(&ez0); nfe_clear(&ez1); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeCylinderZCayley(i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i64 cayley_num, i64 cayley_den) {
    CagShell c;
    BrepNfElem ecx, ecy, ez0, ez1, er, cp, sp;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ez0, 1); nfe_init(&ez1, 1);
    nfe_init(&er, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ez0, 1, z0, 1); nfe_set_i64(&ez1, 1, z1, 1);
    nfe_set_i64(&er, 1, r, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &cp, &sp);
    br_clear(&t);
    brep_make_cyl_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er, cp, sp);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeSphere(i64 cx, i64 cy, i64 cz, i64 r) {
    CagShell c;
    BrepNfElem ecx, ecy, ecz, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ecz, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ecz, 1, cz, 1); nfe_set_i64(&er, 1, r, 1);
    brep_make_sphere_nf(&c.sh, BREP_NF_Q, ecx, ecy, ecz, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ecz); nfe_clear(&er);
    return c;
}

CagShell CagMakeSphereRat(i64 cxn, i64 cxd, i64 cyn, i64 cyd, i64 czn, i64 czd, i64 rn, i64 rd) {
    CagShell c;
    BrepNfElem ecx, ecy, ecz, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ecz, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cxn, cxd); nfe_set_i64(&ecy, 1, cyn, cyd);
    nfe_set_i64(&ecz, 1, czn, czd); nfe_set_i64(&er, 1, rn, rd);
    brep_make_sphere_nf(&c.sh, BREP_NF_Q, ecx, ecy, ecz, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ecz); nfe_clear(&er);
    return c;
}

CagShell CagMakeTorus(i64 R, i64 r) {
    CagShell c;
    BrepNfElem eR, er;
    nfe_init(&eR, 1); nfe_init(&er, 1);
    nfe_set_i64(&eR, 1, R, 1); nfe_set_i64(&er, 1, r, 1);
    brep_make_torus_nf(&c.sh, BREP_NF_Q, eR, er);
    c.initialized = true;
    nfe_clear(&eR); nfe_clear(&er);
    return c;
}

CagShell CagMakeCone(i64 cx, i64 cy, i64 z_base, i64 z_apex, i64 r_base) {
    CagShell c;
    BrepNfElem ecx, ecy, ezb, eza, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ezb, 1); nfe_init(&eza, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ezb, 1, z_base, 1); nfe_set_i64(&eza, 1, z_apex, 1);
    nfe_set_i64(&er, 1, r_base, 1);
    brep_make_cone_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ezb, eza, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ezb); nfe_clear(&eza); nfe_clear(&er);
    return c;
}

CagShell CagMakeHyperboloid(i64 cx, i64 cy, i64 z0, i64 z1, i64 r0,
                            i64 slope_num, i64 slope_den, i64 r_bot, i64 r_top) {
    CagShell c;
    BrepNfElem ecx, ecy, ez0, ez1, er0, esl, erb, ert;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ez0, 1); nfe_init(&ez1, 1);
    nfe_init(&er0, 1); nfe_init(&esl, 1); nfe_init(&erb, 1); nfe_init(&ert, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ez0, 1, z0, 1); nfe_set_i64(&ez1, 1, z1, 1);
    nfe_set_i64(&er0, 1, r0, 1); nfe_set_i64(&esl, 1, slope_num, slope_den);
    nfe_set_i64(&erb, 1, r_bot, 1); nfe_set_i64(&ert, 1, r_top, 1);
    brep_make_hyperboloid_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er0, esl, erb, ert);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er0); nfe_clear(&esl); nfe_clear(&erb); nfe_clear(&ert);
    return c;
}

CagShell CagTransformAxisAngle(const CagShell &in, BrepNfKind dst_nf,
                               int axis_idx, i32 deg_mul_15,
                               i64 tx, i64 ty, i64 tz) {
    CagShell out;
    u32 d = deg_of_nf(dst_nf);
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, d); nfe_init(&sa, d); nfe_init(&nsa, d);
    brep_exact_angle_trig(dst_nf, deg_mul_15, &ca, &sa);
    nfe_neg(&nsa, &sa);
    if (axis_idx == 0) { /* X axis */
        nfe_copy(&rot[1][1], &ca);  nfe_copy(&rot[1][2], &nsa);
        nfe_copy(&rot[2][1], &sa);  nfe_copy(&rot[2][2], &ca);
    } else if (axis_idx == 1) { /* Y axis */
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][2], &sa);
        nfe_copy(&rot[2][0], &nsa); nfe_copy(&rot[2][2], &ca);
    } else { /* Z axis */
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][1], &nsa);
        nfe_copy(&rot[1][0], &sa);  nfe_copy(&rot[1][1], &ca);
    }
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, tx, 1); nfe_set_i64(&tr.y, d, ty, 1); nfe_set_i64(&tr.z, d, tz, 1);

    brep_shell_transform_nf(&out.sh, &in.sh, dst_nf, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagTransformCayleyZ(const CagShell &in, i64 cayley_num, i64 cayley_den) {
    CagShell out;
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], 1);
            nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, 1); nfe_init(&sa, 1); nfe_init(&nsa, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
    br_clear(&t);
    nfe_neg(&nsa, &sa);
    nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][1], &nsa);
    nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);

    BrepVec3Nf tr;
    nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    brep_shell_transform_nf(&out.sh, &in.sh, BREP_NF_Q, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagTransformCayleyX(const CagShell &in, i64 cayley_num, i64 cayley_den) {
    CagShell out;
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], 1);
            nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, 1); nfe_init(&sa, 1); nfe_init(&nsa, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
    br_clear(&t);
    nfe_neg(&nsa, &sa);
    nfe_copy(&rot[1][1], &ca); nfe_copy(&rot[1][2], &nsa);
    nfe_copy(&rot[2][1], &sa); nfe_copy(&rot[2][2], &ca);

    BrepVec3Nf tr;
    nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    brep_shell_transform_nf(&out.sh, &in.sh, BREP_NF_Q, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagAssemble(const CagShell &a, const CagShell &b) {
    CagShell out;
    brep_shell_assemble(&out.sh, &a.sh, &b.sh);
    out.initialized = true;
    return out;
}

CagShell CagMakeDisjointArray(int nx, int ny, i64 xoff) {
    CagShell acc;
    brep_shell_init(&acc.sh, BREP_NF_Q);
    acc.initialized = true;
    for (int ix = 0; ix < nx; ix++) {
        for (int iy = 0; iy < ny; iy++) {
            CagShell b = CagMakeBox(xoff + ix * 12, iy * 12, 0,
                                    xoff + ix * 12 + 10, iy * 12 + 10, 10);
            CagShell nxt;
            brep_shell_assemble(&nxt.sh, &acc.sh, &b.sh);
            nxt.initialized = true;
            acc = std::move(nxt);
        }
    }
    return acc;
}

static inline u64 f64_bits_cpp(double d) {
    u64 u = 0;
    std::memcpy(&u, &d, 8);
    return u;
}

// Mode B: Live SolveSpace SShell ingestion + Kernel-Verified x86-64 2-ULP Fingerprint Guard
// Recognizes & certifies Plane/Box, Cylinder, Sphere, AND Torus live SolveSpace SShells!
bool CagImportFromSShell(SShell *ss, CagShell *out, int *n_recognized_quadrics, BrepCtx *ctx) {
    if (!ss || !out || ss->surface.n == 0) return false;
    if (n_recognized_quadrics) *n_recognized_quadrics = 0;
    Vector bmax = {VERY_NEGATIVE, VERY_NEGATIVE, VERY_NEGATIVE};
    Vector bmin = {VERY_POSITIVE, VERY_POSITIVE, VERY_POSITIVE};
    bool all_planes = true;
    int cyl_srfs = 0, deg22_srfs = 0;
    for (int i = 0; i < ss->surface.n; i++) {
        const SSurface *s = &ss->surface[i];
        Vector smax, smin;
        s->GetAxisAlignedBounding(&smax, &smin);
        smax.MakeMaxMin(&bmax, &bmin);
        smin.MakeMaxMin(&bmax, &bmin);
        if (s->degm != 1 || s->degn != 1) {
            all_planes = false;
            Vector ax, c, st, fn;
            double r = 0.0;
            if (s->IsCylinder(&ax, &c, &r, &st, &fn)) cyl_srfs++;
            else if (s->degm == 2 && s->degn == 2) deg22_srfs++;
        }
    }
    auto ulp2_ok = [&](double a, double b) -> bool {
        return brep_x64_f64_ulp_within_2(ctx, f64_bits_cpp(a), f64_bits_cpp(b)) == 1ULL;
    };

    /* 1. Axis-Aligned Plane / Box (6 degree-(1,1) planes) */
    if (all_planes && ss->surface.n == 6) {
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            for (int iu = 0; iu <= 1; iu++) {
                for (int iv = 0; iv <= 1; iv++) {
                    Vector p = s->ctrl[iu][iv];
                    bool x_ok = ulp2_ok(p.x, bmin.x) || ulp2_ok(p.x, bmax.x);
                    bool y_ok = ulp2_ok(p.y, bmin.y) || ulp2_ok(p.y, bmax.y);
                    bool z_ok = ulp2_ok(p.z, bmin.z) || ulp2_ok(p.z, bmax.z);
                    if (!x_ok || !y_ok || !z_ok) return false;
                }
            }
        }
        *out = CagMakeBoxExactF64(bmin.x, bmin.y, bmin.z, bmax.x, bmax.y, bmax.z);
        return true;
    }

    /* 2. Z-Cylinder (4 degree-(2,1)/(1,2) cylindrical quadrics + 2 planar caps) */
    if (cyl_srfs == 4 && ss->surface.n == 6) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y);
        double r = 0.5 * (bmax.x - bmin.x);
        double z0 = bmin.z, z1 = bmax.z;
        double r2 = r * r;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            if (s->degm == 1 && s->degn == 1) continue;
            int u_ends[2] = { 0, s->degm };
            int v_ends[2] = { 0, s->degn };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[u_ends[iu]][v_ends[iv]];
                    double rad2 = (p.x - cx)*(p.x - cx) + (p.y - cy)*(p.y - cy);
                    if (!ulp2_ok(rad2, r2)) return false;
                    if (!ulp2_ok(p.z, z0) && !ulp2_ok(p.z, z1)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = cyl_srfs;
        *out = CagMakeCylinderZ(BREP_NF_Q, (i64)std::llround(cx), (i64)std::llround(cy),
                                (i64)std::llround(z0), (i64)std::llround(z1),
                                (i64)std::llround(r), 0);
        return true;
    }

    /* 3. Sphere (8 degree-(2,2) octant patches from MakeFromRevolutionOf) */
    if (deg22_srfs == 8 && ss->surface.n == 8) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y), cz = 0.5 * (bmin.z + bmax.z);
        double r = 0.5 * (bmax.x - bmin.x);
        double r2 = r * r;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            int ends[2] = { 0, 2 };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[ends[iu]][ends[iv]];
                    double d2 = (p.x - cx)*(p.x - cx) + (p.y - cy)*(p.y - cy) + (p.z - cz)*(p.z - cz);
                    if (!ulp2_ok(d2, r2)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = deg22_srfs;
        *out = CagMakeSphere((i64)std::llround(cx), (i64)std::llround(cy),
                             (i64)std::llround(cz), (i64)std::llround(r));
        return true;
    }

    /* 4. Torus (16 degree-(2,2) biquadratic patches from MakeFromRevolutionOf) */
    if (deg22_srfs == 16 && ss->surface.n == 16) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y), cz = 0.5 * (bmin.z + bmax.z);
        double r_min = 0.5 * (bmax.z - bmin.z);
        double R_maj = 0.5 * (bmax.x - bmin.x) - r_min;
        if (R_maj <= r_min || r_min <= 0.0) return false;
        double r2 = r_min * r_min;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            int ends[2] = { 0, 2 };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[ends[iu]][ends[iv]];
                    double rho = std::hypot(p.x - cx, p.y - cy);
                    double dz = p.z - cz;
                    double minor_d2 = (rho - R_maj)*(rho - R_maj) + dz*dz;
                    if (!ulp2_ok(minor_d2, r2)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = deg22_srfs;
        CagShell tor = CagMakeTorus((i64)std::llround(R_maj), (i64)std::llround(r_min));
        i64 tx = (i64)std::llround(cx), ty = (i64)std::llround(cy), tz = (i64)std::llround(cz);
        if (tx != 0 || ty != 0 || tz != 0) {
            *out = CagTransformAxisAngle(tor, BREP_NF_Q, 2, 0, tx, ty, tz);
        } else {
            *out = std::move(tor);
        }
        return true;
    }

    return false;
}

u64 CagExportToSMesh(BrepCtx *ctx, const BrepShell *sh, SMesh *sm,
                     u32 curve_segs, double *signed_vol_out, bool *x64_watertight_out) {
    BrepMeshOut bm;
    u64 rc = brep_export_mesh(ctx, &bm, sh, curve_segs, 0);
    if (rc != BREP_OK) {
        brep_mesh_free(&bm);
        return rc;
    }
    u64 wt_rc = (bm.n_tris > 0u) ? brep_x64_verify_mesh_out_watertight(ctx, &bm) : BREP_OK;
    if (x64_watertight_out) *x64_watertight_out = (wt_rc == BREP_OK);
    if (signed_vol_out) *signed_vol_out = brep_mesh_signed_volume(&bm);
    STriMeta meta = {};
    meta.color = RGBi(180, 180, 180);
    for (u32 i = 0; i < bm.n_tris; i++) {
        const BrepTri &t = bm.tris[i];
        meta.face = t.face_id + 1u;
        STriangle st = {};
        st.meta = meta;
        st.a = Vector::From(t.a[0], t.a[1], t.a[2]);
        st.b = Vector::From(t.b[0], t.b[1], t.b[2]);
        st.c = Vector::From(t.c[0], t.c[1], t.c[2]);
        st.an = Vector::From(t.n[0], t.n[1], t.n[2]);
        st.bn = st.an;
        st.cn = st.an;
        sm->AddTriangle(&st);
    }
    brep_mesh_free(&bm);
    return BREP_OK;
}

// Export BrepShell back into SolveSpace SShell enforcing the >= 2-arc closed-loop split rule
// AND certifying every exported trimming loop LIVE via kernel-verified x86-64 check_export_loops!
bool CagExportToSShell(const BrepShell *sh, SShell *out, int *n_closed_loops_split, BrepCtx *ctx) {
    out->Clear();
    if (n_closed_loops_split) *n_closed_loops_split = 0;
    if (sh->n_faces == 0) return true;
    std::vector<BrepX64ExportLoop> x64_loops;

    // 1. Export every canonical GeomCurve into out->curve (splitting any single-curve closed loop into >= 2!)
    std::vector<std::vector<hSCurve>> gc_to_hsc(sh->n_gcurves);
    for (u32 i = 0; i < sh->n_gcurves; i++) {
        const BrepGeomCurve &gc = sh->gcurves[i];
        if (gc.is_pole || gc.n_pts < 2) continue;
        bool is_closed_single = (gc.v_start == gc.v_end && gc.n_pts >= 3);
        if (is_closed_single) {
            if (n_closed_loops_split) (*n_closed_loops_split)++;
            u32 mid = gc.n_pts / 2u;
            for (int half = 0; half < 2; half++) {
                u32 s0 = (half == 0) ? 0u : mid;
                u32 s1 = (half == 0) ? mid : (gc.n_pts - 1u);
                SCurve sc = {};
                sc.isExact = false;
                for (u32 k = s0; k <= s1; k++) {
                    SCurvePt pt = {};
                    pt.p = Vector::From(gc.pts_xyz[k*3+0], gc.pts_xyz[k*3+1], gc.pts_xyz[k*3+2]);
                    pt.vertex = (k == s0 || k == s1);
                    sc.pts.Add(&pt);
                }
                gc_to_hsc[i].push_back(out->curve.AddAndAssignId(&sc));
            }
        } else {
            SCurve sc = {};
            sc.isExact = (gc.n_pts == 2);
            if (sc.isExact) {
                sc.exact = SBezier::From(
                    Vector::From(gc.pts_xyz[0], gc.pts_xyz[1], gc.pts_xyz[2]),
                    Vector::From(gc.pts_xyz[3], gc.pts_xyz[4], gc.pts_xyz[5]));
            }
            for (u32 k = 0; k < gc.n_pts; k++) {
                SCurvePt pt = {};
                pt.p = Vector::From(gc.pts_xyz[k*3+0], gc.pts_xyz[k*3+1], gc.pts_xyz[k*3+2]);
                pt.vertex = (k == 0 || k == gc.n_pts - 1u);
                sc.pts.Add(&pt);
            }
            gc_to_hsc[i].push_back(out->curve.AddAndAssignId(&sc));
        }
    }

    // 2. Export every BrepFace as an exact positive-weight rational Bezier SSurface + STrimBys!
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace &f = sh->faces[fi];
        const BrepSurf &s = sh->surfs[f.surf_id];
        SSurface ss = {};
        ss.color = RGBi(180, 180, 180);
        ss.face = fi + 1u;

        Vector O = Vector::From(nfe_to_double(&sh->nf, &s.origin.x),
                                nfe_to_double(&sh->nf, &s.origin.y),
                                nfe_to_double(&sh->nf, &s.origin.z));
        Vector E1 = Vector::From(nfe_to_double(&sh->nf, &s.e1.x),
                                 nfe_to_double(&sh->nf, &s.e1.y),
                                 nfe_to_double(&sh->nf, &s.e1.z));
        Vector E2 = Vector::From(nfe_to_double(&sh->nf, &s.e2.x),
                                 nfe_to_double(&sh->nf, &s.e2.y),
                                 nfe_to_double(&sh->nf, &s.e2.z));
        Vector Ax = Vector::From(nfe_to_double(&sh->nf, &s.axis.x),
                                 nfe_to_double(&sh->nf, &s.axis.y),
                                 nfe_to_double(&sh->nf, &s.axis.z));

        if (s.kind == BREP_SURF_PLANE) {
            ss = SSurface::FromPlane(O, E1, E2);
        } else if (s.kind == BREP_SURF_CYLINDER) {
            double R = nfe_to_double(&sh->nf, &s.r_major);
            double z0 = nfe_to_double(&sh->nf, &s.z0), z1 = nfe_to_double(&sh->nf, &s.z1);
            ss.degm = 2; ss.degn = 1;
            Vector cu[3] = { O.Plus(E1.ScaledBy(R)), O.Plus(E1.Plus(E2).ScaledBy(R)), O.Plus(E2.ScaledBy(R)) };
            double w[3] = { 1.0, 1.0, 2.0 }; // Pure-Q stereographic positive integer weights (1, 1, 2)!
            for (int i = 0; i < 3; i++) {
                ss.ctrl[i][0] = cu[i].Plus(Ax.ScaledBy(z0)); ss.weight[i][0] = w[i];
                ss.ctrl[i][1] = cu[i].Plus(Ax.ScaledBy(z1)); ss.weight[i][1] = w[i];
            }
        } else if (s.kind == BREP_SURF_SPHERE) {
            double R = nfe_to_double(&sh->nf, &s.r_major);
            ss.degm = 2; ss.degn = 2;
            double wu[3] = { 1.0, 1.0, 2.0 }, wv[3] = { 1.0, 1.0, 2.0 };
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double rv_p[3] = {0, 1, 1}, av_p[3] = {-1, -1, 0};
            if (s.hemi == 1) { rv_p[0]=1; rv_p[1]=1; rv_p[2]=0; av_p[0]=0; av_p[1]=1; av_p[2]=1; }
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 3; j++) {
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(R*rv_p[j]*cu_p[i]))
                                     .Plus(E2.ScaledBy(R*rv_p[j]*su_p[i]))
                                     .Plus(Ax.ScaledBy(R*av_p[j]));
                    ss.weight[i][j] = wu[i] * wv[j];
                }
            }
        } else if (s.kind == BREP_SURF_CONE) {
            double k = nfe_to_double(&sh->nf, &s.r_major);
            double z0 = nfe_to_double(&sh->nf, &s.z0), z1 = nfe_to_double(&sh->nf, &s.z1);
            double r0 = k * z0, r1 = k * z1;
            ss.degm = 2; ss.degn = 1;
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double w[3] = { 1.0, 1.0, 2.0 };
            for (int i = 0; i < 3; i++) {
                Vector dir = E1.ScaledBy(cu_p[i]).Plus(E2.ScaledBy(su_p[i]));
                ss.ctrl[i][0] = O.Plus(dir.ScaledBy(r0)).Plus(Ax.ScaledBy(z0)); ss.weight[i][0] = w[i];
                ss.ctrl[i][1] = O.Plus(dir.ScaledBy(r1)).Plus(Ax.ScaledBy(z1)); ss.weight[i][1] = w[i];
            }
        } else if (s.kind == BREP_SURF_HYPERBOLOID) {
            double R0 = nfe_to_double(&sh->nf, &s.r_major);
            double sl = nfe_to_double(&sh->nf, &s.r_minor);
            double zv[2] = { nfe_to_double(&sh->nf, &s.z0), nfe_to_double(&sh->nf, &s.z1) };
            ss.degm = 2; ss.degn = 1;
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double w[3] = { 1.0, 1.0, 2.0 };
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 2; j++) {
                    double sz = sl * zv[j];
                    double c1 = R0 * cu_p[i] - sz * su_p[i];
                    double c2 = R0 * su_p[i] + sz * cu_p[i];
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(c1)).Plus(E2.ScaledBy(c2)).Plus(Ax.ScaledBy(zv[j]));
                    ss.weight[i][j] = w[i];
                }
            }
        } else if (s.kind == BREP_SURF_TORUS) {
            double R = nfe_to_double(&sh->nf, &s.r_major), r = nfe_to_double(&sh->nf, &s.r_minor);
            ss.degm = 2; ss.degn = 2;
            double wu[3] = { 1.0, 1.0, 2.0 }, wv[3] = { 1.0, 1.0, 2.0 };
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double cv_p[3] = {1, 1, 0}, sv_p[3] = {0, 1, 1};
            int qv = s.minor_quad & 3;
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 3; j++) {
                    double rho = (qv==0)?cv_p[j] : (qv==1)?-sv_p[j] : (qv==2)?-cv_p[j] : sv_p[j];
                    double zeta = (qv==0)?sv_p[j] : (qv==1)?cv_p[j] : (qv==2)?-sv_p[j] : -cv_p[j];
                    double rad = R + r * rho;
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(rad*cu_p[i]))
                                     .Plus(E2.ScaledBy(rad*su_p[i]))
                                     .Plus(Ax.ScaledBy(r*zeta));
                    ss.weight[i][j] = wu[i] * wv[j];
                }
            }
        }
        if (f.orient < 0) ss.Reverse();

        // Attach STrimBys (guaranteeing every trim has start != finish -> MakeTrimEdgesInto never drops!)
        bool rev_face = (f.orient < 0);
        for (u32 li = 0; li < f.n_loops; li++) {
            const BrepUvLoop &lp = f.loops[li];
            u32 loop_trims = 0u;
            u32 loop_flags = 0u;
            bool loop_has_curved = false;
            for (u32 step = 0; step < lp.n_segs; step++) {
                u32 si = rev_face ? (lp.n_segs - 1u - step) : step;
                const BrepUvSeg &seg = lp.segs[si];
                if (seg.kind == BREP_UV_SEG_ALG) loop_has_curved = true;
                if (seg.kind == BREP_UV_SEG_POLE || seg.geom_curve_id == UINT32_MAX) {
                    loop_flags |= 1u;
                    continue;
                }
                const auto &hlist = gc_to_hsc[seg.geom_curve_id];
                bool back = seg.curve_reversed ^ rev_face;
                if (!back) {
                    for (size_t k = 0; k < hlist.size(); k++) {
                        STrimBy stb = STrimBy::EntireCurve(out, hlist[k], false);
                        if (stb.start.EqualsExactly(stb.finish)) return false; // Invariant check!
                        ss.trim.Add(&stb);
                        loop_trims++;
                    }
                } else {
                    for (size_t k = hlist.size(); k > 0; k--) {
                        STrimBy stb = STrimBy::EntireCurve(out, hlist[k - 1], true);
                        if (stb.start.EqualsExactly(stb.finish)) return false;
                        ss.trim.Add(&stb);
                        loop_trims++;
                    }
                }
            }
            /* Planar loops bounded by curved arcs (e.g., T30a 2-arc circular lens) need >=2 arcs,
             * whereas straight-line planar polygons require >=3 segments (matches ShellExport.lean). */
            u32 x64_sk = (s.kind == BREP_SURF_PLANE && loop_has_curved) ? 2u : (u32)s.kind;
            BrepX64ExportLoop xl = { x64_sk, loop_trims, (li == 0u) ? 1u : 0u, loop_flags };
            x64_loops.push_back(xl);
        }
        out->surface.AddAndAssignId(&ss);
    }
    if (!x64_loops.empty()) {
        if (brep_x64_check_export_loops(ctx, x64_loops.data(), (u64)x64_loops.size()) != BREP_OK) {
            return false;
        }
    }
    return true;
}

bool CagExportToStep(const BrepShell *sh, const char *path) {
    return brep_export_step(sh, path) == BREP_OK;
}

bool CagVerifyStepWatertight(const char *path, const BrepShell *ref_sh, BrepStepVerifyReport *rep) {
    return brep_verify_step_watertight(path, ref_sh, rep) == BREP_OK;
}

} // namespace SolveSpace
