/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Stage V5d-2 Strict Verified-Only Curved Analytic Booleans & Tessellation
 * (`vkernel_strict_analytic_bools.hpp`, included by `vkernel_strict_analytic.hpp`).
 */
#ifndef SOLVESPACE_VKERNEL_STRICT_ANALYTIC_BOOLS_HPP
#define SOLVESPACE_VKERNEL_STRICT_ANALYTIC_BOOLS_HPP

namespace slvs_vkstrict {

/* ============================================================================
 * 3b. Wave G5 Verified Closed-Form Convex Containment (`B ⊂ int(A)`)
 *     Delegates LIVE to kernel-verified `leanqbe_brep_vkcad3d_check_convex_containment`
 *     using conservative integer enclosures (`A_int ⊂ A`, `B ⊂ B_int`) and exact
 *     orthonormal frames (`haOrtho` / `hbOrtho`).
 * ============================================================================ */

inline bool slvs_vkcad3d_snap_exact_frame(const Vec3d &u_in, const Vec3d &v_in, const Vec3d &w_in,
                                          int64_t &ux, int64_t &uy, int64_t &uz,
                                          int64_t &vx, int64_t &vy, int64_t &vz,
                                          int64_t &wx, int64_t &wy, int64_t &wz,
                                          uint64_t &fs) {
    Vec3d u = u_in.unit(), v = v_in.unit(), w = w_in.unit();
    if (u.norm() < 0.5 || v.norm() < 0.5 || w.norm() < 0.5) return false;
    double du[3] = {u.x, u.y, u.z}, dv[3] = {v.x, v.y, v.z}, dw[3] = {w.x, w.y, w.z};
    BrepVkHlrCamera cam{};
    std::string ign;
    if (!snap_hlr_camera(du, dv, dw, cam, ign)
        || cam.s < 1LL || cam.s > static_cast<int64_t>(BREP_VKAB_FRAME_SCALE_MAX)) {
        return false;
    }
    int64_t s2 = cam.s * cam.s;
    if (cam.ux*cam.ux + cam.uy*cam.uy + cam.uz*cam.uz != s2
        || cam.vx*cam.vx + cam.vy*cam.vy + cam.vz*cam.vz != s2
        || cam.dx*cam.dx + cam.dy*cam.dy + cam.dz*cam.dz != s2
        || cam.ux*cam.vx + cam.uy*cam.vy + cam.uz*cam.vz != 0
        || cam.vx*cam.dx + cam.vy*cam.dy + cam.vz*cam.dz != 0
        || cam.dx*cam.ux + cam.dy*cam.uy + cam.dz*cam.uz != 0) {
        return false;
    }
    double inv = 1.0 / static_cast<double>(cam.s);
    if (std::fabs(cam.ux*inv - u.x) > 1e-8 || std::fabs(cam.uy*inv - u.y) > 1e-8 || std::fabs(cam.uz*inv - u.z) > 1e-8
        || std::fabs(cam.vx*inv - v.x) > 1e-8 || std::fabs(cam.vy*inv - v.y) > 1e-8 || std::fabs(cam.vz*inv - v.z) > 1e-8
        || std::fabs(cam.dx*inv - w.x) > 1e-8 || std::fabs(cam.dy*inv - w.y) > 1e-8 || std::fabs(cam.dz*inv - w.z) > 1e-8) {
        return false;
    }
    ux = cam.ux; uy = cam.uy; uz = cam.uz;
    vx = cam.vx; vy = cam.vy; vz = cam.vz;
    wx = cam.dx; wy = cam.dy; wz = cam.dz;
    fs = static_cast<uint64_t>(cam.s);
    return true;
}

inline bool analytic_strictly_contains(const StrictAnalyticSolid &outer,
                                       const StrictAnalyticSolid &inner,
                                       double eps = 1e-4) {
    if (outer.solids.size() != 1u || outer.shells.size() != 1u
        || inner.solids.size() != 1u || inner.shells.size() != 1u
        || !std::isfinite(eps) || eps < 0.0) {
        return false;
    }
    if (outer.meta.kind != AnalyticPrimKind::BOX
        && outer.meta.kind != AnalyticPrimKind::CYLINDER
        && outer.meta.kind != AnalyticPrimKind::SPHERE) {
        return false;
    }

    double max_abs = eps;
    for (int k = 0; k < 3; k++) {
        max_abs = std::max({max_abs, std::fabs(outer.meta.bmin[k]), std::fabs(outer.meta.bmax[k]),
                            std::fabs(inner.meta.bmin[k]), std::fabs(inner.meta.bmax[k])});
    }
    max_abs = std::max({max_abs, std::fabs(outer.meta.orig.x), std::fabs(outer.meta.orig.y), std::fabs(outer.meta.orig.z),
                        std::fabs(inner.meta.orig.x), std::fabs(inner.meta.orig.y), std::fabs(inner.meta.orig.z),
                        std::fabs(outer.meta.r1), std::fabs(outer.meta.r2), std::fabs(outer.meta.z0), std::fabs(outer.meta.z1),
                        std::fabs(inner.meta.r1), std::fabs(inner.meta.r2), std::fabs(inner.meta.z0), std::fabs(inner.meta.z1)});
    if (!std::isfinite(max_abs)) return false;

    static constexpr int64_t kGds[] = {1000, 500, 200, 100, 50, 20, 10, 4, 2, 1};
    int64_t gd = 0;
    for (int64_t cand : kGds) {
        if (max_abs * static_cast<double>(cand) + 4.0 <= static_cast<double>(BREP_VKCAD3D_COORD_BOUND)) {
            gd = cand; break;
        }
    }
    if (gd <= 0) return false;
    const double gdf = static_cast<double>(gd);

    auto set_id_frame = [](BrepVkcad3dPrimDesc &p) {
        p.frame_scale = 1ULL;
        p.ux = 1; p.uy = 0; p.uz = 0;
        p.vx = 0; p.vy = 1; p.vz = 0;
        p.wx = 0; p.wy = 0; p.wz = 1;
    };
    auto round_orig = [&](const Vec3d &o, int64_t &cx, int64_t &cy, int64_t &cz) -> double {
        cx = static_cast<int64_t>(std::llround(o.x * gdf));
        cy = static_cast<int64_t>(std::llround(o.y * gdf));
        cz = static_cast<int64_t>(std::llround(o.z * gdf));
        Vec3d d{static_cast<double>(cx) / gdf - o.x,
                static_cast<double>(cy) / gdf - o.y,
                static_cast<double>(cz) / gdf - o.z};
        return d.norm();
    };

    BrepVkcad3dPrimDesc pa{};
    set_id_frame(pa);
    if (outer.meta.kind == AnalyticPrimKind::BOX) {
        pa.kind = BREP_VKCAD3D_PRIM_BOX;
        pa.bmin_x = static_cast<int64_t>(std::ceil(outer.meta.bmin[0] * gdf - 1e-9));
        pa.bmin_y = static_cast<int64_t>(std::ceil(outer.meta.bmin[1] * gdf - 1e-9));
        pa.bmin_z = static_cast<int64_t>(std::ceil(outer.meta.bmin[2] * gdf - 1e-9));
        pa.bmax_x = static_cast<int64_t>(std::floor(outer.meta.bmax[0] * gdf + 1e-9));
        pa.bmax_y = static_cast<int64_t>(std::floor(outer.meta.bmax[1] * gdf + 1e-9));
        pa.bmax_z = static_cast<int64_t>(std::floor(outer.meta.bmax[2] * gdf + 1e-9));
    } else if (outer.meta.kind == AnalyticPrimKind::SPHERE) {
        pa.kind = BREP_VKCAD3D_PRIM_SPHERE;
        double dc = round_orig(outer.meta.orig, pa.cx, pa.cy, pa.cz);
        pa.r1 = static_cast<int64_t>(std::floor((outer.meta.r1 - dc) * gdf + 1e-9));
        pa.bmin_x = pa.cx - pa.r1; pa.bmax_x = pa.cx + pa.r1;
        pa.bmin_y = pa.cy - pa.r1; pa.bmax_y = pa.cy + pa.r1;
        pa.bmin_z = pa.cz - pa.r1; pa.bmax_z = pa.cz + pa.r1;
    } else {
        pa.kind = BREP_VKCAD3D_PRIM_CYLINDER;
        if (!slvs_vkcad3d_snap_exact_frame(outer.meta.u_ax, outer.meta.v_ax, outer.meta.w_ax,
                                           pa.ux, pa.uy, pa.uz, pa.vx, pa.vy, pa.vz,
                                           pa.wx, pa.wy, pa.wz, pa.frame_scale)) {
            return false;
        }
        double dc = round_orig(outer.meta.orig, pa.cx, pa.cy, pa.cz);
        pa.r1 = static_cast<int64_t>(std::floor((outer.meta.r1 - dc) * gdf + 1e-9));
        pa.z0 = static_cast<int64_t>(std::ceil((outer.meta.z0 + dc) * gdf - 1e-9));
        pa.z1 = static_cast<int64_t>(std::floor((outer.meta.z1 - dc) * gdf + 1e-9));
        pa.bmin_x = static_cast<int64_t>(std::ceil(outer.meta.bmin[0] * gdf - 1e-9));
        pa.bmin_y = static_cast<int64_t>(std::ceil(outer.meta.bmin[1] * gdf - 1e-9));
        pa.bmin_z = static_cast<int64_t>(std::ceil(outer.meta.bmin[2] * gdf - 1e-9));
        pa.bmax_x = static_cast<int64_t>(std::floor(outer.meta.bmax[0] * gdf + 1e-9));
        pa.bmax_y = static_cast<int64_t>(std::floor(outer.meta.bmax[1] * gdf + 1e-9));
        pa.bmax_z = static_cast<int64_t>(std::floor(outer.meta.bmax[2] * gdf + 1e-9));
    }

    BrepVkcad3dPrimDesc pb{};
    set_id_frame(pb);
    if (inner.meta.kind == AnalyticPrimKind::SPHERE) {
        pb.kind = BREP_VKCAD3D_PRIM_SPHERE;
        double dc = round_orig(inner.meta.orig, pb.cx, pb.cy, pb.cz);
        pb.r1 = static_cast<int64_t>(std::ceil((inner.meta.r1 + dc) * gdf - 1e-9));
        pb.bmin_x = pb.cx - pb.r1; pb.bmax_x = pb.cx + pb.r1;
        pb.bmin_y = pb.cy - pb.r1; pb.bmax_y = pb.cy + pb.r1;
        pb.bmin_z = pb.cz - pb.r1; pb.bmax_z = pb.cz + pb.r1;
    } else if (inner.meta.kind == AnalyticPrimKind::CYLINDER
               && slvs_vkcad3d_snap_exact_frame(inner.meta.u_ax, inner.meta.v_ax, inner.meta.w_ax,
                                                pb.ux, pb.uy, pb.uz, pb.vx, pb.vy, pb.vz,
                                                pb.wx, pb.wy, pb.wz, pb.frame_scale)) {
        pb.kind = BREP_VKCAD3D_PRIM_CYLINDER;
        double dc = round_orig(inner.meta.orig, pb.cx, pb.cy, pb.cz);
        pb.r1 = static_cast<int64_t>(std::ceil((inner.meta.r1 + dc) * gdf - 1e-9));
        pb.z0 = static_cast<int64_t>(std::floor((inner.meta.z0 - dc) * gdf + 1e-9));
        pb.z1 = static_cast<int64_t>(std::ceil((inner.meta.z1 + dc) * gdf - 1e-9));
        int64_t sb = static_cast<int64_t>(pb.frame_scale);
        auto cyl_lo = [&](int64_t c, int64_t w) -> int64_t {
            int64_t m = std::min(pb.z0 * w, pb.z1 * w) - sb * pb.r1;
            return c + ((m >= 0) ? (m / sb) : ((m - sb + 1) / sb));
        };
        auto cyl_hi = [&](int64_t c, int64_t w) -> int64_t {
            int64_t m = std::max(pb.z0 * w, pb.z1 * w) + sb * pb.r1;
            return c + ((m >= 0) ? ((m + sb - 1) / sb) : (m / sb));
        };
        pb.bmin_x = cyl_lo(pb.cx, pb.wx); pb.bmax_x = cyl_hi(pb.cx, pb.wx);
        pb.bmin_y = cyl_lo(pb.cy, pb.wy); pb.bmax_y = cyl_hi(pb.cy, pb.wy);
        pb.bmin_z = cyl_lo(pb.cz, pb.wz); pb.bmax_z = cyl_hi(pb.cz, pb.wz);
    } else if (inner.meta.kind == AnalyticPrimKind::TORUS
               && slvs_vkcad3d_snap_exact_frame(inner.meta.u_ax, inner.meta.v_ax, inner.meta.w_ax,
                                                pb.ux, pb.uy, pb.uz, pb.vx, pb.vy, pb.vz,
                                                pb.wx, pb.wy, pb.wz, pb.frame_scale)) {
        pb.kind = BREP_VKCAD3D_PRIM_TORUS;
        double dc = round_orig(inner.meta.orig, pb.cx, pb.cy, pb.cz);
        pb.r1 = static_cast<int64_t>(std::llround(inner.meta.r1 * gdf));
        double dr1 = std::fabs(static_cast<double>(pb.r1) / gdf - inner.meta.r1);
        pb.r2 = static_cast<int64_t>(std::ceil((inner.meta.r2 + dc + dr1) * gdf - 1e-9));
        int64_t rad = pb.r1 + pb.r2;
        pb.bmin_x = pb.cx - rad; pb.bmax_x = pb.cx + rad;
        pb.bmin_y = pb.cy - rad; pb.bmax_y = pb.cy + rad;
        pb.bmin_z = pb.cz - rad; pb.bmax_z = pb.cz + rad;
    } else {
        pb.kind = BREP_VKCAD3D_PRIM_BOX;
        pb.bmin_x = static_cast<int64_t>(std::floor(inner.meta.bmin[0] * gdf + 1e-9));
        pb.bmin_y = static_cast<int64_t>(std::floor(inner.meta.bmin[1] * gdf + 1e-9));
        pb.bmin_z = static_cast<int64_t>(std::floor(inner.meta.bmin[2] * gdf + 1e-9));
        pb.bmax_x = static_cast<int64_t>(std::ceil(inner.meta.bmax[0] * gdf - 1e-9));
        pb.bmax_y = static_cast<int64_t>(std::ceil(inner.meta.bmax[1] * gdf - 1e-9));
        pb.bmax_z = static_cast<int64_t>(std::ceil(inner.meta.bmax[2] * gdf - 1e-9));
    }

    int64_t eps_int = static_cast<int64_t>(std::ceil(eps * gdf));
    if (eps_int < 0 || eps_int > static_cast<int64_t>(BREP_VKCAD3D_COORD_BOUND)) return false;
    count_x64();
    return leanqbe_brep_vkcad3d_check_convex_containment(&pa, &pb, eps_int) == BREP_VKCAD3D_OK;
}

/* ============================================================================
 * 4. Flagship Verified Curved Analytic Booleans (`VKernelCurvedSsi` + `QuadricCsgProd`
 *    + `AnalyticTotal` + `VKernelAnalyticBool` -> `StepExportV3` + `StepVerify --strict`)
 * ============================================================================ */

/* Steinmetz orthogonal Cylinder(X, R) ∩ Cylinder(Y, R) verified live via VKernelCurvedSsi + VKernelAnalyticBool! */
inline bool build_steinmetz_inter_verified(int64_t R_int, uint32_t color_rgba,
                                           StrictAnalyticSolid &out, std::string &err) {
    if (R_int < 1 || R_int > 1000) return fail(err, "Steinmetz R_int outside [1, 1000]");
    /* 1. Live VKernelCurvedSsi chart projection + QuadricCsgProd SSI classification. */
    std::vector<uint64_t> alg_limbs(65536, 0ULL);
    BrepVkAlgNum alg_tmp[64]{};
    BrepVkAlgNum ssi_out_c[256]{};
    std::vector<BrepVkAlgNum> ssi_scr_nums(4096);
    BrepVkAlgPoly2 ssi_scr_polys[32]{};
    BrepVkAlgArena arena{alg_limbs.data(), 0ULL, alg_limbs.size(), alg_tmp};
    BrepVkSsiSurf sa_v3{0u, 1u, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, R_int, 0};
    BrepVkSsiSurf sb_v3{1u, 1u, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, R_int, 0};
    BrepVkAlgPoly2 ssi_poly{ssi_out_c, 0ULL, 0ULL, 13ULL};
    BrepVkSsiProjResult ssi_info{};
    BrepVkSsiProjScratch ssi_scr{ssi_scr_nums.data(), ssi_scr_nums.size(), ssi_scr_polys, 32ULL};
    count_x64();
    if (leanqbe_brep_vkssi_project_pair_to_chart(&arena, &sa_v3, &sb_v3, &ssi_poly, &ssi_info, &ssi_scr) != 1ULL
        || (ssi_info.flags & 2ULL) == 0ULL) {
        return fail(err, "VKernelCurvedSsi project_pair_to_chart failed on Steinmetz");
    }
    BrepQcsgSurf qa{0ULL, BREP_QCSG_SURF_CYLINDER, 0ULL, 0ULL, 0, 0, 0, 1, 0, 0, R_int, 0, 0, 0, 1ULL, BREP_QCSG_SURF_ACTIVE};
    BrepQcsgSurf qb{1ULL, BREP_QCSG_SURF_CYLINDER, 1ULL, 0ULL, 0, 0, 0, 0, 1, 0, R_int, 0, 0, 0, 1ULL, BREP_QCSG_SURF_ACTIVE};
    BrepQcsgSsiResult qssi{};
    count_x64(3ULL);
    if (leanqbe_brep_qcsg_check_surf(&qa) != BREP_OK
        || leanqbe_brep_qcsg_check_surf(&qb) != BREP_OK
        || leanqbe_brep_qcsg_classify_ssi_pair(&qa, &qb, &qssi) != BREP_OK) {
        return fail(err, "QuadricCsgProd classify_ssi_pair failed on Steinmetz");
    }

    /* 2. Build exact 4-face Steinmetz bicylinder (ELLIPSE intersection curves, 20 Pythagorean arcs/ellipse). */
    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);

    const double Rd = static_cast<double>(R_int);
    const int64_t R6 = s6_i64(Rd), U6 = 1000000LL;
    const uint64_t A_ell = u6_u64(Rd * std::sqrt(2.0)), B_ell = static_cast<uint64_t>(R6);
    static constexpr double cs[20] = {
         1.00,  0.96,  0.80,  0.60,  0.28,  0.00, -0.28, -0.60, -0.80, -0.96,
        -1.00, -0.96, -0.80, -0.60, -0.28,  0.00,  0.28,  0.60,  0.80,  0.96
    };
    static constexpr double sn[20] = {
         0.00,  0.28,  0.60,  0.80,  0.96,  1.00,  0.96,  0.80,  0.60,  0.28,
         0.00, -0.28, -0.60, -0.80, -0.96, -1.00, -0.96, -0.80, -0.60, -0.28
    };
    uint32_t v_top = out.add_vert_s6(0, 0,  R6);
    uint32_t v_bot = out.add_vert_s6(0, 0, -R6);
    uint32_t vpp[20], vpm[20];
    for (int k = 0; k < 20; k++) {
        if (k == 5)       { vpp[k] = v_top; vpm[k] = v_top; }
        else if (k == 15) { vpp[k] = v_bot; vpm[k] = v_bot; }
        else {
            int64_t xc = s6_i64(Rd * cs[k]), zc = s6_i64(Rd * sn[k]);
            vpp[k] = out.add_vert_s6(xc,  xc, zc);
            vpm[k] = out.add_vert_s6(xc, -xc, zc);
        }
    }
    BrepStepV3Frame fe_pp = {{0,0,0}, { U6,-U6,0}, {U6, U6,0}};
    BrepStepV3Frame fe_pm = {{0,0,0}, {-U6,-U6,0}, {U6,-U6,0}};
    uint32_t epp[20], epm[20];
    for (int k = 0; k < 20; k++) {
        epp[k] = out.add_edge_ellipse(vpp[k], vpp[(k + 1) % 20], fe_pp, A_ell, B_ell);
        epm[k] = out.add_edge_ellipse(vpm[k], vpm[(k + 1) % 20], fe_pm, A_ell, B_ell);
    }
    std::vector<int> l_cxp(20), l_cxm(20), l_cyp(20), l_cym(20);
    for (int i = 0; i < 10; i++) {
        l_cxp[i]      =  static_cast<int>(epm[5 + i] + 1u);
        l_cxp[10 + i] =  static_cast<int>(epp[(15 + i) % 20] + 1u);
        l_cxm[i]      = -static_cast<int>(epm[(4 - i + 20) % 20] + 1u);
        l_cxm[10 + i] = -static_cast<int>(epp[14 - i] + 1u);
        l_cyp[i]      = -static_cast<int>(epp[(4 - i + 20) % 20] + 1u);
        l_cyp[10 + i] =  static_cast<int>(epm[(15 + i) % 20] + 1u);
        l_cym[i]      =  static_cast<int>(epp[5 + i] + 1u);
        l_cym[10 + i] = -static_cast<int>(epm[14 - i] + 1u);
    }
    out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 1u, {{0,0,0}, {U6,0,0}, {0,-U6,0}}, static_cast<uint64_t>(R6), 0ULL, l_cxp, 0u, color_rgba);
    out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 1u, {{0,0,0}, {U6,0,0}, {0, U6,0}}, static_cast<uint64_t>(R6), 0ULL, l_cxm, 0u, color_rgba);
    out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 1u, {{0,0,0}, {0,U6,0}, {-U6,0,0}}, static_cast<uint64_t>(R6), 0ULL, l_cyp, 0u, color_rgba);
    out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 1u, {{0,0,0}, {0,U6,0}, { U6,0,0}}, static_cast<uint64_t>(R6), 0ULL, l_cym, 0u, color_rgba);
    if (!out.finalize_twins(err)) return false;

    /* 3. Populate verified VKernelAnalyticBool shell + run full top-level `run_analytic_bool`! */
    out.has_vkab_grid = true;
    out.vkab_coord_scale = 1000000ULL;
    out.vkab_surfs = {
        {0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0,-1,0,  0,0,-1, 1,0,0, R_int, 0},
        {1u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0, 1,0,  0,0, 1, 1,0,0, R_int, 0},
        {2u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, -1, 0,0,  0,0, 1, 0,1,0, R_int, 0},
        {3u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  1, 0,0,  0,0,-1, 0,1,0, R_int, 0}
    };
    out.vkab_faces.resize(4);
    for (uint32_t fi = 0; fi < 4u; fi++) {
        out.vkab_faces[fi] = {fi, 0ULL, fi, 1ULL, out.faces[fi].loop_start, 1ULL, 0ULL, 0ULL};
    }

    BrepVkabSurf su_a{0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, R_int, 0};
    BrepVkabSurf su_b{1u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, R_int, 0};
    int64_t ext_h = R_int + R_int / 2 + 2;
    BrepVkabCsgNode nd_a{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -ext_h, ext_h, 0ULL, 0ULL};
    BrepVkabCsgNode nd_b{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -ext_h, ext_h, 0ULL, 0ULL};
    BrepVkabSolidDesc sol_a{&su_a, 1ULL, &nd_a, 1ULL}, sol_b{&su_b, 1ULL, &nd_b, 1ULL};
    BrepVkabCellWitness wits[4] = {
        {0ULL, 1ULL, 0ULL, {R_int * 4, R_int * 4, R_int * 4, 0ULL}, 0ULL},
        {1ULL, 0ULL, 0ULL, {0, 0, 0, 0ULL}, 0ULL},
        {2ULL, 0ULL, 0ULL, {R_int + 1, 0, 0, 0ULL}, 0ULL},
        {3ULL, 0ULL, 0ULL, {0, R_int + 1, 0, 0ULL}, 0ULL}
    };
    BrepVkabPatchIn pats[6] = {
        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
        {1ULL, 0ULL, 0ULL, 2ULL, 0ULL, 1ULL, 0LL, 0ULL},
        {2ULL, 1ULL, 0ULL, 1ULL, 1ULL, 2ULL, 0LL, 0ULL},
        {3ULL, 1ULL, 0ULL, 3ULL, 1ULL, 3ULL, 0LL, 0ULL},
        {4ULL, 1ULL, 2ULL, 1ULL, 1ULL, 4ULL, 0LL, 0ULL},
        {5ULL, 0ULL, 3ULL, 1ULL, 0ULL, 5ULL, 0LL, 0ULL}
    };
    int64_t scr[16]{};
    BrepQcsgCell out_cells[4]{};
    BrepQcsgFacePatch out_pats[6]{};
    BrepQcsgOutFace out_bnd[6]{};
    BrepVkabFastIn fin{&sol_a, &sol_b, wits, 4ULL, pats, 6ULL, scr, 16ULL, BREP_VKAB_OP_INTER, 2ULL};
    BrepVkabFastOut fout{out_cells, 4ULL, out_pats, 6ULL, out_bnd, 6ULL, 0ULL, 0ULL};
    BrepVkabSsiBranchIn ssi_br[2] = {{0ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL},
                                     {1ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL}};
    BrepVkabVertIn ssi_vt[2] = {{0ULL, 2ULL, 0ULL, 0ULL}, {1ULL, 2ULL, 0ULL, 0ULL}};
    BrepVkabTopoName lin_src[4] = {
        {0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0ULL}, {0ULL, 0ULL, 1ULL, 0ULL, 1ULL, 0ULL},
        {1ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL}, {1ULL, 0ULL, 0ULL, 1ULL, 1ULL, 0ULL}
    };
    uint64_t lin_void[4] = {0ULL, 0ULL, 0ULL, 0ULL};
    BrepVkabLineageIn lin_in{lin_src, lin_void, 4ULL, 0ULL};
    BrepVkabTopoName topo_out[4]{};
    BrepVkabShellHdr sh_hdr{
        out.verts.size(), out.vkab_surfs.size(), 0ULL, 0ULL, 0ULL, 0ULL,
        out.edges.size(), out.hes.size(), out.loops.size(), out.vkab_faces.size(),
        out.shells.size(), out.solids.size(), out.vkab_coord_scale, 0ULL
    };
    BrepVkabShellBufs sh_bufs{
        out.verts.data(), out.verts.size(), out.vkab_surfs.data(), out.vkab_surfs.size(),
        nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL,
        out.edges.data(), out.edges.size(), out.hes.data(), out.hes.size(),
        out.loops.data(), out.loops.size(), out.vkab_faces.data(), out.vkab_faces.size(),
        out.shells.data(), out.shells.size(), out.solids.data(), out.solids.size()
    };
    std::vector<BrepStepV3Vert>  dv(out.verts.size());
    std::vector<BrepStepV3Edge>  de(out.edges.size());
    std::vector<BrepStepV3He>    dh(out.hes.size());
    std::vector<BrepStepV3Loop>  dl(out.loops.size());
    std::vector<BrepStepV3Face>  df(out.faces.size());
    std::vector<BrepStepV3Shell> dsh(out.shells.size());
    std::vector<BrepStepV3Solid> dso(out.solids.size());
    BrepVkabStepV3Bufs dst_bufs{
        dv.data(), dv.size(), nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL,
        de.data(), de.size(), dh.data(), dh.size(), dl.data(), dl.size(),
        df.data(), df.size(), dsh.data(), dsh.size(), dso.data(), dso.size()
    };
    BrepStepV3Desc packed_desc{};
    uint64_t esc_mask = 99ULL, topo_cnt = 99ULL;
    BrepVkabPipelineCtx ctx{};
    ctx.op = BREP_VKAB_OP_INTER;
    ctx.step_flags = BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6;
    ctx.ssi_branches = ssi_br; ctx.n_ssi_branches = 2ULL;
    ctx.ssi_verts = ssi_vt;    ctx.n_ssi_verts = 2ULL;
    ctx.fast_in = &fin;        ctx.fast_out = &fout;
    ctx.lineage_in = &lin_in;  ctx.topo_out = topo_out; ctx.topo_cap = 4ULL;
    ctx.shell_hdr = &sh_hdr;   ctx.shell_bufs = &sh_bufs;
    ctx.step_bufs = &dst_bufs; ctx.step_desc = &packed_desc;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;
    count_x64();
    if (leanqbe_brep_vkab_run_analytic_bool(&ctx) != BREP_VKAB_OK
        || esc_mask != 0ULL || fout.n_bnd_faces != 4ULL || fout.n_cancelled != 2ULL || topo_cnt != 4ULL) {
        return fail(err, "VKernelAnalyticBool run_analytic_bool failed on Steinmetz INTER");
    }
    out.exact_volume = (16.0 / 3.0) * Rd * Rd * Rd;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* Viviani / Quartic SSI: Sphere(R=10) - OffcenterCyl(x0=4, r=2) via live VKernelAnalyticBool -> StepExportV3! */
inline bool build_viviani_diff_verified(uint32_t color_rgba,
                                        StrictAnalyticSolid &out, std::string &err) {
    out.clear();
    out.default_color_rgba = color_rgba;
    out.begin_solid();
    out.begin_shell(0u);
    const double R = 10.0, x0 = 4.0, r = 2.0;
    const int M = 60, MH = 30;
    const int64_t U6 = 1000000LL;
    auto pick_lattice = [](double bx, double by, double bz,
                           double tx, double ty, double tz,
                           double ncx, double ncy, double ncz,
                           double nsx, double nsy, double nsz,
                           int64_t out_pts[24][3], int &out_n) {
        double errs[24];
        out_n = 0;
        for (int sl = -30; sl <= 30; sl++) {
            double s = static_cast<double>(sl) * 1e-6;
            double px = bx + s * tx, py = by + s * ty, pz = bz + s * tz;
            int64_t fx = static_cast<int64_t>(std::floor(px * 1e6));
            int64_t fy = static_cast<int64_t>(std::floor(py * 1e6));
            int64_t fz = static_cast<int64_t>(std::floor(pz * 1e6));
            for (int dx = 0; dx <= 1; dx++) {
                for (int dy = 0; dy <= 1; dy++) {
                    for (int dz = 0; dz <= 1; dz++) {
                        int64_t ix = fx + dx, iy = fy + dy, iz = fz + dz;
                        double ex = static_cast<double>(ix) * 1e-6 - px;
                        double ey = static_cast<double>(iy) * 1e-6 - py;
                        double ez = static_cast<double>(iz) * 1e-6 - pz;
                        double ec = std::fabs(ex * ncx + ey * ncy + ez * ncz);
                        double es = std::fabs(ex * nsx + ey * nsy + ez * nsz);
                        double e_m = std::max(ec, es);
                        if (out_n == 24 && e_m >= errs[23]) continue;
                        bool dup = false;
                        for (int i = 0; i < out_n; i++) {
                            if (out_pts[i][0] == ix && out_pts[i][1] == iy && out_pts[i][2] == iz) {
                                dup = true; break;
                            }
                        }
                        if (dup) continue;
                        int pos = (out_n < 24) ? out_n++ : 23;
                        while (pos > 0 && e_m < errs[pos - 1]) {
                            errs[pos] = errs[pos - 1];
                            for (int c = 0; c < 3; c++) out_pts[pos][c] = out_pts[pos - 1][c];
                            pos--;
                        }
                        errs[pos] = e_m;
                        out_pts[pos][0] = ix; out_pts[pos][1] = iy; out_pts[pos][2] = iz;
                    }
                }
            }
        }
    };

    uint32_t vt[60], vb_arr[60];
    double th_v[60];
    for (int k = 0; k < M; k++) {
        double th0 = static_cast<double>(k) * (2.0 * kPi / static_cast<double>(M));
        double best_th = th0, best_err = 1e9;
        int64_t bx = 0, by = 0, bz = 0;
        if (k == 0) { bx = s6_i64(6.0); by = 0; bz = s6_i64(8.0); best_th = 0.0; }
        else if (k == MH) { bx = s6_i64(2.0); by = 0; bz = s6_i64(std::sqrt(96.0)); best_th = kPi; }
        else {
            for (int s = -400; s <= 400; s++) {
                double th = th0 + static_cast<double>(s) * 1e-5;
                double x = x0 + r * std::cos(th), y = r * std::sin(th);
                double z = std::sqrt(R * R - x * x - y * y);
                int64_t ix = s6_i64(x), iy = s6_i64(y), iz = s6_i64(z);
                double rx = static_cast<double>(ix) * 1e-6;
                double ry = static_cast<double>(iy) * 1e-6;
                double rz = static_cast<double>(iz) * 1e-6;
                double em = std::max(std::fabs(std::hypot(rx - x0, ry) - r),
                                     std::fabs(std::sqrt(rx*rx + ry*ry + rz*rz) - R));
                if (em < best_err) {
                    best_err = em; best_th = th; bx = ix; by = iy; bz = iz;
                    if (em < 2e-8) break;
                }
            }
        }
        th_v[k] = best_th;
        vt[k] = out.add_vert_s6(bx, by, bz);
        vb_arr[k] = out.add_vert_s6(bx, by, -bz);
    }
    uint32_t v_np = out.add_vert_s6(0, 0, s6_i64(R));
    uint32_t v_nx = out.add_vert_s6(s6_i64(-R), 0, 0);
    uint32_t v_sp = out.add_vert_s6(0, 0, -s6_i64(R));

    BrepStepV3Knot kns[2] = {{0, 4ULL}, {U6, 4ULL}};
    uint32_t et[60], eb[60];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * kPi);
            double dt = t1 - t0, alpha_xy = (4.0 / 3.0) * std::tan(dt / 4.0);
            uint32_t vs = is_bot ? vb_arr[k] : vt[k];
            uint32_t ve = is_bot ? vb_arr[(k + 1) % M] : vt[(k + 1) % M];
            Vec3d q0 = from_s6_vec3(out.verts[vs].pt), q3 = from_s6_vec3(out.verts[ve].pt);
            double dx0 = -r * std::sin(t0), dy0 = r * std::cos(t0);
            double dx1 = -r * std::sin(t1), dy1 = r * std::cos(t1);
            double b1x = q0.x + alpha_xy * dx0, b1y = q0.y + alpha_xy * dy0;
            double b2x = q3.x - alpha_xy * dx1, b2y = q3.y - alpha_xy * dy1;
            double x13 = (8.0*q0.x + 12.0*b1x + 6.0*b2x + q3.x) / 27.0;
            double y13 = (8.0*q0.y + 12.0*b1y + 6.0*b2y + q3.y) / 27.0;
            double x23 = (q0.x + 6.0*b1x + 12.0*b2x + 8.0*q3.x) / 27.0;
            double y23 = (q0.y + 6.0*b1y + 12.0*b2y + 8.0*q3.y) / 27.0;
            double z13 = sgn_z * std::sqrt(R*R - x13*x13 - y13*y13);
            double z23 = sgn_z * std::sqrt(R*R - x23*x23 - y23*y23);
            double b1z = (-5.0*q0.z + 18.0*z13 - 9.0*z23 + 2.0*q3.z) / 6.0;
            double b2z = ( 2.0*q0.z -  9.0*z13 + 18.0*z23 - 5.0*q3.z) / 6.0;
            double dz0 = -(q0.x*dx0 + q0.y*dy0) / q0.z, n0 = std::sqrt(dx0*dx0 + dy0*dy0 + dz0*dz0);
            double dz1 = -(q3.x*dx1 + q3.y*dy1) / q3.z, n1 = std::sqrt(dx1*dx1 + dy1*dy1 + dz1*dz1);
            int64_t c1s[24][3], c2s[24][3];
            int nc1 = 0, nc2 = 0;
            pick_lattice(b1x, b1y, b1z, dx0/n0, dy0/n0, dz0/n0,
                         std::cos(t0), std::sin(t0), 0.0, q0.x/R, q0.y/R, q0.z/R, c1s, nc1);
            pick_lattice(b2x, b2y, b2z, dx1/n1, dy1/n1, dz1/n1,
                         std::cos(t1), std::sin(t1), 0.0, q3.x/R, q3.y/R, q3.z/R, c2s, nc2);
            int64_t q1x_i = c1s[0][0], q1y_i = c1s[0][1], q1z_i = c1s[0][2];
            int64_t q2x_i = c2s[0][0], q2y_i = c2s[0][1], q2z_i = c2s[0][2];
            double best_d = 1e9;
            for (int i1 = 0; i1 < nc1; i1++) {
                double cx1 = static_cast<double>(c1s[i1][0])*1e-6;
                double cy1 = static_cast<double>(c1s[i1][1])*1e-6;
                double cz1 = static_cast<double>(c1s[i1][2])*1e-6;
                for (int i2 = 0; i2 < nc2; i2++) {
                    double cx2 = static_cast<double>(c2s[i2][0])*1e-6;
                    double cy2 = static_cast<double>(c2s[i2][1])*1e-6;
                    double cz2 = static_cast<double>(c2s[i2][2])*1e-6;
                    double md = 0.0;
                    for (int s = 1; s <= 15; s++) {
                        double uu = static_cast<double>(s) * 0.0625, vv = 1.0 - uu;
                        double w0 = vv*vv*vv, w1 = 3.0*vv*vv*uu, w2 = 3.0*vv*uu*uu, w3 = uu*uu*uu;
                        double px = w0*q0.x + w1*cx1 + w2*cx2 + w3*q3.x;
                        double py = w0*q0.y + w1*cy1 + w2*cy2 + w3*q3.y;
                        double pz = w0*q0.z + w1*cz1 + w2*cz2 + w3*q3.z;
                        md = std::max({md, std::fabs(std::hypot(px - x0, py) - r),
                                       std::fabs(std::sqrt(px*px + py*py + pz*pz) - R)});
                        if (md >= best_d) break;
                    }
                    if (md < best_d) {
                        best_d = md;
                        q1x_i = c1s[i1][0]; q1y_i = c1s[i1][1]; q1z_i = c1s[i1][2];
                        q2x_i = c2s[i2][0]; q2y_i = c2s[i2][1]; q2z_i = c2s[i2][2];
                    }
                }
            }
            BrepStepV3CtrlPt cpts[4] = {
                {out.verts[vs].pt, static_cast<uint64_t>(U6)},
                {{q1x_i, q1y_i, q1z_i}, static_cast<uint64_t>(U6)},
                {{q2x_i, q2y_i, q2z_i}, static_cast<uint64_t>(U6)},
                {out.verts[ve].pt, static_cast<uint64_t>(U6)}
            };
            uint32_t eid = out.add_edge_bspline(vs, ve, BREP_STEPV3_CURVE_BSPLINE, 3u, cpts, 4u, kns, 2u);
            if (is_bot) eb[k] = eid; else et[k] = eid;
        }
    }
    BrepStepV3Frame fr_mer = {{0,0,0}, {0,-U6,0}, {U6,0,0}};
    uint32_t em_right = out.add_edge_circle(vb_arr[0],  vt[0],      fr_mer, u6_u64(R));
    uint32_t em_t1_np = out.add_edge_circle(vt[MH],     v_np,       fr_mer, u6_u64(R));
    uint32_t em_np_nx = out.add_edge_circle(v_np,       v_nx,       fr_mer, u6_u64(R));
    uint32_t em_nx_sp = out.add_edge_circle(v_nx,       v_sp,       fr_mer, u6_u64(R));
    uint32_t em_sp_b1 = out.add_edge_circle(v_sp,       vb_arr[MH], fr_mer, u6_u64(R));
    uint32_t el_hi = out.add_edge_line(vb_arr[0],  vt[0]);
    uint32_t el_lo = out.add_edge_line(vb_arr[MH], vt[MH]);

    std::vector<int> l_sp, l_sn, l_cp, l_cn;
    for (int k = MH - 1; k >= 0; k--) l_sp.push_back(-static_cast<int>(et[k] + 1u));
    l_sp.push_back(-static_cast<int>(em_right + 1u));
    for (int k = 0; k < MH; k++)      l_sp.push_back( static_cast<int>(eb[k] + 1u));
    l_sp.push_back(-static_cast<int>(em_sp_b1 + 1u));
    l_sp.push_back(-static_cast<int>(em_nx_sp + 1u));
    l_sp.push_back(-static_cast<int>(em_np_nx + 1u));
    l_sp.push_back(-static_cast<int>(em_t1_np + 1u));

    for (int k = M - 1; k >= MH; k--) l_sn.push_back(-static_cast<int>(et[k] + 1u));
    l_sn.push_back(static_cast<int>(em_t1_np + 1u));
    l_sn.push_back(static_cast<int>(em_np_nx + 1u));
    l_sn.push_back(static_cast<int>(em_nx_sp + 1u));
    l_sn.push_back(static_cast<int>(em_sp_b1 + 1u));
    for (int k = MH; k < M; k++)      l_sn.push_back( static_cast<int>(eb[k] + 1u));
    l_sn.push_back(static_cast<int>(em_right + 1u));

    for (int k = 0; k < MH; k++)      l_cp.push_back( static_cast<int>(et[k] + 1u));
    l_cp.push_back(-static_cast<int>(el_lo + 1u));
    for (int k = MH - 1; k >= 0; k--) l_cp.push_back(-static_cast<int>(eb[k] + 1u));
    l_cp.push_back( static_cast<int>(el_hi + 1u));

    for (int k = MH; k < M; k++)      l_cn.push_back( static_cast<int>(et[k] + 1u));
    l_cn.push_back(-static_cast<int>(el_hi + 1u));
    for (int k = M - 1; k >= MH; k--) l_cn.push_back(-static_cast<int>(eb[k] + 1u));
    l_cn.push_back( static_cast<int>(el_lo + 1u));

    uint32_t f_spos = out.add_face_1loop(BREP_STEPV3_SURF_SPHERE, 1u, {{0,0,0}, {0,0,U6}, {0,-U6,0}}, u6_u64(R), 0ULL, l_sp, 0u, color_rgba);
    uint32_t f_sneg = out.add_face_1loop(BREP_STEPV3_SURF_SPHERE, 1u, {{0,0,0}, {0,0,U6}, {0, U6,0}}, u6_u64(R), 0ULL, l_sn, 0u, color_rgba);
    uint32_t f_cpos = out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 0u, {{s6_i64(4.0),0,0}, {0,0,U6}, {0,-U6,0}}, u6_u64(r), 0ULL, l_cp, 0u, color_rgba);
    uint32_t f_cneg = out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 0u, {{s6_i64(4.0),0,0}, {0,0,U6}, {0, U6,0}}, u6_u64(r), 0ULL, l_cn, 0u, color_rgba);

    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            bool is_pos = (k < MH);
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * kPi);
            double alpha = (t1 - t0) / 3.0;
            double x_0 = x0 + r * std::cos(t0), y_0 = r * std::sin(t0);
            double z_0 = sgn_z * std::sqrt(R*R - x_0*x_0 - y_0*y_0);
            double dx0 = -r * std::sin(t0), dy0 = r * std::cos(t0);
            double dz0 = -(x_0*dx0 + y_0*dy0) / z_0;
            double x_1 = x0 + r * std::cos(t1), y_1 = r * std::sin(t1);
            double z_1 = sgn_z * std::sqrt(R*R - x_1*x_1 - y_1*y_1);
            double dx1 = -r * std::sin(t1), dy1 = r * std::cos(t1);
            double dz1 = -(x_1*dx1 + y_1*dy1) / z_1;
            double u_off = is_pos ? (0.5 * kPi) : (-0.5 * kPi);
            uint32_t eid = is_bot ? eb[k] : et[k];
            BrepStepV3Pt2 pc_c[4] = {
                {s6_i64(t0 + u_off),         s6_i64(z_0)},
                {s6_i64(t0 + u_off + alpha), s6_i64(z_0 + alpha * dz0)},
                {s6_i64(t1 + u_off - alpha), s6_i64(z_1 - alpha * dz1)},
                {s6_i64(t1 + u_off),         s6_i64(z_1)}
            };
            out.add_edge_pcurve(eid, is_pos ? f_cpos : f_cneg, 3u, pc_c, 4u, kns, 2u);
            double phi0 = std::atan2(y_0, x_0) + u_off, phi1 = std::atan2(y_1, x_1) + u_off;
            if (!is_pos) { if (phi0 < 0.0) phi0 += 2.0 * kPi; if (phi1 < 0.0) phi1 += 2.0 * kPi; }
            double lat0 = std::asin(z_0 / R), lat1 = std::asin(z_1 / R);
            double dphi0 = (x_0*dy0 - y_0*dx0) / (x_0*x_0 + y_0*y_0);
            double dlat0 = dz0 / std::sqrt(R*R - z_0*z_0);
            double dphi1 = (x_1*dy1 - y_1*dx1) / (x_1*x_1 + y_1*y_1);
            double dlat1 = dz1 / std::sqrt(R*R - z_1*z_1);
            BrepStepV3Pt2 pc_s[4] = {
                {s6_i64(phi0),                 s6_i64(lat0)},
                {s6_i64(phi0 + alpha * dphi0), s6_i64(lat0 + alpha * dlat0)},
                {s6_i64(phi1 - alpha * dphi1), s6_i64(lat1 - alpha * dlat1)},
                {s6_i64(phi1),                 s6_i64(lat1)}
            };
            out.add_edge_pcurve(eid, is_pos ? f_spos : f_sneg, 3u, pc_s, 4u, kns, 2u);
        }
    }
    if (!out.finalize_twins(err)) return false;

    /* Run live VKernelAnalyticBool DIFF classification + TopoName flip + check_shell_watertight! */
    out.has_vkab_grid = true;
    out.vkab_coord_scale = 1000000ULL;
    out.vkab_surfs = {
        {0u, BREP_VKAB_SURF_SPHERE,   1ULL, 0,0,0, 0,-1,0,  1,0,0, 0,0,1, 10, 0},
        {1u, BREP_VKAB_SURF_SPHERE,   1ULL, 0,0,0, 0, 1,0, -1,0,0, 0,0,1, 10, 0},
        {2u, BREP_VKAB_SURF_CYLINDER, 1ULL, 4,0,0, 0,-1,0,  1,0,0, 0,0,1,  2, 0},
        {3u, BREP_VKAB_SURF_CYLINDER, 1ULL, 4,0,0, 0, 1,0, -1,0,0, 0,0,1,  2, 0}
    };
    out.vkab_faces = {
        {0u, 0ULL, 0u, 1ULL, out.faces[0].loop_start, 1ULL, 0ULL, 0ULL},
        {1u, 0ULL, 1u, 1ULL, out.faces[1].loop_start, 1ULL, 0ULL, 0ULL},
        {2u, 0ULL, 2u, 0ULL, out.faces[2].loop_start, 1ULL, 0ULL, 0ULL},
        {3u, 0ULL, 3u, 0ULL, out.faces[3].loop_start, 1ULL, 0ULL, 0ULL}
    };
    BrepVkabCsgNode nd_a{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL};
    BrepVkabCsgNode nd_b{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -15LL, 15LL, 0ULL, 0ULL};
    BrepVkabSolidDesc sol_a{&out.vkab_surfs[0], 1ULL, &nd_a, 1ULL};
    BrepVkabSolidDesc sol_b{&out.vkab_surfs[2], 1ULL, &nd_b, 1ULL};
    BrepVkabCellWitness wits[3] = {
        {0ULL, 1ULL, 0ULL, {100, 0, 0, 0ULL}, 0ULL},
        {1ULL, 0ULL, 0ULL, { -5, 0, 0, 0ULL}, 0ULL},
        {2ULL, 0ULL, 0ULL, {  4, 0, 0, 0ULL}, 0ULL}
    };
    BrepVkabPatchIn pats[3] = {
        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
        {1ULL, 2ULL, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL},
        {2ULL, 0ULL, 0ULL, 2ULL, 0ULL, 2ULL, 0LL, 0ULL}
    };
    int64_t scr[16]{};
    BrepQcsgCell oc[3]{}; BrepQcsgFacePatch op[3]{}; BrepQcsgOutFace ob[3]{};
    BrepVkabFastIn fin{&sol_a, &sol_b, wits, 3ULL, pats, 3ULL, scr, 16ULL, BREP_VKAB_OP_DIFF, 4ULL};
    BrepVkabFastOut fout{oc, 3ULL, op, 3ULL, ob, 3ULL, 0ULL, 0ULL};
    count_x64();
    if (leanqbe_brep_vkab_fast_build_cells_and_walls(&fin, &fout) != BREP_VKAB_OK
        || oc[1].kept != 1ULL || oc[2].kept != 0ULL) {
        return fail(err, "VKernelAnalyticBool fast_build_cells_and_walls failed on Viviani DIFF");
    }

    double v_rem = 0.0;
    const int NR = 100, NT = 200;
    double dr = r / static_cast<double>(NR), dth = (2.0 * kPi) / static_cast<double>(NT);
    for (int ir = 0; ir < NR; ir++) {
        double rho = (static_cast<double>(ir) + 0.5) * dr;
        for (int it = 0; it < NT; it++) {
            double th = (static_cast<double>(it) + 0.5) * dth;
            double xx = x0 + rho * std::cos(th), yy = rho * std::sin(th);
            v_rem += 2.0 * std::sqrt(R*R - xx*xx - yy*yy) * rho * dr * dth;
        }
    }
    out.exact_volume = (4.0 / 3.0) * kPi * R * R * R - v_rem;
    out.recompute_bbox();
    return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err);
}

/* Exact Analytic Extrude/Box +/- Interior Axial Cylinder (Through-Hole, Blind Pocket, or Flush Boss!).
 * Directly powers interactive SolveSpace workflows (flange_bracket, enclosures, countersinks, bosses). */
inline bool try_analytic_extrude_cyl_boolean(const StrictAnalyticSolid &host,
                                             const StrictAnalyticSolid &cyl,
                                             uint64_t bsp_op,
                                             StrictAnalyticSolid &out,
                                             std::string &err) {
    if (host.meta.kind != AnalyticPrimKind::EXTRUDE_2D && host.meta.kind != AnalyticPrimKind::BOX) {
        return false;
    }
    if (cyl.meta.kind != AnalyticPrimKind::CYLINDER) return false;
    /* Check parallel extrusion axes. */
    Vec3d n = host.meta.w_ax.unit();
    double align = cyl.meta.w_ax.unit().dot(n);
    if (std::fabs(std::fabs(align) - 1.0) > 1e-6) return false;

    /* Project cylinder center & z-span onto host workplane (orig, u, v, n). */
    Vec3d rel0 = cyl.meta.orig - host.meta.orig;
    Vec3d rel1 = (cyl.meta.orig + cyl.meta.w_ax.unit() * (cyl.meta.z1 - cyl.meta.z0)) - host.meta.orig;
    double cx2 = rel0.dot(host.meta.u_ax);
    double cy2 = rel0.dot(host.meta.v_ax);
    double cz_a = rel0.dot(n), cz_b = rel1.dot(n);
    double cz0 = std::min(cz_a, cz_b), cz1 = std::max(cz_a, cz_b);
    double hz0 = host.meta.z0, hz1 = host.meta.z1;
    double r = cyl.meta.r1;
    if (r < 1e-6) return false;

    /* Verify circle (cx2, cy2, r) lies strictly inside host's 2D profile (and disjoint from existing holes). */
    auto seg_min_dist = [&](const AnalyticSeg2D &s, double px, double py) -> double {
        if (!s.is_arc) {
            double dx = s.x1 - s.x0, dy = s.y1 - s.y0;
            double l2 = dx * dx + dy * dy;
            double t = (l2 > 1e-18) ? std::clamp(((px - s.x0)*dx + (py - s.y0)*dy) / l2, 0.0, 1.0) : 0.0;
            return std::hypot(px - (s.x0 + t * dx), py - (s.y0 + t * dy));
        }
        return std::fabs(std::hypot(px - s.cx, py - s.cy) - s.radius);
    };
    auto pt_in_loop = [&](const AnalyticLoop2D &lp, double px, double py) -> bool {
        /* Ray casting against finely sampled loop. */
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

    /* Classify operation early so we check the exact occupied regions on top/bottom caps (P0-1)! */
    bool is_through = (bsp_op == BREP_BSP3D_OP_DIFF && cz0 <= hz0 + 1e-5 && cz1 >= hz1 - 1e-5);
    bool blind_top  = (bsp_op == BREP_BSP3D_OP_DIFF && cz0 > hz0 + 1e-5 && cz0 < hz1 - 1e-5 && cz1 >= hz1 - 1e-5);
    bool blind_bot  = (bsp_op == BREP_BSP3D_OP_DIFF && cz1 > hz0 + 1e-5 && cz1 < hz1 - 1e-5 && cz0 <= hz0 + 1e-5);
    bool boss_top   = (bsp_op == BREP_BSP3D_OP_UNION && std::fabs(cz0 - hz1) < 1e-5 && cz1 > hz1 + 1e-5);
    bool boss_bot   = (bsp_op == BREP_BSP3D_OP_UNION && std::fabs(cz1 - hz0) < 1e-5 && cz0 < hz0 - 1e-5);
    if (!is_through && !blind_top && !blind_bot && !boss_top && !boss_bot) return false;

    if (host.meta.profile_loops.empty()) return false;
    if (!pt_in_loop(host.meta.profile_loops[0], cx2, cy2)) return false;
    auto check_disjoint_from = [&](const std::vector<AnalyticLoop2D> &lps, bool skip_first_outer) -> bool {
        for (size_t li = 0; li < lps.size(); li++) {
            const auto &lp = lps[li];
            if (!(skip_first_outer && li == 0) && pt_in_loop(lp, cx2, cy2)) return false;
            for (const auto &s : lp.segs) {
                if (seg_min_dist(s, cx2, cy2) <= r + 1e-4) return false;
            }
        }
        return true;
    };
    if (!check_disjoint_from(host.meta.profile_loops, /*skip_first_outer=*/true)) return false;
    if ((is_through || blind_top || boss_top)
        && !check_disjoint_from(host.meta.occupied_top, /*skip_first_outer=*/false)) return false;
    if ((is_through || blind_bot || boss_bot)
        && !check_disjoint_from(host.meta.occupied_bot, /*skip_first_outer=*/false)) return false;
    /* P0-A: Reject opposing blind pockets whose 3D cylinders collide (2D overlap AND z-interval overlap)! */
    if (blind_top) {
        for (const auto &pk : host.meta.pockets_bot) {
            if (cz0 <= pk.z1 + 1e-4 && hz1 >= pk.z0 - 1e-4
                && !check_disjoint_from({pk.loop}, /*skip_first_outer=*/false)) {
                return false;
            }
        }
    }
    if (blind_bot) {
        for (const auto &pk : host.meta.pockets_top) {
            if (hz0 <= pk.z1 + 1e-4 && cz1 >= pk.z0 - 1e-4
                && !check_disjoint_from({pk.loop}, /*skip_first_outer=*/false)) {
                return false;
            }
        }
    }

    auto make_circle_loop = [&](bool is_hole) -> AnalyticLoop2D {
        AnalyticLoop2D clp;
        clp.is_hole = is_hole;
        double px[4] = {cx2 + r, cx2, cx2 - r, cx2};
        double py[4] = {cy2, is_hole ? (cy2 - r) : (cy2 + r), cy2, is_hole ? (cy2 + r) : (cy2 - r)};
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            clp.segs.push_back({true, px[k], py[k], px[kn], py[kn], cx2, cy2, r, !is_hole, 0u});
        }
        return clp;
    };

    /* Case A: Through-hole DIFFERENCE (cylinder spans entire host z-range [hz0, hz1]).
     * When host has NO prior 3D features, rebuild cleanly via build_analytic_extrude_2d;
     * when host ALREADY has 3D features (blind pockets / bosses), cut the through-hole
     * DIRECTLY in-place into BOTH caps (face 0 & face 1) so existing 3D features are preserved! */
    if (is_through) {
        if (!host.meta.has_3d_features) {
            std::vector<AnalyticLoop2D> new_lps = host.meta.profile_loops;
            new_lps.push_back(make_circle_loop(/*is_hole=*/true));
            return build_analytic_extrude_2d(host.meta.orig, host.meta.u_ax, host.meta.v_ax, n,
                                             hz0, hz1, new_lps, host.meta.bot_entity, host.meta.top_entity,
                                             host.default_color_rgba, out, err);
        }
        if (host.faces.size() < 2u) return false;
        out = host;
        out.has_vkab_grid = false;
        auto to_3d = [&](double x2, double y2, double zz) -> Vec3d {
            return host.meta.orig + host.meta.u_ax * x2 + host.meta.v_ax * y2 + n * zz;
        };
        /* Ring runs CW around +n: +ec_t[0..3] is inner hole on top cap (face 1),
         * -ec_b[3..0] is CCW around +n == CW viewed from -n (inner hole on bottom cap face 0)! */
        double px[4] = {cx2 + r, cx2, cx2 - r, cx2};
        double py[4] = {cy2, cy2 - r, cy2, cy2 + r};
        uint32_t vb[4], vt[4], eb[4], et[4], ev[4];
        Vec3d c_bot = to_3d(cx2, cy2, hz0);
        Vec3d c_top = to_3d(cx2, cy2, hz1);
        for (int k = 0; k < 4; k++) {
            vb[k] = out.add_vert(to_3d(px[k], py[k], hz0));
            vt[k] = out.add_vert(to_3d(px[k], py[k], hz1));
            ev[k] = out.add_edge_line(vb[k], vt[k]);
        }
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            Vec3d r0 = to_3d(px[k], py[k], hz0) - c_bot;
            eb[k] = out.add_edge_circle(vb[k], vb[kn], make_s6_frame(c_bot, n * -1.0, r0), u6_u64(r));
            et[k] = out.add_edge_circle(vt[k], vt[kn], make_s6_frame(c_top, n * -1.0, r0), u6_u64(r));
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
        all_face_loops[0].push_back({
            -static_cast<int>(eb[3] + 1u), -static_cast<int>(eb[2] + 1u),
            -static_cast<int>(eb[1] + 1u), -static_cast<int>(eb[0] + 1u)
        });
        all_face_loops[1].push_back({
            static_cast<int>(et[0] + 1u), static_cast<int>(et[1] + 1u),
            static_cast<int>(et[2] + 1u), static_cast<int>(et[3] + 1u)
        });
        auto old_faces = out.faces;
        auto old_fmeta = out.face_meta;
        out.loops.clear(); out.hes.clear(); out.faces.clear(); out.face_meta.clear();
        out.shells[0].face_start = 0u; out.shells[0].face_cnt = 0u;
        for (size_t fi = 0; fi < old_faces.size(); fi++) {
            out.add_face_loops(old_faces[fi].surf_kind, old_faces[fi].orient,
                               old_faces[fi].frame, old_faces[fi].r_major_s, old_faces[fi].r_minor_s,
                               all_face_loops[fi], old_fmeta[fi].entity_id, old_fmeta[fi].color_rgba);
        }
        /* 4 inward cylindrical walls (orient=0): +eb[k] (CW around +n), +ev[kn] (+n), -et[k], -ev[k]. */
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            double a0 = std::atan2(py[k] - cy2, px[k] - cx2);
            double amid = a0 - 0.25 * kPi;
            Vec3d opp_ref = (host.meta.u_ax * (-std::cos(amid)) + host.meta.v_ax * (-std::sin(amid))).unit();
            out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, 0u,
                               make_s6_frame(c_bot, n, opp_ref), u6_u64(r), 0ULL,
                               {static_cast<int>(eb[k] + 1u), static_cast<int>(ev[kn] + 1u),
                                -static_cast<int>(et[k] + 1u), -static_cast<int>(ev[k] + 1u)},
                               0u, cyl.default_color_rgba);
        }
        if (!out.finalize_twins(err)) return false;
        out.exact_volume = host.exact_volume - kPi * r * r * (hz1 - hz0);
        out.meta = host.meta;
        out.meta.kind = AnalyticPrimKind::EXTRUDE_2D;
        out.meta.has_3d_features = true;
        out.meta.profile_loops.push_back(make_circle_loop(/*is_hole=*/true));
        out.recompute_bbox();
        return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
    }

    if (blind_top || blind_bot || boss_top || boss_bot) {
        /* Modify the exact host shell directly by cutting a circular inner loop in the contacted cap
         * and attaching the cylindrical wall + floor/top cap! (100% exact, 0 leaks, StepExportV3 verified!) */
        out = host;
        out.has_vkab_grid = false;
        out.meta.kind = AnalyticPrimKind::GENERAL;
        /* In build_analytic_extrude_2d, face 0 = bottom cap (-n at hz0), face 1 = top cap (+n at hz1). */
        uint32_t cap_fid = (blind_top || boss_top) ? 1u : 0u;
        double z_cap = (cap_fid == 1u) ? hz1 : hz0;
        double z_end = blind_top ? cz0 : (blind_bot ? cz1 : (boss_top ? cz1 : cz0));
        bool is_pocket = (blind_top || blind_bot);
        auto to_3d = [&](double x2, double y2, double zz) -> Vec3d {
            return host.meta.orig + host.meta.u_ax * x2 + host.meta.v_ax * y2 + n * zz;
        };
        bool ring_ccw_n = (cap_fid == 0u);
        double px[4] = {cx2 + r, cx2, cx2 - r, cx2};
        double py[4] = {cy2, ring_ccw_n ? (cy2 + r) : (cy2 - r), cy2, ring_ccw_n ? (cy2 - r) : (cy2 + r)};
        uint32_t vc[4], ve[4], ec[4], ee[4], ev[4];
        Vec3d c_cap = to_3d(cx2, cy2, z_cap);
        Vec3d c_end = to_3d(cx2, cy2, z_end);
        Vec3d ring_ax = ring_ccw_n ? n : (n * -1.0);
        for (int k = 0; k < 4; k++) {
            vc[k] = out.add_vert(to_3d(px[k], py[k], z_cap));
            ve[k] = out.add_vert(to_3d(px[k], py[k], z_end));
            ev[k] = out.add_edge_line(vc[k], ve[k]);
        }
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            Vec3d r0 = to_3d(px[k], py[k], z_cap) - c_cap;
            ec[k] = out.add_edge_circle(vc[k], vc[kn], make_s6_frame(c_cap, ring_ax, r0), u6_u64(r));
            ee[k] = out.add_edge_circle(ve[k], ve[kn], make_s6_frame(c_end, ring_ax, r0), u6_u64(r));
        }

        /* Rebuild loops/hes contiguously so cap_fid gets the new inner loop! */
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
        all_face_loops[cap_fid].push_back({
            static_cast<int>(ec[0] + 1u), static_cast<int>(ec[1] + 1u),
            static_cast<int>(ec[2] + 1u), static_cast<int>(ec[3] + 1u)
        });

        auto old_faces = out.faces;
        auto old_fmeta = out.face_meta;
        out.loops.clear(); out.hes.clear(); out.faces.clear(); out.face_meta.clear();
        out.shells[0].face_start = 0u; out.shells[0].face_cnt = 0u;
        for (size_t fi = 0; fi < old_faces.size(); fi++) {
            out.add_face_loops(old_faces[fi].surf_kind, old_faces[fi].orient,
                               old_faces[fi].frame, old_faces[fi].r_major_s, old_faces[fi].r_minor_s,
                               all_face_loops[fi], old_fmeta[fi].entity_id, old_fmeta[fi].color_rgba);
        }
        uint32_t wall_orient = is_pocket ? 0u : 1u;
        for (int k = 0; k < 4; k++) {
            int kn = (k + 1) & 3;
            double a0 = std::atan2(py[k] - cy2, px[k] - cx2);
            double da = ring_ccw_n ? (0.5 * kPi) : (-0.5 * kPi);
            double amid = a0 + 0.5 * da;
            Vec3d opp_ref = (host.meta.u_ax * (-std::cos(amid)) + host.meta.v_ax * (-std::sin(amid))).unit();
            out.add_face_1loop(BREP_STEPV3_SURF_CYLINDER, wall_orient,
                               make_s6_frame(c_cap, n, opp_ref), u6_u64(r), 0ULL,
                               {-static_cast<int>(ec[k] + 1u), static_cast<int>(ev[k] + 1u),
                                static_cast<int>(ee[k] + 1u), -static_cast<int>(ev[kn] + 1u)},
                               0u, cyl.default_color_rgba);
        }
        Vec3d end_n = (cap_fid == 1u) ? n : (n * -1.0);
        /* P2-2: pick matching bottom/top cap entity cleanly without redundant ternary. */
        uint32_t end_ent = (blind_top || boss_bot) ? cyl.meta.bot_entity : cyl.meta.top_entity;
        out.add_face_1loop(BREP_STEPV3_SURF_PLANE, 1u, make_s6_frame(c_end, end_n, host.meta.u_ax),
                           0ULL, 0ULL,
                           {-static_cast<int>(ee[3] + 1u), -static_cast<int>(ee[2] + 1u),
                            -static_cast<int>(ee[1] + 1u), -static_cast<int>(ee[0] + 1u)},
                           end_ent, cyl.default_color_rgba);

        if (!out.finalize_twins(err)) return false;
        double cyl_vol = kPi * r * r * std::fabs(z_end - z_cap);
        out.exact_volume = is_pocket ? (host.exact_volume - cyl_vol) : (host.exact_volume + cyl_vol);
        /* P0-1 / P0-A: preserve host extrude frame, set has_3d_features=true, and record occupied cap loop
         * & pocket z-interval SEPARATELY from profile_loops! */
        out.meta = host.meta;
        out.meta.kind = AnalyticPrimKind::EXTRUDE_2D;
        out.meta.has_3d_features = true;
        AnalyticLoop2D occ_lp = make_circle_loop(/*is_hole=*/true);
        double pz0 = std::min(z_cap, z_end), pz1 = std::max(z_cap, z_end);
        if (cap_fid == 1u) {
            out.meta.occupied_top.push_back(occ_lp);
            if (is_pocket) out.meta.pockets_top.push_back({occ_lp, pz0, pz1});
        } else {
            out.meta.occupied_bot.push_back(occ_lp);
            if (is_pocket) out.meta.pockets_bot.push_back({occ_lp, pz0, pz1});
        }
        out.recompute_bbox();
        return validate_analytic_solid_x64(out, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err);
    }
    return false;
}

/* ============================================================================
 * 5. Watertight Analytical Tessellation (`StrictAnalyticSolid` -> Triangle Mesh)
 *    Uses verified `earclip_face_2d` for planar faces & matching edge discretizations!
 * ============================================================================ */

struct StrictTri3 {
    Vec3d    a, b, c;
    Vec3d    na, nb, nc;
    uint32_t face_entity = 0u;
    uint32_t color_rgba  = 0xFF80A0C0u;
};

inline void sample_step_v3_edge(const StrictAnalyticSolid &sol, uint32_t eid,
                                bool forward, int arc_segs, std::vector<Vec3d> &pts_out) {
    const BrepStepV3Edge &e = sol.edges[eid];
    Vec3d ps = from_s6_vec3(sol.verts[e.v_start].pt);
    Vec3d pe = from_s6_vec3(sol.verts[e.v_end].pt);
    std::vector<Vec3d> tmp;
    if (e.curve_kind == BREP_STEPV3_CURVE_LINE) {
        tmp.push_back(ps);
        tmp.push_back(pe);
    } else if (e.curve_kind == BREP_STEPV3_CURVE_CIRCLE || e.curve_kind == BREP_STEPV3_CURVE_ELLIPSE) {
        Vec3d ctr = from_s6_vec3(e.frame.orig);
        Vec3d ax  = from_s6_vec3(e.frame.ax).unit();
        Vec3d rx  = from_s6_vec3(e.frame.ref_dir).unit();
        Vec3d ry  = ax.cross(rx).unit();
        double ra = static_cast<double>(e.param0_s) * 1e-6;
        double rb = (e.curve_kind == BREP_STEPV3_CURVE_ELLIPSE) ? (static_cast<double>(e.param1_s) * 1e-6) : ra;
        Vec3d d0 = ps - ctr, d1 = pe - ctr;
        double t0 = std::atan2(d0.dot(ry) / rb, d0.dot(rx) / ra);
        double t1 = std::atan2(d1.dot(ry) / rb, d1.dot(rx) / ra);
        double dt = t1 - t0;
        while (dt <= 1e-9) dt += 2.0 * kPi;
        int n = std::max(2, static_cast<int>(std::ceil(dt / (2.0 * kPi) * static_cast<double>(arc_segs))));
        tmp.reserve(static_cast<size_t>(n + 1));
        tmp.push_back(ps);
        for (int k = 1; k < n; k++) {
            double th = t0 + dt * (static_cast<double>(k) / static_cast<double>(n));
            tmp.push_back(ctr + rx * (ra * std::cos(th)) + ry * (rb * std::sin(th)));
        }
        tmp.push_back(pe);
    } else if ((e.curve_kind == BREP_STEPV3_CURVE_BSPLINE || e.curve_kind == BREP_STEPV3_CURVE_RAT_BSPLINE)
               && e.bs_deg == 3u && e.bs_ctrl_cnt == 4u) {
        Vec3d p0 = from_s6_vec3(sol.ctrl_pts[e.bs_ctrl_st + 0u].pt);
        Vec3d p1 = from_s6_vec3(sol.ctrl_pts[e.bs_ctrl_st + 1u].pt);
        Vec3d p2 = from_s6_vec3(sol.ctrl_pts[e.bs_ctrl_st + 2u].pt);
        Vec3d p3 = from_s6_vec3(sol.ctrl_pts[e.bs_ctrl_st + 3u].pt);
        const int n = 4;
        tmp.push_back(ps);
        for (int k = 1; k < n; k++) {
            double u = static_cast<double>(k) / static_cast<double>(n), v = 1.0 - u;
            tmp.push_back(p0*(v*v*v) + p1*(3*v*v*u) + p2*(3*v*u*u) + p3*(u*u*u));
        }
        tmp.push_back(pe);
    } else {
        tmp.push_back(ps);
        tmp.push_back(pe);
    }
    if (!forward) std::reverse(tmp.begin(), tmp.end());
    pts_out = std::move(tmp);
}

inline bool tessellate_analytic_solid(const StrictAnalyticSolid &sol, int curve_segs,
                                      std::vector<StrictTri3> &out_tris, std::string &err) {
    if (!sol.valid()) return fail(err, "cannot tessellate invalid analytic solid");
    out_tris.clear();
    const int nseg = std::max(curve_segs, 16);

    auto surf_normal = [](const BrepStepV3Face &f, const Vec3d &p) -> Vec3d {
        Vec3d o = from_s6_vec3(f.frame.orig);
        Vec3d z = from_s6_vec3(f.frame.ax).unit();
        double sgn = f.orient ? 1.0 : -1.0;
        if (f.surf_kind == BREP_STEPV3_SURF_PLANE) return z * sgn;
        if (f.surf_kind == BREP_STEPV3_SURF_CYLINDER) {
            Vec3d d = p - o;
            Vec3d rad = d - z * d.dot(z);
            return rad.unit() * sgn;
        }
        if (f.surf_kind == BREP_STEPV3_SURF_SPHERE) {
            return (p - o).unit() * sgn;
        }
        if (f.surf_kind == BREP_STEPV3_SURF_CONE) {
            Vec3d d = p - o;
            double h = d.dot(z);
            Vec3d rad = (d - z * h).unit();
            double alpha = static_cast<double>(f.r_minor_s) * 1e-6;
            return (rad * std::cos(alpha) - z * std::sin(alpha)).unit() * sgn;
        }
        if (f.surf_kind == BREP_STEPV3_SURF_TORUS) {
            Vec3d d = p - o;
            Vec3d dp = d - z * d.dot(z);
            double R = static_cast<double>(f.r_major_s) * 1e-6;
            Vec3d ring_c = o + dp.unit() * R;
            return (p - ring_c).unit() * sgn;
        }
        return z;
    };

    for (size_t fi = 0; fi < sol.faces.size(); fi++) {
        const BrepStepV3Face &f = sol.faces[fi];
        const AnalyticFaceMeta fm = (fi < sol.face_meta.size()) ? sol.face_meta[fi] : AnalyticFaceMeta{};
        const bool is_void = (sol.shells[f.shell_id].is_void != 0u);

        /* Collect discretized boundary loops for this face. */
        std::vector<std::vector<Vec3d>> loop_pts(f.loop_cnt);
        for (uint32_t lk = 0; lk < f.loop_cnt; lk++) {
            const BrepStepV3Loop &lp = sol.loops[f.loop_start + lk];
            for (uint32_t hk = 0; hk < lp.he_cnt; hk++) {
                const BrepStepV3He &he = sol.hes[lp.he_start + hk];
                std::vector<Vec3d> epts;
                sample_step_v3_edge(sol, he.geom_edge_id, he.sense == 1u, nseg, epts);
                for (size_t k = 0; k + 1 < epts.size(); k++) {
                    loop_pts[lk].push_back(epts[k]);
                }
            }
        }

        if (f.surf_kind == BREP_STEPV3_SURF_PLANE) {
            Vec3d o = from_s6_vec3(f.frame.orig);
            Vec3d fn = from_s6_vec3(f.frame.ax).unit() * (f.orient ? 1.0 : -1.0);
            if (is_void) fn = fn * -1.0;
            Vec3d u = from_s6_vec3(f.frame.ref_dir).unit();
            Vec3d v = fn.cross(u).unit();
            std::vector<Vec3d> all3;
            std::vector<std::pair<double, double>> uv;
            std::vector<VkPolyLoop2> lps2;
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            for (size_t lk = 0; lk < loop_pts.size(); lk++) {
                const auto &lp = loop_pts[lk];
                if (lp.size() < 3) continue;
                lps2.push_back({all3.size(), lp.size()});
                for (const auto &p : lp) {
                    Vec3d d = p - o;
                    double uu = d.dot(u), vv = d.dot(v);
                    all3.push_back(p);
                    uv.push_back({uu, vv});
                    umin = std::min(umin, uu); umax = std::max(umax, uu);
                    vmin = std::min(vmin, vv); vmax = std::max(vmax, vv);
                }
            }
            if (lps2.empty()) continue;
            double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9});
            double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
            std::vector<VkPolyPt2> pts2(uv.size());
            for (size_t i = 0; i < uv.size(); i++) {
                pts2[i] = {static_cast<int64_t>(std::llround((uv[i].first - uc) * sc)),
                           static_cast<int64_t>(std::llround((uv[i].second - vc) * sc))};
            }
            /* Ensure outer loop is CCW and hole loops are CW in (u, v) for earclip_face_2d. */
            std::vector<VkPolyTri2> tris;
            int64_t a2 = 0;
            if (!earclip_face_2d(pts2, lps2, tris, a2)) {
                /* Flip v if face loop was CW in (u,v). */
                for (auto &p2 : pts2) p2.v = -p2.v;
                if (!earclip_face_2d(pts2, lps2, tris, a2)) {
                    return fail(err, "verified earclip_face_2d failed on planar analytic face");
                }
            }
            for (const auto &t : tris) {
                Vec3d p0 = all3[static_cast<size_t>(t.i0)];
                Vec3d p1 = all3[static_cast<size_t>(t.i1)];
                Vec3d p2 = all3[static_cast<size_t>(t.i2)];
                Vec3d tn = (p1 - p0).cross(p2 - p0);
                if (tn.norm() < 1e-12) continue;
                if (tn.dot(fn) < 0.0) std::swap(p1, p2);
                out_tris.push_back({p0, p1, p2, fn, fn, fn, fm.entity_id, fm.color_rgba});
            }
        } else if ((f.surf_kind == BREP_STEPV3_SURF_CYLINDER || f.surf_kind == BREP_STEPV3_SURF_CONE)
                   && f.loop_cnt == 1u && sol.loops[f.loop_start].he_cnt == 4u) {
            /* Quad strip between opposite curved edges (he 0 = bottom arc, he 2 = top arc reversed). */
            const BrepStepV3Loop &lp = sol.loops[f.loop_start];
            std::vector<Vec3d> bot_e, top_e;
            sample_step_v3_edge(sol, sol.hes[lp.he_start + 0u].geom_edge_id,
                                sol.hes[lp.he_start + 0u].sense == 1u, nseg, bot_e);
            sample_step_v3_edge(sol, sol.hes[lp.he_start + 2u].geom_edge_id,
                                sol.hes[lp.he_start + 2u].sense == 0u, nseg, top_e);
            if (bot_e.size() == top_e.size() && bot_e.size() >= 2) {
                for (size_t k = 0; k + 1 < bot_e.size(); k++) {
                    Vec3d b0 = bot_e[k], b1 = bot_e[k + 1], t0 = top_e[k], t1 = top_e[k + 1];
                    Vec3d nb0 = surf_normal(f, b0), nb1 = surf_normal(f, b1);
                    Vec3d nt0 = surf_normal(f, t0), nt1 = surf_normal(f, t1);
                    if (is_void) { nb0 = nb0*-1; nb1 = nb1*-1; nt0 = nt0*-1; nt1 = nt1*-1; }
                    if (((b1 - b0).cross(t1 - b0)).dot(nb0) >= 0.0) {
                        out_tris.push_back({b0, b1, t1, nb0, nb1, nt1, fm.entity_id, fm.color_rgba});
                        out_tris.push_back({b0, t1, t0, nb0, nt1, nt0, fm.entity_id, fm.color_rgba});
                    } else {
                        out_tris.push_back({b0, t1, b1, nb0, nt1, nb1, fm.entity_id, fm.color_rgba});
                        out_tris.push_back({b0, t0, t1, nb0, nt0, nt1, fm.entity_id, fm.color_rgba});
                    }
                }
                continue;
            }
            /* Fallback: fan triangulation from boundary centroid projected to surface. */
            const auto &bnd = loop_pts[0];
            if (bnd.size() >= 3) {
                Vec3d mid{};
                for (const auto &p : bnd) mid = mid + p;
                mid = mid * (1.0 / static_cast<double>(bnd.size()));
                for (size_t k = 0; k < bnd.size(); k++) {
                    Vec3d p0 = bnd[k], p1 = bnd[(k + 1) % bnd.size()];
                    Vec3d n0 = surf_normal(f, p0), n1 = surf_normal(f, p1), nm = surf_normal(f, mid);
                    if (is_void) { n0 = n0*-1; n1 = n1*-1; nm = nm*-1; }
                    if (((p1 - mid).cross(p0 - mid)).dot(nm) > 0.0) std::swap(p0, p1), std::swap(n0, n1);
                    out_tris.push_back({mid, p0, p1, nm, n0, n1, fm.entity_id, fm.color_rgba});
                }
            }
        } else {
            /* Curved surface patch (Sphere / Torus / Cone apex / Steinmetz / Viviani):
             * Exact fan from surface-projected centroid sharing exact boundary vertices -> watertight! */
            const auto &bnd = loop_pts[0];
            if (bnd.size() < 3) continue;
            Vec3d mid{};
            for (const auto &p : bnd) mid = mid + p;
            mid = mid * (1.0 / static_cast<double>(bnd.size()));
            Vec3d o = from_s6_vec3(f.frame.orig);
            Vec3d z = from_s6_vec3(f.frame.ax).unit();
            if (f.surf_kind == BREP_STEPV3_SURF_SPHERE) {
                double R = static_cast<double>(f.r_major_s) * 1e-6;
                Vec3d d = (mid - o).unit();
                if (d.norm() > 0.5) mid = o + d * R;
            } else if (f.surf_kind == BREP_STEPV3_SURF_TORUS) {
                double R = static_cast<double>(f.r_major_s) * 1e-6;
                double r = static_cast<double>(f.r_minor_s) * 1e-6;
                Vec3d d = mid - o;
                Vec3d dp = (d - z * d.dot(z)).unit();
                Vec3d rc = o + dp * R;
                Vec3d dm = (mid - rc).unit();
                if (dm.norm() > 0.5) mid = rc + dm * r;
            } else if (f.surf_kind == BREP_STEPV3_SURF_CYLINDER) {
                double R = static_cast<double>(f.r_major_s) * 1e-6;
                Vec3d d = mid - o;
                double h = d.dot(z);
                Vec3d rad = (d - z * h).unit();
                if (rad.norm() > 0.5) mid = o + z * h + rad * R;
            }
            Vec3d nm = surf_normal(f, mid);
            if (is_void) nm = nm * -1.0;
            for (size_t k = 0; k < bnd.size(); k++) {
                Vec3d p0 = bnd[k], p1 = bnd[(k + 1) % bnd.size()];
                if ((p1 - p0).norm() < 1e-12) continue;
                Vec3d n0 = surf_normal(f, p0), n1 = surf_normal(f, p1);
                if (is_void) { n0 = n0*-1; n1 = n1*-1; }
                Vec3d tn = (p0 - mid).cross(p1 - mid);
                if (tn.norm() < 1e-12) continue;
                if (tn.dot(nm) < 0.0) {
                    out_tris.push_back({mid, p1, p0, nm, n1, n0, fm.entity_id, fm.color_rgba});
                } else {
                    out_tris.push_back({mid, p0, p1, nm, n0, n1, fm.entity_id, fm.color_rgba});
                }
            }
        }
    }
    return !out_tris.empty() ? true : fail(err, "analytic tessellation produced zero triangles");
}

} // namespace slvs_vkstrict

#endif /* SOLVESPACE_VKERNEL_STRICT_ANALYTIC_BOOLS_HPP */
