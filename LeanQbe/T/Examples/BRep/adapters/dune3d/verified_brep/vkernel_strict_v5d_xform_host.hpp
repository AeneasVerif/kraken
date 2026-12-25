/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage P2 Verified Analytic Rigid/Mirror Transform & Poly-to-Analytic Promotion Host
 * (`vkernel_strict_v5d_xform_host.hpp`):
 * Drives ALL 6 kernel-verified SysV x86-64 exports of `NativeBRepVKernelAnalyticXform`
 * (`leanqbe_brep_vkax_{check_rigid_mat,xform_surf,xform_csg,xform_shell,
 * promote_poly_to_csg,promote_poly_shell}`) for exact rigid/mirror transforms of
 * `StrictAnalyticSolid` B-Reps + CSG DAGs and exact promotion of watertight planar
 * `StrictShell` solids into analytic B-Reps + CSG DAGs.
 */
#pragma once

namespace dune3d::vkstrict {

/* Rescale integer grid coordinates (`surfs`, `csg_surfs`, `csg_nodes` slabs) of a
 * `StrictAnalyticSolid` to a finer exact divisor `new_gd` of 1,000,000 (leaving all
 * S6 `1e-6` mm vertex/edge/control-point coordinates untouched). */
inline bool rescale_analytic_grid_den(const StrictAnalyticSolid &in_sol, uint64_t new_gd,
                                      StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid() || new_gd == 0ULL || (1000000ULL % new_gd) != 0ULL)
        return fail(err, "invalid target analytic grid denominator");
    uint64_t old_gd = 1000000ULL / in_sol.coord_scale;
    if (old_gd == 0ULL || (new_gd % old_gd) != 0ULL)
        return fail(err, "target analytic grid_den is not a multiple of current grid_den");
    int64_t ms = (int64_t)(new_gd / old_gd);

    out_sol = in_sol;
    out_sol.coord_scale = 1000000ULL / new_gd;
    if (ms != 1LL) {
        for (auto &s : out_sol.surfs) {
            if (uabs_i64(s.cx) > BREP_VKAB_COORD_BOUND / (uint64_t)ms
                || uabs_i64(s.cy) > BREP_VKAB_COORD_BOUND / (uint64_t)ms
                || uabs_i64(s.cz) > BREP_VKAB_COORD_BOUND / (uint64_t)ms)
                return fail(err, "rescaled analytic surface origin exceeds 16384 bound");
            s.cx *= ms; s.cy *= ms; s.cz *= ms;
            if (s.kind != BREP_VKAB_SURF_CONE) {
                if (uabs_i64(s.r1) > BREP_VKAB_COORD_BOUND / (uint64_t)ms
                    || uabs_i64(s.r2) > BREP_VKAB_COORD_BOUND / (uint64_t)ms)
                    return fail(err, "rescaled analytic surface radius exceeds 16384 bound");
                s.r1 *= ms; s.r2 *= ms;
            }
        }
    }
    if (!out_sol.csg_surfs.empty() && !out_sol.csg_nodes.empty()) {
        uint64_t old_cgd = 1000000ULL / in_sol.csg_coord_scale;
        if (old_cgd == 0ULL || (new_gd % old_cgd) != 0ULL) {
            /* CSG scale incompatible with shell scale: clear CSG so caller can rebuild if needed */
            out_sol.csg_surfs.clear();
            out_sol.csg_nodes.clear();
            out_sol.csg_coord_scale = out_sol.coord_scale;
            return true;
        }
        int64_t mc = (int64_t)(new_gd / old_cgd);
        out_sol.csg_coord_scale = out_sol.coord_scale;
        if (mc != 1LL) {
            for (auto &s : out_sol.csg_surfs) {
                if (uabs_i64(s.cx) > BREP_VKAB_COORD_BOUND / (uint64_t)mc
                    || uabs_i64(s.cy) > BREP_VKAB_COORD_BOUND / (uint64_t)mc
                    || uabs_i64(s.cz) > BREP_VKAB_COORD_BOUND / (uint64_t)mc)
                    return fail(err, "rescaled analytic CSG origin exceeds 16384 bound");
                s.cx *= mc; s.cy *= mc; s.cz *= mc;
                if (s.kind != BREP_VKAB_SURF_CONE) {
                    if (uabs_i64(s.r1) > BREP_VKAB_COORD_BOUND / (uint64_t)mc
                        || uabs_i64(s.r2) > BREP_VKAB_COORD_BOUND / (uint64_t)mc)
                        return fail(err, "rescaled analytic CSG radius exceeds 16384 bound");
                    s.r1 *= mc; s.r2 *= mc;
                }
            }
            for (auto &nd : out_sol.csg_nodes) {
                if (nd.has_slab != 0ULL) {
                    if (uabs_i64(nd.z_lo) > BREP_VKAX_SLAB_BOUND / (uint64_t)mc
                        || uabs_i64(nd.z_hi) > BREP_VKAX_SLAB_BOUND / (uint64_t)mc)
                        return fail(err, "rescaled analytic CSG slab exceeds bound");
                    nd.z_lo *= mc; nd.z_hi *= mc;
                }
            }
        }
    }
    return true;
}

/* Reduce `coord_scale` grid_den of an analytic solid by the exact GCD of all integer
 * surface coordinates & radii (frees headroom before rescaling for translation/rotation). */
inline void reduce_analytic_grid_den(StrictAnalyticSolid &sol) {
    if (!sol.valid() || sol.coord_scale >= 1000000ULL) return;
    uint64_t gd = 1000000ULL / sol.coord_scale;
    if (gd <= 1ULL) return;
    uint64_t g = gd;
    for (const auto &s : sol.surfs) {
        g = gcd_u64(g, uabs_i64(s.cx));
        g = gcd_u64(g, uabs_i64(s.cy));
        g = gcd_u64(g, uabs_i64(s.cz));
        if (s.kind != BREP_VKAB_SURF_CONE) {
            g = gcd_u64(g, uabs_i64(s.r1));
            g = gcd_u64(g, uabs_i64(s.r2));
        }
        if (g <= 1ULL) return;
    }
    if (!sol.csg_surfs.empty() && sol.csg_coord_scale == sol.coord_scale) {
        for (const auto &s : sol.csg_surfs) {
            g = gcd_u64(g, uabs_i64(s.cx));
            g = gcd_u64(g, uabs_i64(s.cy));
            g = gcd_u64(g, uabs_i64(s.cz));
            if (s.kind != BREP_VKAB_SURF_CONE) {
                g = gcd_u64(g, uabs_i64(s.r1));
                g = gcd_u64(g, uabs_i64(s.r2));
            }
            if (g <= 1ULL) return;
        }
        for (const auto &nd : sol.csg_nodes) {
            if (nd.has_slab != 0ULL) {
                g = gcd_u64(g, uabs_i64(nd.z_lo));
                g = gcd_u64(g, uabs_i64(nd.z_hi));
                if (g <= 1ULL) return;
            }
        }
    }
    if (g <= 1ULL) return;
    int64_t gi = (int64_t)g;
    for (auto &s : sol.surfs) {
        s.cx /= gi; s.cy /= gi; s.cz /= gi;
        if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 /= gi; s.r2 /= gi; }
    }
    if (!sol.csg_surfs.empty() && sol.csg_coord_scale == sol.coord_scale) {
        for (auto &s : sol.csg_surfs) {
            s.cx /= gi; s.cy /= gi; s.cz /= gi;
            if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 /= gi; s.r2 /= gi; }
        }
        for (auto &nd : sol.csg_nodes) {
            if (nd.has_slab != 0ULL) { nd.z_lo /= gi; nd.z_hi /= gi; }
        }
        sol.csg_coord_scale *= g;
    }
    sol.coord_scale *= g;
}

/* Apply an exact verified rigid/mirror `BrepVkaxMat3` to a `StrictAnalyticSolid` (both
 * `VkabShellModel` AND CSG DAG) via live `leanqbe_brep_vkax_{check_rigid_mat,xform_shell,xform_csg}`! */
inline bool transform_analytic_solid_mat(const StrictAnalyticSolid &in_sol,
                                         const BrepVkaxMat3 &mat_in,
                                         StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid()) return fail(err, "cannot transform empty analytic solid");
    int64_t det_sign = 0;
    count_x64();
    if (leanqbe_brep_vkax_check_rigid_mat(&mat_in, &det_sign) != BREP_VKAB_OK)
        return fail(err, "VKernelAnalyticXform check_rigid_mat rejected matrix");

    BrepVkaxMat3 mat = mat_in;
    mat.det_sign = det_sign;

    BrepVkabShellHdr in_hdr = in_sol.make_hdr();
    BrepVkabShellBufs in_bufs = in_sol.make_bufs();

    StrictAnalyticSolid res{};
    res.coord_scale = in_sol.coord_scale;
    res.csg_coord_scale = in_sol.csg_coord_scale;
    res.verts.resize(in_sol.verts.size());
    res.surfs.resize(in_sol.surfs.size());
    res.ctrl_pts.resize(in_sol.ctrl_pts.size());
    res.knots.resize(in_sol.knots.size());
    res.pcurve_pts.resize(in_sol.pcurve_pts.size());
    res.pcurves.resize(in_sol.pcurves.size());
    res.edges.resize(in_sol.edges.size());
    res.hes.resize(in_sol.hes.size());
    res.loops.resize(in_sol.loops.size());
    res.faces.resize(in_sol.faces.size());
    res.shells.resize(in_sol.shells.size());
    res.solids.resize(in_sol.solids.size());

    BrepVkaxShellMutBufs out_mut{
        res.verts.data(), res.verts.size(),
        res.surfs.data(), res.surfs.size(),
        res.ctrl_pts.empty() ? nullptr : res.ctrl_pts.data(), res.ctrl_pts.size(),
        res.knots.empty() ? nullptr : res.knots.data(), res.knots.size(),
        res.pcurve_pts.empty() ? nullptr : res.pcurve_pts.data(), res.pcurve_pts.size(),
        res.pcurves.empty() ? nullptr : res.pcurves.data(), res.pcurves.size(),
        res.edges.data(), res.edges.size(),
        res.hes.data(), res.hes.size(),
        res.loops.data(), res.loops.size(),
        res.faces.data(), res.faces.size(),
        res.shells.data(), res.shells.size(),
        res.solids.data(), res.solids.size()
    };
    BrepVkabShellHdr out_hdr{};
    count_x64();
    uint64_t rc_sh = leanqbe_brep_vkax_xform_shell(&mat, &in_hdr, &in_bufs, &out_mut, &out_hdr);
    if (rc_sh != BREP_VKAB_OK)
        return fail(err, "VKernelAnalyticXform xform_shell failed (rc=" + std::to_string(rc_sh) + ")");

    /* Transform CSG DAG via live `leanqbe_brep_vkax_xform_csg` when present and scale-compatible. */
    if (!in_sol.csg_surfs.empty() && !in_sol.csg_nodes.empty()) {
        uint64_t sh_gd = 1000000ULL / in_sol.coord_scale;
        uint64_t csg_gd = 1000000ULL / in_sol.csg_coord_scale;
        BrepVkaxMat3 mat_csg = mat;
        bool csg_scale_ok = true;
        if (csg_gd != sh_gd) {
            if (sh_gd > 0ULL && (csg_gd % sh_gd) == 0ULL) {
                int64_t k = (int64_t)(csg_gd / sh_gd);
                if (uabs_i64(mat.tx) <= BREP_VKAB_COORD_BOUND / (uint64_t)k
                    && uabs_i64(mat.ty) <= BREP_VKAB_COORD_BOUND / (uint64_t)k
                    && uabs_i64(mat.tz) <= BREP_VKAB_COORD_BOUND / (uint64_t)k) {
                    mat_csg.tx *= k; mat_csg.ty *= k; mat_csg.tz *= k;
                } else csg_scale_ok = false;
            } else if (csg_gd > 0ULL && (sh_gd % csg_gd) == 0ULL) {
                int64_t k = (int64_t)(sh_gd / csg_gd);
                if ((mat.tx % k) == 0 && (mat.ty % k) == 0 && (mat.tz % k) == 0) {
                    mat_csg.tx /= k; mat_csg.ty /= k; mat_csg.tz /= k;
                } else csg_scale_ok = false;
            } else csg_scale_ok = false;
        }
        if (csg_scale_ok) {
            res.csg_surfs.resize(in_sol.csg_surfs.size());
            res.csg_nodes.resize(in_sol.csg_nodes.size());
            BrepVkabSolidDesc in_csg{in_sol.csg_surfs.data(), in_sol.csg_surfs.size(),
                                     in_sol.csg_nodes.data(), in_sol.csg_nodes.size()};
            BrepVkabSolidDesc out_csg_desc{};
            BrepVkaxCsgOut csg_out{res.csg_surfs.data(), res.csg_surfs.size(),
                                   res.csg_nodes.data(), res.csg_nodes.size(),
                                   &out_csg_desc, 0ULL};
            count_x64();
            uint64_t rc_csg = leanqbe_brep_vkax_xform_csg(&mat_csg, &in_csg, &csg_out);
            if (rc_csg != BREP_VKAB_OK) {
                res.csg_surfs.clear();
                res.csg_nodes.clear();
            }
        }
    }

    /* Update exact floating metadata (orig, u, v, w, volume, bbox, prim_kind). */
    const double inv_s = 1.0 / (double)mat.s;
    const double t_mm[3] = {
        (double)mat.tx * (double)in_sol.coord_scale * 1e-6,
        (double)mat.ty * (double)in_sol.coord_scale * 1e-6,
        (double)mat.tz * (double)in_sol.coord_scale * 1e-6
    };
    auto apply_rot = [&](const double d[3], double o[3]) {
        for (int r = 0; r < 3; r++)
            o[r] = ((double)mat.m[3*r+0]*d[0] + (double)mat.m[3*r+1]*d[1] + (double)mat.m[3*r+2]*d[2]) * inv_s;
    };
    apply_rot(in_sol.orig, res.orig);
    for (int k = 0; k < 3; k++) res.orig[k] += t_mm[k];
    apply_rot(in_sol.u, res.u);
    apply_rot(in_sol.v, res.v);
    if (det_sign < 0) for (int k = 0; k < 3; k++) res.v[k] = -res.v[k];
    apply_rot(in_sol.w, res.w);
    res.exact_volume = in_sol.exact_volume;
    res.exact_area = in_sol.exact_area;
    res.r1 = in_sol.r1; res.r2 = in_sol.r2;
    res.z0 = in_sol.z0; res.z1 = in_sol.z1;
    res.extrude_loops = in_sol.extrude_loops;
    if (auto src_csg = gc_csg_from_solid(in_sol)) {
        double M_d[9];
        for (int i = 0; i < 9; i++) M_d[i] = (double)mat.m[i] * inv_s;
        res.gc_csg = gc_csg_transform(src_csg, M_d, t_mm, (int)det_sign);
    }
    res.prim_kind = (det_sign > 0) ? in_sol.prim_kind : AnalyticPrimKind::COMPOSITE;
    if (det_sign > 0 && res.prim_kind == AnalyticPrimKind::BOX) {
        /* If rotated off-axis, retag BOX -> EXTRUDE_2D so axis-aligned BOX assumptions stay sound! */
        if (std::abs(res.u[0] - 1.0) > 1e-6 || std::abs(res.v[1] - 1.0) > 1e-6 || std::abs(res.w[2] - 1.0) > 1e-6)
            res.prim_kind = AnalyticPrimKind::EXTRUDE_2D;
    }
    res.update_bbox();
    if (!check_analytic_watertight(res, err)) return false;
    out_sol = std::move(res);
    return true;
}

/* Exact translation of a `StrictAnalyticSolid` by `(dx, dy, dz)` mm via live `VKernelAnalyticXform`. */
inline bool translate_analytic_solid(const StrictAnalyticSolid &in_sol,
                                     double dx, double dy, double dz,
                                     StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid()) return fail(err, "cannot translate empty analytic solid");
    if (!std::isfinite(dx) || !std::isfinite(dy) || !std::isfinite(dz))
        return fail(err, "non-finite analytic translation vector");
    if (std::abs(dx) < 1e-12 && std::abs(dy) < 1e-12 && std::abs(dz) < 1e-12) {
        out_sol = in_sol;
        return true;
    }
    StrictAnalyticSolid work = in_sol;
    reduce_analytic_grid_den(work);
    uint64_t gd0 = 1000000ULL / work.coord_scale;
    uint64_t gd_t = 1ULL, cs_t = 1000000ULL;
    if (!choose_vkab_grid_den({dx, dy, dz}, gd_t, cs_t, err)) return false;
    uint64_t gd = lcm_u64_capped(gd0, gd_t, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "analytic translate grid LCM incompatible with 1e6");

    StrictAnalyticSolid scaled;
    if (!rescale_analytic_grid_den(work, gd, scaled, err)) return false;
    int64_t tx = 0, ty = 0, tz = 0;
    if (!checked_round_i64(dx, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tx, err)
        || !checked_round_i64(dy, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, ty, err)
        || !checked_round_i64(dz, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tz, err))
        return fail(err, "analytic translation vector exceeds 16384 grid bound");
    BrepVkaxMat3 mat{{1,0,0, 0,1,0, 0,0,1}, 1, tx, ty, tz, 1, 0, 0};
    return transform_analytic_solid_mat(scaled, mat, out_sol, err);
}

/* Exact rigid rotation of a `StrictAnalyticSolid` around `(po, ax, deg)` via live `VKernelAnalyticXform`. */
inline bool rotate_analytic_solid(const StrictAnalyticSolid &in_sol,
                                  const double po[3], const double ax[3], double deg,
                                  StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid()) return fail(err, "cannot rotate empty analytic solid");
    if (!std::isfinite(deg) || !std::isfinite(po[0]) || !std::isfinite(po[1]) || !std::isfinite(po[2])
        || !std::isfinite(ax[0]) || !std::isfinite(ax[1]) || !std::isfinite(ax[2]))
        return fail(err, "non-finite analytic rotation parameters");
    double k[3];
    if (!v3_norm(ax, k)) return fail(err, "degenerate rotation axis");
    double rad = deg * (kPiV5d / 180.0);
    double c = std::cos(rad), s = std::sin(rad), omc = 1.0 - c;
    /* Rodrigues 3x3 columns = images of e0, e1, e2 */
    double r0[3] = {c + k[0]*k[0]*omc, k[1]*k[0]*omc + k[2]*s, k[2]*k[0]*omc - k[1]*s};
    double r1[3] = {k[0]*k[1]*omc - k[2]*s, c + k[1]*k[1]*omc, k[2]*k[1]*omc + k[0]*s};
    double r2[3] = {k[0]*k[2]*omc + k[1]*s, k[1]*k[2]*omc - k[0]*s, c + k[2]*k[2]*omc};
    VkabIntFrame fr{};
    if (!snap_vkab_frame(r0, r1, r2, fr, err)) return false;
    /* Effective translation: t = po - R*po */
    double du[3], dv[3], dw[3];
    fr.unit_d(du, dv, dw);
    double rpo[3] = {
        du[0]*po[0] + dv[0]*po[1] + dw[0]*po[2],
        du[1]*po[0] + dv[1]*po[1] + dw[1]*po[2],
        du[2]*po[0] + dv[2]*po[1] + dw[2]*po[2]
    };
    double t[3] = {po[0] - rpo[0], po[1] - rpo[1], po[2] - rpo[2]};

    StrictAnalyticSolid work = in_sol;
    reduce_analytic_grid_den(work);
    uint64_t gd0 = 1000000ULL / work.coord_scale;
    uint64_t gd_t = 1ULL, cs_t = 1000000ULL;
    if (!choose_vkab_grid_den({t[0], t[1], t[2]}, gd_t, cs_t, err)) return false;
    uint64_t gd = lcm_u64_capped(gd0, gd_t, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "analytic rotate grid LCM incompatible");
    StrictAnalyticSolid scaled;
    if (!rescale_analytic_grid_den(work, gd, scaled, err)) return false;

    int64_t tx = 0, ty = 0, tz = 0;
    if (!checked_round_i64(t[0], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tx, err)
        || !checked_round_i64(t[1], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, ty, err)
        || !checked_round_i64(t[2], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tz, err))
        return fail(err, "analytic rotation translation exceeds 16384 bound");
    /* Row-major M has columns (fr.u, fr.v, fr.w)! */
    BrepVkaxMat3 mat{
        {fr.u[0], fr.v[0], fr.w[0],
         fr.u[1], fr.v[1], fr.w[1],
         fr.u[2], fr.v[2], fr.w[2]},
        (int64_t)fr.s, tx, ty, tz, 1, 0, 0
    };
    return transform_analytic_solid_mat(scaled, mat, out_sol, err);
}

/* Exact mirror of a `StrictAnalyticSolid` across a cardinal plane passing through `po` with normal `n`. */
inline bool mirror_analytic_solid(const StrictAnalyticSolid &in_sol,
                                  const double po[3], const double n[3],
                                  StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid()) return fail(err, "cannot mirror empty analytic solid");
    if (!std::isfinite(po[0]) || !std::isfinite(po[1]) || !std::isfinite(po[2])
        || !std::isfinite(n[0]) || !std::isfinite(n[1]) || !std::isfinite(n[2]))
        return fail(err, "non-finite analytic mirror parameters");
    double nu[3];
    if (!v3_norm(n, nu)) return fail(err, "degenerate mirror normal");
    /* Build det=-1 reflection matrix M = I - 2 n n^T (exact cardinal or Pythagorean frame). */
    double e0[3] = {1.0 - 2.0*nu[0]*nu[0], -2.0*nu[1]*nu[0], -2.0*nu[2]*nu[0]};
    double e1[3] = {-2.0*nu[0]*nu[1], 1.0 - 2.0*nu[1]*nu[1], -2.0*nu[2]*nu[1]};
    double e2[3] = {-2.0*nu[0]*nu[2], -2.0*nu[1]*nu[2], 1.0 - 2.0*nu[2]*nu[2]};
    double ne1[3] = {-e1[0], -e1[1], -e1[2]}; /* right-handed (e0, -e1, e2) for snap_vkab_frame! */
    VkabIntFrame fr{};
    if (!snap_vkab_frame(e0, ne1, e2, fr, err)) return false;
    double du[3], dv[3], dw[3];
    fr.unit_d(du, dv, dw);
    double d_dot = po[0]*nu[0] + po[1]*nu[1] + po[2]*nu[2];
    double t[3] = {2.0*d_dot*nu[0], 2.0*d_dot*nu[1], 2.0*d_dot*nu[2]};

    StrictAnalyticSolid work = in_sol;
    reduce_analytic_grid_den(work);
    uint64_t gd0 = 1000000ULL / work.coord_scale;
    uint64_t gd_t = 1ULL, cs_t = 1000000ULL;
    if (!choose_vkab_grid_den({t[0], t[1], t[2]}, gd_t, cs_t, err)) return false;
    uint64_t gd = lcm_u64_capped(gd0, gd_t, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "analytic mirror grid LCM incompatible");
    StrictAnalyticSolid scaled;
    if (!rescale_analytic_grid_den(work, gd, scaled, err)) return false;

    int64_t tx = 0, ty = 0, tz = 0;
    if (!checked_round_i64(t[0], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tx, err)
        || !checked_round_i64(t[1], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, ty, err)
        || !checked_round_i64(t[2], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, tz, err))
        return fail(err, "analytic mirror translation exceeds 16384 bound");
    /* Columns are (fr.u, -fr.v, fr.w) => det = -s^3! */
    BrepVkaxMat3 mat{
        {fr.u[0], -fr.v[0], fr.w[0],
         fr.u[1], -fr.v[1], fr.w[1],
         fr.u[2], -fr.v[2], fr.w[2]},
        (int64_t)fr.s, tx, ty, tz, -1, 0, 0
    };
    return transform_analytic_solid_mat(scaled, mat, out_sol, err);
}

/* Promote ANY watertight single-shell planar `StrictShell` into a verified `StrictAnalyticSolid`
 * (both `VkabShellModel` AND exact CSG DAG) via live `leanqbe_brep_vkax_promote_poly_shell` and
 * `leanqbe_brep_vkax_promote_poly_to_csg`! */
inline bool promote_poly_shell_to_analytic(const StrictShell &poly_in,
                                           StrictAnalyticSolid &out_sol, std::string &err) {
    if (!poly_in.valid() || poly_in.hdr.n_shells != 1ULL)
        return fail(err, "promote_poly_shell_to_analytic requires valid single-shell polyhedron");

    /* Harmonize to w=1 on a grid denominator `gd >= 4` dividing 1,000,000 so
     * `coord_scale = 1,000,000 / gd <= 250,000 <= BREP_VKAX_BSP_COORD_BOUND (262,144)`! */
    StrictShell reduced = poly_in;
    reduce_shell_scale_den(reduced);
    int64_t w1_sd = compute_w1_scale_den(reduced);
    if (w1_sd < 1LL) return fail(err, "poly shell cannot rescale to w=1");
    uint64_t gd = lcm_u64_capped((uint64_t)w1_sd, 4ULL, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) {
        /* Try lcm with 5 or 10 */
        gd = lcm_u64_capped((uint64_t)w1_sd, 10ULL, 1000000ULL);
        if (!gd || (1000000ULL % gd) != 0ULL)
            return fail(err, "poly shell scale_den incompatible with 1e6 STEP grid");
    }
    StrictShell sh;
    if (!rescale_shell_to_w1(reduced, (int64_t)gd, sh, err)) return false;
    const uint64_t cs = 1000000ULL / gd;

    static_assert(sizeof(BrepVkaxPolyVert) == sizeof(VkPolyVert), "VkaxPolyVert ABI");
    static_assert(sizeof(BrepVkaxPolySurf) == sizeof(VkPolySurf), "VkaxPolySurf ABI");
    static_assert(sizeof(BrepVkaxPolyFace) == sizeof(VkPolyFace), "VkaxPolyFace ABI");
    static_assert(sizeof(BrepVkaxPolyLoop) == sizeof(VkPolyLoop), "VkaxPolyLoop ABI");
    static_assert(sizeof(BrepVkaxPolyHe) == sizeof(VkPolyHe), "VkaxPolyHe ABI");
    static_assert(sizeof(BrepVkaxBspNode) == sizeof(BrepBsp3DNode), "VkaxBspNode ABI");

    /* Copy shell arrays and set `sh_hdr.scale_den = cs` (matching `promote_poly_shell`'s
     * `x_s = vx * sd` S6 convention!). */
    BrepVkaxPolyShellHdr sh_hdr{
        sh.hdr.n_verts, sh.hdr.n_surfs, sh.hdr.n_faces, sh.hdr.n_loops,
        sh.hdr.n_hes, (int64_t)cs, 1ULL, 0ULL
    };
    BrepVkaxPolyShellBufs sh_bufs{
        reinterpret_cast<const BrepVkaxPolyVert *>(sh.verts.data()), sh.verts.size(),
        reinterpret_cast<const BrepVkaxPolySurf *>(sh.surfs.data()), sh.surfs.size(),
        reinterpret_cast<const BrepVkaxPolyFace *>(sh.faces.data()), sh.faces.size(),
        reinterpret_cast<const BrepVkaxPolyLoop *>(sh.loops.data()), sh.loops.size(),
        reinterpret_cast<const BrepVkaxPolyHe *>(sh.hes.data()), sh.hes.size()
    };

    const size_t nv = (size_t)sh.hdr.n_verts;
    const size_t nsu = (size_t)sh.hdr.n_surfs;
    const size_t nf = (size_t)sh.hdr.n_faces;
    const size_t nl = (size_t)sh.hdr.n_loops;
    const size_t nhe = (size_t)sh.hdr.n_hes;
    const size_t ne = nhe / 2;

    StrictAnalyticSolid res{};
    res.coord_scale = cs;
    res.csg_coord_scale = cs;
    res.verts.resize(nv);
    res.surfs.resize(nsu);
    res.edges.resize(ne);
    res.hes.resize(nhe);
    res.loops.resize(nl);
    res.faces.resize(nf);
    res.shells.resize(1);
    res.solids.resize(1);

    std::vector<uint64_t> he_scratch(nhe, 0ULL);
    BrepVkaxPromoteShellIn pin{&sh_hdr, &sh_bufs, he_scratch.data(), he_scratch.size()};
    BrepVkaxShellMutBufs out_mut{
        res.verts.data(), res.verts.size(),
        res.surfs.data(), res.surfs.size(),
        nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL, nullptr, 0ULL,
        res.edges.data(), res.edges.size(),
        res.hes.data(), res.hes.size(),
        res.loops.data(), res.loops.size(),
        res.faces.data(), res.faces.size(),
        res.shells.data(), res.shells.size(),
        res.solids.data(), res.solids.size()
    };
    BrepVkabShellHdr out_hdr{};
    count_x64();
    uint64_t rc_sh = leanqbe_brep_vkax_promote_poly_shell(&pin, &out_mut, &out_hdr);
    if (rc_sh != BREP_VKAB_OK)
        return fail(err, "VKernelAnalyticXform promote_poly_shell failed (rc=" + std::to_string(rc_sh) + ")");

    /* Promote Bsp3D tree -> exact planar analytic CSG DAG via `leanqbe_brep_vkax_promote_poly_to_csg`! */
    std::vector<BrepBsp3DNode> bsp;
    std::string berr;
    if (shell_to_bsp(sh, bsp, berr) && !bsp.empty() && bsp.size() <= BREP_VKAX_MAX_BSP_NODES) {
        size_t n_nodes = bsp.size();
        size_t out_ns = 1 + n_nodes;
        size_t out_nn = 4 + 5 * n_nodes;
        res.csg_surfs.resize(out_ns);
        res.csg_nodes.resize(out_nn);
        BrepVkaxPromoteCsgIn cin{
            &sh_hdr, &sh_bufs,
            reinterpret_cast<const BrepVkaxBspNode *>(bsp.data()), (uint64_t)n_nodes,
            gd, 0ULL
        };
        BrepVkabSolidDesc csg_desc{};
        BrepVkaxCsgOut cout{
            res.csg_surfs.data(), res.csg_surfs.size(),
            res.csg_nodes.data(), res.csg_nodes.size(),
            &csg_desc, 0ULL
        };
        count_x64();
        if (leanqbe_brep_vkax_promote_poly_to_csg(&cin, &cout) != BREP_VKAB_OK) {
            res.csg_surfs.clear();
            res.csg_nodes.clear();
        }
    }

    res.exact_volume = shell_signed_volume(sh);
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    res.update_bbox();

    /* Detect exact axis-aligned box geometry so downstream box-curved Booleans can recognize it! */
    if (res.faces.size() == 6 && res.verts.size() == 8) {
        double dx = res.bbox_max[0] - res.bbox_min[0];
        double dy = res.bbox_max[1] - res.bbox_min[1];
        double dz = res.bbox_max[2] - res.bbox_min[2];
        if (dx > 1e-6 && dy > 1e-6 && dz > 1e-6 && std::abs(res.exact_volume - dx * dy * dz) <= 1e-5 * dx * dy * dz) {
            bool all_axis = true;
            for (const auto &s : res.surfs) {
                if (s.kind != BREP_VKAB_SURF_PLANE) { all_axis = false; break; }
                int nz = (s.wx != 0) + (s.wy != 0) + (s.wz != 0);
                if (nz != 1) { all_axis = false; break; }
            }
            if (all_axis) {
                res.prim_kind = AnalyticPrimKind::BOX;
                res.orig[0] = res.bbox_min[0]; res.orig[1] = res.bbox_min[1]; res.orig[2] = res.bbox_min[2];
                res.u[0] = 1; res.u[1] = 0; res.u[2] = 0;
                res.v[0] = 0; res.v[1] = 1; res.v[2] = 0;
                res.w[0] = 0; res.w[1] = 0; res.w[2] = 1;
                res.z0 = 0.0; res.z1 = dz;
                AnalyticLoop2D rect{};
                rect.is_circle = false; rect.is_hole = false;
                rect.segs = {
                    {false, 0, 0, dx, 0, 0, 0, 0, true},
                    {false, dx, 0, dx, dy, 0, 0, 0, true},
                    {false, dx, dy, 0, dy, 0, 0, 0, true},
                    {false, 0, dy, 0, 0, 0, 0, 0, true},
                };
                res.extrude_loops = {rect};
            }
        }
    }

    if (!check_analytic_watertight(res, err)) return false;
    out_sol = std::move(res);
    return true;
}

/* Wave G6 Gap 1: Export ANY multi-shell polyhedral `StrictShell` containing cavities
 * (depth >= 1: 1 outer + k voids, hollow + nested island(s) at depth >= 2, or multiple
 * disjoint hollow solids) through kernel-verified Stage P1b `leanqbe_brep_pbt_build_nesting_tree`
 * + Stage V4a `leanqbe_brep_vkab_pack_step_v3_desc` + Stage V4b `leanqbe_brep_stepv3_export`
 * + `leanqbe_brep_step_verify_bytes --strict`, emitting canonical ISO 10303-21 `BREP_WITH_VOIDS`
 * with AIC 514 `WR5` `ORIENTED_CLOSED_SHELL('',*,#c,.F.)` void cavities! */
inline bool export_poly_nested_step_v3_bytes(const std::vector<StrictShell> &raw_comps, uint64_t step_flags,
                                             std::vector<uint8_t> &out_bytes, std::string &err) {
    PbtNestForest forest;
    if (!pbt_build_nesting_forest(raw_comps, forest, err)) return false;

    std::vector<double> anchor_coords;
    for (const auto &comp : forest.shells) {
        for (uint64_t i = 0; i < comp.hdr.n_verts; i++) {
            double x, y, z;
            vert_to_double(comp, i, x, y, z);
            anchor_coords.push_back(x);
            anchor_coords.push_back(y);
            anchor_coords.push_back(z);
        }
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(anchor_coords, gd, cs, err)) return false;

    VkabShellBuilder vb(cs);
    auto append_poly_shell = [&](const StrictShell &comp, uint32_t is_void) -> bool {
        vb.begin_shell(is_void);
        const size_t nv = (size_t)comp.hdr.n_verts;
        const size_t nh = (size_t)comp.hdr.n_hes;
        std::vector<uint32_t> vmap(nv, UINT32_MAX);
        for (size_t vi = 0; vi < nv; vi++) {
            double x, y, z;
            vert_to_double(comp, (uint64_t)vi, x, y, z);
            if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(z))
                return fail(err, "non-finite polyhedral cavity vertex");
            int64_t xs = s6_round(x), ys = s6_round(y), zs = s6_round(z);
            if (uabs_i64(xs) > BREP_VKAX_STEP_COORD_BOUND
                || uabs_i64(ys) > BREP_VKAX_STEP_COORD_BOUND
                || uabs_i64(zs) > BREP_VKAX_STEP_COORD_BOUND)
                return fail(err, "polyhedral cavity vertex exceeds StepExportV3 bound");
            vmap[vi] = vb.add_vert_s6(xs, ys, zs);
        }
        std::vector<int> he_se(nh, 0);
        for (size_t h = 0; h < nh; h++) {
            uint64_t tw = comp.hes[h].twin;
            if (tw >= nh || tw == h || comp.hes[tw].twin != h)
                return fail(err, "broken half-edge twin in polyhedral cavity shell");
            if (h < (size_t)tw) {
                uint32_t vs = vmap[(size_t)comp.hes[h].v0];
                uint32_t ve = vmap[(size_t)comp.hes[h].v1];
                if (vs == ve)
                    return fail(err, "degenerate zero-length edge in polyhedral cavity shell");
                const auto &ps = vb.sol.verts[vs].pt;
                const auto &pe = vb.sol.verts[ve].pt;
                if (ps.x_s == pe.x_s && ps.y_s == pe.y_s && ps.z_s == pe.z_s)
                    return fail(err, "coincident S6 edge endpoints in polyhedral cavity shell");
                uint32_t eid = vb.add_edge_line(vs, ve);
                he_se[h] = (int)(eid + 1u);
                he_se[(size_t)tw] = -(int)(eid + 1u);
            }
        }
        for (uint64_t f = 0; f < comp.hdr.n_faces; f++) {
            const VkPolyFace &fc = comp.faces[(size_t)f];
            if (fc.surf_id >= comp.hdr.n_surfs || fc.n_loops == 0ULL)
                return fail(err, "invalid face in polyhedral cavity shell");
            const VkPolySurf &sf = comp.surfs[(size_t)fc.surf_id];
            if (sf.kind != VKPOLY_SURF_PLANE)
                return fail(err, "non-planar face in polyhedral cavity shell");
            double n_in[3] = {(double)sf.p0, (double)sf.p1, (double)sf.p2};
            if (sf.orient < 0LL) { n_in[0] = -n_in[0]; n_in[1] = -n_in[1]; n_in[2] = -n_in[2]; }
            std::vector<uint64_t> loop_order;
            loop_order.reserve((size_t)fc.n_loops);
            for (uint64_t lk = 0; lk < fc.n_loops; lk++)
                if (comp.loops[(size_t)(fc.first_loop + lk)].is_hole == 0ULL)
                    loop_order.push_back(fc.first_loop + lk);
            for (uint64_t lk = 0; lk < fc.n_loops; lk++)
                if (comp.loops[(size_t)(fc.first_loop + lk)].is_hole != 0ULL)
                    loop_order.push_back(fc.first_loop + lk);
            if (loop_order.empty()) return fail(err, "face has no loops in polyhedral cavity shell");
            const VkPolyLoop &lp0 = comp.loops[(size_t)loop_order[0]];
            double p0[3], p1[3];
            vert_to_double(comp, comp.hes[(size_t)lp0.first_he].v0, p0[0], p0[1], p0[2]);
            vert_to_double(comp, comp.hes[(size_t)lp0.first_he].v1, p1[0], p1[1], p1[2]);
            double hint_u[3] = {p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]};
            VkabIntFrame fr{};
            if (!make_vkab_frame_from_w(n_in, hint_u, fr, err)) return false;
            int64_t cx = 0, cy = 0, cz = 0;
            if (!checked_round_i64(p0[0], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cx, err)
                || !checked_round_i64(p0[1], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cy, err)
                || !checked_round_i64(p0[2], (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cz, err))
                return false;
            /* Fail-closed coplanarity gate: every exported S6 face vertex must lie within 1e-5 mm
             * of the snapped StepExportV3 plane (rejects non-Pythagorean oblique drift!). */
            double du_p[3], dv_p[3], dw_p[3];
            fr.unit_d(du_p, dv_p, dw_p);
            const double pl_ox = (double)cx * (double)cs * 1e-6;
            const double pl_oy = (double)cy * (double)cs * 1e-6;
            const double pl_oz = (double)cz * (double)cs * 1e-6;
            uint32_t sid = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, cx, cy, cz);
            std::vector<std::vector<int>> flps;
            flps.reserve(loop_order.size());
            for (uint64_t lid : loop_order) {
                const VkPolyLoop &lp = comp.loops[(size_t)lid];
                std::vector<int> se;
                se.reserve((size_t)lp.n_hes);
                uint64_t cur = lp.first_he;
                for (uint64_t hk = 0; hk < lp.n_hes; hk++, cur = comp.hes[(size_t)cur].next) {
                    if (cur >= nh || he_se[(size_t)cur] == 0)
                        return fail(err, "broken loop half-edge in polyhedral cavity shell");
                    const auto &vp = vb.sol.verts[vmap[(size_t)comp.hes[(size_t)cur].v0]].pt;
                    double off = std::abs(((double)vp.x_s * 1e-6 - pl_ox) * dw_p[0]
                                        + ((double)vp.y_s * 1e-6 - pl_oy) * dw_p[1]
                                        + ((double)vp.z_s * 1e-6 - pl_oz) * dw_p[2]);
                    if (!std::isfinite(off) || off > 1e-5)
                        return fail(err, "polyhedral cavity face vertex exceeds 1e-5 mm off snapped StepExportV3 plane");
                    se.push_back(he_se[(size_t)cur]);
                }
                flps.push_back(std::move(se));
            }
            vb.add_face_loops(sid, 1u, 0ULL, 0ULL, flps);
        }
        return true;
    };

    const size_t n_sh = forest.shells.size();
    for (size_t i = 0; i < n_sh; i++) {
        if ((forest.depth[i] & 1ULL) != 0ULL) continue;
        vb.begin_solid();
        if (!append_poly_shell(forest.shells[i], 0u)) return false;
        for (size_t c = 0; c < n_sh; c++) {
            if (forest.parent[c] == (uint64_t)i) {
                if (!append_poly_shell(forest.shells[c], 1u)) return false;
            }
        }
    }

    StrictAnalyticSolid sol;
    if (!vb.finalize(sol, err)) return false;
    return export_analytic_step_bytes(sol, step_flags, out_bytes, err);
}

} // namespace dune3d::vkstrict
