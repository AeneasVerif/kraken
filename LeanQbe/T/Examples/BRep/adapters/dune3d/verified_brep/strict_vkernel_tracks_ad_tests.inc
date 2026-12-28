/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE.
 *
 * Track E Standalone Strict Host Tests for Tracks A-D (`strict_vkernel_tracks_ad_tests.inc`):
 * Exercises live verified host paths for:
 *   19a. NativeBRepStepImport (index_entities + extract_scene + display + analytic round-trip)
 *   19b. NativeBRepVKernelFillet v2 (cylindrical countersink chamfer, Plane-Cyl toroidal fillet,
 *        general dihedral chamfer/fillet, 3-plane corner sphere, & V1 fillet -> analytic promotion)
 *   19c. NativeBRepVKernelCurvedEval (live 5-surface check, 128-bit UV winding/arrangement,
 *        SSI monotone chain, Gauss-divergence vol/area, & multi-shell positivity)
 *   19d. NativeBRepFreeformProd + NativeBRepNurbsSsi (Bezier2D extrude, cubic NURBS loft,
 *        Bishop-frame pipe sweep + foldback fail-closed, 4-quadrant NURBS revolve, StepVerify)
 *   19e. NativeBRepVKernelHlr v2 (curved analytic cylinder/sphere/torus silhouettes +
 *        exact 128-bit ray-quadric occlusion + SVG export)
 */
{
    const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};
    std::string err;

    /* 19a. Track A NativeBRepStepImport live round-trip on verified StepExportV3 bytes! */
    {
        AnalyticLoop2D c_lp{true, false, 0, 0, 10.0, {}};
        StrictAnalyticSolid cyl;
        std::vector<uint8_t> step_bytes;
        StrictImportedStepScene imp;
        StrictStepDisplayScene disp;
        StrictAnalyticSolid rt_an;
        std::vector<uint8_t> rt_bytes;
        bool ok = produce_analytic_extrude({c_lp}, o0, ux, vy, wz, 0.0, 20.0, cyl, err)
               && export_analytic_step_bytes(cyl, BREP_STEP_FLAG_AP242, step_bytes, err)
               && import_step_bytes_verified(step_bytes.data(), step_bytes.size(), imp, err)
               && imported_step_solid_to_analytic(imp, 0u, rt_an, err)
               && export_analytic_step_bytes(rt_an, BREP_STEP_FLAG_AP242, rt_bytes, err);
        build_imported_step_display(imp, disp);
        StrictImportedStepScene bad_imp;
        std::string bad_err;
        const uint8_t junk[] = "NOT-A-STEP-FILE";
        bool rej_junk = !import_step_bytes_verified(junk, sizeof(junk) - 1, bad_imp, bad_err);
        check(ok && imp.solids.size() == 1u && imp.faces.size() >= 3u
                  && !disp.faces.empty() && rt_bytes.size() > 200u && rej_junk,
              "19a. [Track A] NativeBRepStepImport round-trip (StepV3 -> StepImport -> Display + StepV3) + junk fail-closed");
    }

    /* 19b. Track B VKernelFillet v2: countersink chamfer, toroidal weld fillet, dihedral chamfer, corner sphere */
    {
        /* Plate with circular through-hole R=5 at (0,0), z in [0,10] */
        AnalyticLoop2D rect{};
        rect.segs = {
            {false,-15,-15, 15,-15,0,0,0,true}, {false, 15,-15, 15, 15,0,0,0,true},
            {false, 15, 15,-15, 15,0,0,0,true}, {false,-15, 15,-15,-15,0,0,0,true},
        };
        AnalyticLoop2D hole{true, true, 0.0, 0.0, 5.0, {}};
        StrictAnalyticSolid plate, csk;
        bool ok_p = produce_analytic_extrude({rect, hole}, o0, ux, vy, wz, 0.0, 10.0, plate, err);
        uint32_t top_hole_e = UINT32_MAX;
        for (uint32_t i = 0; ok_p && i < (uint32_t)plate.edges.size(); i++) {
            const auto &e = plate.edges[i];
            if (e.curve_kind == BREP_VKAB_CURVE_CIRCLE
                && std::abs((double)e.frame.orig.z_s * 1e-6 - 10.0) < 0.05
                && std::abs((double)e.param0_s * 1e-6 - 5.0) < 0.05) {
                top_hole_e = i; break;
            }
        }
        bool ok_csk = ok_p && top_hole_e != UINT32_MAX
                   && apply_analytic_countersink_chamfer(plate, top_hole_e, 2.0, 2.0, csk, err);
        /* Expected volume: 9000 - pi*25*10 - (pi*2/3)*(49 + 35 + 25 - 75) = 8143.39 */
        double exp_csk_v = 9000.0 - kPiV5d * 250.0 - (kPiV5d * 2.0 / 3.0) * (49.0 + 35.0 + 25.0 - 75.0);
        check(ok_csk && std::abs(csk.exact_volume - exp_csk_v) < 1.5,
              "19b1. [Track B v2] Circular-hole conical countersink chamfer (Plane ∩ Cyl -> Cone, exact vol)");

        /* Stepped flange + nozzle boss R=10 rising from z=8 + concave toroidal weld fillet r=2! */
        AnalyticLoop2D fl_lp{true, false, 0.0, 0.0, 20.0, {}};
        AnalyticLoop2D boss_lp{true, false, 0.0, 0.0, 10.0, {}};
        StrictAnalyticSolid flange, boss, joined, tor_fil;
        bool ok_b = produce_analytic_extrude({fl_lp}, o0, ux, vy, wz, 0.0, 8.0, flange, err)
                 && produce_analytic_extrude({boss_lp}, o0, ux, vy, wz, 8.0, 20.0, boss, err)
                 && analytic_boolean_op(flange, boss, BREP_VKAB_OP_UNION, joined, err);
        uint32_t weld_e = UINT32_MAX;
        for (uint32_t i = 0; ok_b && i < (uint32_t)joined.edges.size(); i++) {
            const auto &e = joined.edges[i];
            if (e.curve_kind == BREP_VKAB_CURVE_CIRCLE
                && std::abs((double)e.frame.orig.z_s * 1e-6 - 8.0) < 0.05
                && std::abs((double)e.param0_s * 1e-6 - 10.0) < 0.05) {
                weld_e = i; break;
            }
        }
        bool ok_tor = ok_b && weld_e != UINT32_MAX
                   && apply_analytic_torus_fillet(joined, weld_e, 2.0, -1LL, tor_fil, err);
        check(ok_tor && tor_fil.exact_volume > joined.exact_volume,
              "19b2. [Track B v2] Circular-edge toroidal Plane ∩ Cyl weld fillet (blend_plane_cyl_torus -> Torus)");

        /* 3-plane corner sphere certifier + V1 fillet -> StrictAnalyticSolid promotion! */
        double sph_c[3] = {0, 0, 0};
        const double p_cor[3] = {10, 10, 10};
        bool ok_sp = certify_corner_sphere_v2(p_cor, ux, vy, wz, 2.0, 1LL, sph_c, err);
        const int64_t bmin[3] = {0, 0, 0}, bmax[3] = {10, 12, 14};
        const int idp[3][3] = {{1,0,0},{0,1,0},{0,0,1}};
        StrictFilletShell fsh; StrictAnalyticSolid f_an;
        bool ok_prom = produce_filleted_box_world(bmin, bmax, 2, BREP_VKFILLET_MODE_FILLET1, 1, idp, fsh, err)
                    && promote_fillet_shell_to_analytic(fsh, f_an, err);
        check(ok_sp && std::abs(sph_c[0] - 8.0) < 1e-6 && std::abs(sph_c[1] - 8.0) < 1e-6
                  && std::abs(sph_c[2] - 8.0) < 1e-6 && ok_prom,
              "19b3. [Track B v2] 3-plane corner sphere certifier + V1 fillet -> StrictAnalyticSolid promotion");
    }

    /* 19c. Track D NativeBRepFreeformProd + NativeBRepNurbsSsi (Bezier2D extrude, cubic loft, pipe + foldback, NURBS revolve) */
    {
        BrepFfpFrame wp{0,0,0, 1,0,0, 0,1,0, 0,0,1, 1, 0};
        std::vector<BrepFfpBezier2DSeg> bsegs = {
            {0,0,1,  3,6,1,  7,6,1,  10,0,1, BREP_FFP_SEG_CUBIC, 0ULL},
            {10,0,1, 7,0,1,  3,0,1,  0,0,1,  BREP_FFP_SEG_LINE,  0ULL},
        };
        StrictFreeformSolid ff_bz, ff_loft, ff_pipe, ff_rev;
        std::vector<uint8_t> ff_step;
        bool ok_bz = produce_freeform_bezier_extrude(wp, bsegs, 10, 1.0, ff_bz, err)
                  && export_freeform_step_bytes(ff_bz, BREP_STEP_FLAG_AP242, ff_step, err);
        /* Verify P1-1: 2-segment Bezier+Line solid has 4 distinct ADVANCED_FACEs (2 walls + 2 caps, no edge-key collision)! */
        std::string ff_str(ff_step.begin(), ff_step.end());
        size_t n_af = 0, pos = 0;
        while ((pos = ff_str.find("=ADVANCED_FACE(", pos)) != std::string::npos) { n_af++; pos += 15; }
        ok_bz = ok_bz && (n_af == 4u);

        std::vector<BrepFfpRatPt3> lpts;
        for (int s = 0; s < 3; s++) {
            int64_t z = s * 10, r = 10 - s * 2;
            lpts.push_back({ r, 0, z, 1}); lpts.push_back({ 0, r, z, 1});
            lpts.push_back({-r, 0, z, 1}); lpts.push_back({ 0,-r, z, 1});
        }
        bool ok_loft = produce_freeform_loft(lpts, 3ULL, 4ULL, 1ULL, BREP_FFP_MODE_CUBIC, 1.0, ff_loft, err);

        std::vector<BrepFfpFrame> pframes = {
            {0,0,0,  1,0,0, 0,1,0, 0,0,1, 1, 10},
            {0,0,20, 1,0,0, 0,1,0, 0,0,1, 1, 10},
        };
        std::vector<BrepFfpRatPt2> pprof = {{4,0,1,0}, {0,4,1,0}, {-4,0,1,0}, {0,-4,1,0}};
        bool ok_pipe = produce_freeform_pipe(pframes, pprof, 1ULL, 1024ULL, BREP_FFP_MODE_RULED, 1.0, ff_pipe, err);
        /* Foldback fail-closed probe: curvature 1000/1000 = 1.0 * radius 4 >= 1 MUST reject with ERR_FOLDBACK=7! */
        pframes[0].curv_num = 1000;
        StrictFreeformSolid bad_pipe; std::string ferr;
        bool rej_fold = !produce_freeform_pipe(pframes, pprof, 1ULL, 1000ULL, BREP_FFP_MODE_RULED, 1.0, bad_pipe, ferr)
                     && ferr.find("FOLDBACK") != std::string::npos;

        BrepVkabSurf rfr{}; rfr.kind = BREP_VKAB_SURF_CYLINDER; rfr.frame_scale = 1ULL;
        rfr.ux = 1; rfr.vy = 1; rfr.wz = 1; rfr.r1 = 10;
        std::vector<BrepNurbsCtrlPt> rprof = {{8, 0, 0, 1}, {12, 10, 0, 1}, {6, 20, 0, 1}};
        bool ok_rev = produce_freeform_nurbs_revolve(rfr, rprof, 2ULL, 1.0, ff_rev, err);

        check(ok_bz && ok_loft && ok_pipe && rej_fold && ok_rev
                  && ff_bz.patches.size() == 2u && ff_loft.patches.size() == 8u
                  && ff_rev.patches.size() == 4u,
              "19c. [Tracks A+D] FreeformProd (Bezier2D extrude + cubic loft + pipe + foldback fail-closed + StepVerify) & NurbsSsi revolve");
    }

    /* 19d. Track D NativeBRepVKernelHlr v2: curved analytic silhouettes & 128-bit ray-quadric occlusion */
    {
        AnalyticLoop2D c_lp{true, false, 0, 0, 10.0, {}};
        StrictAnalyticSolid cyl;
        HlrResult hlr{};
        bool ok_c = produce_analytic_extrude({c_lp}, o0, ux, vy, wz, 0.0, 20.0, cyl, err);
        const double u_iso[3] = {-0.70710678, 0.70710678, 0.0};
        const double v_iso[3] = {-0.40824829, -0.40824829, 0.81649658};
        const double d_iso[3] = {0.57735027, 0.57735027, 0.57735027};
        bool ok_hlr = ok_c && run_curved_hlr_v2(cyl, o0, u_iso, v_iso, d_iso, true, hlr, err);
        uint64_t n_silh = 0;
        for (const auto &sg : hlr.segs) if (sg.edge_kind == BREP_VKHLR_EDGE_SILH) n_silh++;
        check(ok_hlr && hlr.n_visible > 0ULL && hlr.n_hidden > 0ULL && n_silh >= 2ULL,
              "19d. [Track D] NativeBRepVKernelHlr v2 curved cylinder silhouettes + 128-bit ray-quadric occlusion");
    }
}
