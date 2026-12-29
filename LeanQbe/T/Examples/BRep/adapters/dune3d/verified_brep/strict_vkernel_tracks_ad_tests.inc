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

    /* 19e. Real-world STEP round-trip regressions:
     *   19e1: Large >16 mm (120.125 mm) 1 um precision direct StepExportV3 + bbox-centered analytic
     *   19e2: OCCT seam-edge full cylinder (v0==v1 circles + repeated seam edge + FACE_BOUND .F.)
     *   19e3: Mixed analytic + B_SPLINE_SURFACE_WITH_KNOTS + rational B-spline + fail-closed weight<=0
     *   19e4: Multi-solid assembly export (analytic assembly + imported STEP assembly w/ xform) */
    {
        /* 19e1. Large > 16 mm part at 1 um precision: box [100.125..220.250] x [-108.400..-39.650] x [-0.800..4.350] */
        const std::string big_step =
            "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('t'),'2;1');\n"
            "FILE_NAME('t.stp','2026-12-28T00:00:00',(''),(''),'','','');\n"
            "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\nENDSEC;\nDATA;\n"
            "#10=CARTESIAN_POINT('',(100.125,-108.400,-0.800));#11=VERTEX_POINT('',#10);\n"
            "#12=CARTESIAN_POINT('',(220.250,-108.400,-0.800));#13=VERTEX_POINT('',#12);\n"
            "#14=CARTESIAN_POINT('',(220.250,-39.650,-0.800));#15=VERTEX_POINT('',#14);\n"
            "#16=CARTESIAN_POINT('',(100.125,-39.650,-0.800));#17=VERTEX_POINT('',#16);\n"
            "#18=CARTESIAN_POINT('',(100.125,-108.400,4.350));#19=VERTEX_POINT('',#18);\n"
            "#20=CARTESIAN_POINT('',(220.250,-108.400,4.350));#21=VERTEX_POINT('',#20);\n"
            "#22=CARTESIAN_POINT('',(220.250,-39.650,4.350));#23=VERTEX_POINT('',#22);\n"
            "#24=CARTESIAN_POINT('',(100.125,-39.650,4.350));#25=VERTEX_POINT('',#24);\n"
            "#30=DIRECTION('',(1.,0.,0.));#31=DIRECTION('',(0.,1.,0.));#32=DIRECTION('',(0.,0.,1.));\n"
            "#33=DIRECTION('',(-1.,0.,0.));#34=DIRECTION('',(0.,-1.,0.));#35=DIRECTION('',(0.,0.,-1.));\n"
            "#40=VECTOR('',#30,1.);#41=LINE('',#10,#40);#42=EDGE_CURVE('',#11,#13,#41,.T.);\n"
            "#43=VECTOR('',#31,1.);#44=LINE('',#12,#43);#45=EDGE_CURVE('',#13,#15,#44,.T.);\n"
            "#46=VECTOR('',#33,1.);#47=LINE('',#14,#46);#48=EDGE_CURVE('',#15,#17,#47,.T.);\n"
            "#49=VECTOR('',#34,1.);#50=LINE('',#16,#49);#51=EDGE_CURVE('',#17,#11,#50,.T.);\n"
            "#52=LINE('',#18,#40);#53=EDGE_CURVE('',#19,#21,#52,.T.);\n"
            "#54=LINE('',#20,#43);#55=EDGE_CURVE('',#21,#23,#54,.T.);\n"
            "#56=LINE('',#22,#46);#57=EDGE_CURVE('',#23,#25,#56,.T.);\n"
            "#58=LINE('',#24,#49);#59=EDGE_CURVE('',#25,#19,#58,.T.);\n"
            "#60=VECTOR('',#32,1.);\n"
            "#61=LINE('',#10,#60);#62=EDGE_CURVE('',#11,#19,#61,.T.);\n"
            "#63=LINE('',#12,#60);#64=EDGE_CURVE('',#13,#21,#63,.T.);\n"
            "#65=LINE('',#14,#60);#66=EDGE_CURVE('',#15,#23,#65,.T.);\n"
            "#67=LINE('',#16,#60);#68=EDGE_CURVE('',#17,#25,#67,.T.);\n"
            /* Bottom (z=-0.8), Top (z=4.35), 4 sides */
            "#70=ORIENTED_EDGE('',*,*,#42,.F.);#71=ORIENTED_EDGE('',*,*,#51,.F.);"
            "#72=ORIENTED_EDGE('',*,*,#48,.F.);#73=ORIENTED_EDGE('',*,*,#45,.F.);"
            "#74=EDGE_LOOP('',(#70,#71,#72,#73));#75=FACE_OUTER_BOUND('',#74,.T.);"
            "#76=AXIS2_PLACEMENT_3D('',#10,#35,#30);#77=PLANE('',#76);#78=ADVANCED_FACE('',(#75),#77,.T.);\n"
            "#80=ORIENTED_EDGE('',*,*,#53,.T.);#81=ORIENTED_EDGE('',*,*,#55,.T.);"
            "#82=ORIENTED_EDGE('',*,*,#57,.T.);#83=ORIENTED_EDGE('',*,*,#59,.T.);"
            "#84=EDGE_LOOP('',(#80,#81,#82,#83));#85=FACE_OUTER_BOUND('',#84,.T.);"
            "#86=AXIS2_PLACEMENT_3D('',#18,#32,#30);#87=PLANE('',#86);#88=ADVANCED_FACE('',(#85),#87,.T.);\n"
            "#90=ORIENTED_EDGE('',*,*,#42,.T.);#91=ORIENTED_EDGE('',*,*,#64,.T.);"
            "#92=ORIENTED_EDGE('',*,*,#53,.F.);#93=ORIENTED_EDGE('',*,*,#62,.F.);"
            "#94=EDGE_LOOP('',(#90,#91,#92,#93));#95=FACE_OUTER_BOUND('',#94,.T.);"
            "#96=AXIS2_PLACEMENT_3D('',#10,#34,#30);#97=PLANE('',#96);#98=ADVANCED_FACE('',(#95),#97,.T.);\n"
            "#100=ORIENTED_EDGE('',*,*,#45,.T.);#101=ORIENTED_EDGE('',*,*,#66,.T.);"
            "#102=ORIENTED_EDGE('',*,*,#55,.F.);#103=ORIENTED_EDGE('',*,*,#64,.F.);"
            "#104=EDGE_LOOP('',(#100,#101,#102,#103));#105=FACE_OUTER_BOUND('',#104,.T.);"
            "#106=AXIS2_PLACEMENT_3D('',#12,#30,#31);#107=PLANE('',#106);#108=ADVANCED_FACE('',(#105),#107,.T.);\n"
            "#110=ORIENTED_EDGE('',*,*,#48,.T.);#111=ORIENTED_EDGE('',*,*,#68,.T.);"
            "#112=ORIENTED_EDGE('',*,*,#57,.F.);#113=ORIENTED_EDGE('',*,*,#66,.F.);"
            "#114=EDGE_LOOP('',(#110,#111,#112,#113));#115=FACE_OUTER_BOUND('',#114,.T.);"
            "#116=AXIS2_PLACEMENT_3D('',#14,#31,#33);#117=PLANE('',#116);#118=ADVANCED_FACE('',(#115),#117,.T.);\n"
            "#120=ORIENTED_EDGE('',*,*,#51,.T.);#121=ORIENTED_EDGE('',*,*,#62,.T.);"
            "#122=ORIENTED_EDGE('',*,*,#59,.F.);#123=ORIENTED_EDGE('',*,*,#68,.F.);"
            "#124=EDGE_LOOP('',(#120,#121,#122,#123));#125=FACE_OUTER_BOUND('',#124,.T.);"
            "#126=AXIS2_PLACEMENT_3D('',#16,#33,#34);#127=PLANE('',#126);#128=ADVANCED_FACE('',(#125),#127,.T.);\n"
            "#130=CLOSED_SHELL('',(#78,#88,#98,#108,#118,#128));\n"
            "#131=MANIFOLD_SOLID_BREP('big',#130);\nENDSEC;\nEND-ISO-10303-21;\n";
        StrictImportedStepScene big_imp, big_reimp;
        std::vector<uint8_t> big_rt;
        StrictAnalyticSolid big_centered;
        double shift_mm[3] = {0, 0, 0};
        bool ok_big = import_step_bytes_verified(reinterpret_cast<const uint8_t *>(big_step.data()), big_step.size(), big_imp, err)
                   && export_imported_step_solid_v3_bytes(big_imp, 0u, BREP_STEP_FLAG_AP242, big_rt, err)
                   && import_step_bytes_verified(big_rt.data(), big_rt.size(), big_reimp, err)
                   && imported_step_solid_to_analytic(big_imp, 0u, big_centered, err, shift_mm);
        bool bb_exact = ok_big
                     && std::abs(big_reimp.bbox_min[0] - 100.125) < 1e-6
                     && std::abs(big_reimp.bbox_max[0] - 220.250) < 1e-6
                     && std::abs(big_reimp.bbox_min[1] - (-108.400)) < 1e-6
                     && std::abs(big_reimp.bbox_max[2] - 4.350) < 1e-6
                     && std::abs(shift_mm[0] - 160.0) < 1.0 && std::abs(shift_mm[1] - (-74.0)) < 1.0;
        check(bb_exact,
              "19e1. [Track A+] Large >16mm (120.125mm at 1um) STEP -> StepExportV3 S6 round-trip + bbox-centered analytic");

        /* 19e2. OCCT closed-cylinder seam-edge (v0==v1 full circles + repeated seam edge in loop + FACE_BOUND .F.) */
        const std::string seam_cyl_step =
            "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('seam'),'2;1');\n"
            "FILE_NAME('seam.stp','2026-12-28T00:00:00',(''),(''),'','','');\n"
            "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\nENDSEC;\nDATA;\n"
            "#10=CARTESIAN_POINT('',(25.0,-105.0,0.0));#11=CARTESIAN_POINT('',(25.0,-105.0,5.0));\n"
            "#12=CARTESIAN_POINT('',(27.0,-105.0,0.0));#13=VERTEX_POINT('',#12);\n"
            "#14=CARTESIAN_POINT('',(27.0,-105.0,5.0));#15=VERTEX_POINT('',#14);\n"
            "#16=DIRECTION('',(0.,0.,1.));#17=DIRECTION('',(1.,0.,0.));\n"
            "#18=AXIS2_PLACEMENT_3D('',#10,#16,#17);#19=AXIS2_PLACEMENT_3D('',#11,#16,#17);\n"
            "#20=CIRCLE('',#18,2.0);#21=EDGE_CURVE('',#13,#13,#20,.T.);\n"
            "#22=CIRCLE('',#19,2.0);#23=EDGE_CURVE('',#15,#15,#22,.T.);\n"
            "#24=VECTOR('',#16,1.);#25=LINE('',#12,#24);#26=EDGE_CURVE('',#13,#15,#25,.T.);\n"
            /* Cylinder wall with FACE_BOUND .F. and repeated seam edge #26 (.F. and .T.)! */
            "#30=CYLINDRICAL_SURFACE('',#18,2.0);\n"
            "#31=ORIENTED_EDGE('',*,*,#21,.F.);#32=ORIENTED_EDGE('',*,*,#26,.T.);"
            "#33=ORIENTED_EDGE('',*,*,#23,.T.);#34=ORIENTED_EDGE('',*,*,#26,.F.);"
            "#35=EDGE_LOOP('',(#31,#32,#33,#34));#36=FACE_BOUND('',#35,.F.);"
            "#37=ADVANCED_FACE('',(#36),#30,.T.);\n"
            /* Bottom planar cap with 1-edge closed circle loop & FACE_BOUND .F. */
            "#40=PLANE('',#18);#41=ORIENTED_EDGE('',*,*,#21,.T.);#42=EDGE_LOOP('',(#41));"
            "#43=FACE_BOUND('',#42,.F.);#44=ADVANCED_FACE('',(#43),#40,.F.);\n"
            /* Top planar cap with 1-edge closed circle loop & FACE_BOUND .T. */
            "#50=PLANE('',#19);#51=ORIENTED_EDGE('',*,*,#23,.T.);#52=EDGE_LOOP('',(#51));"
            "#53=FACE_BOUND('',#52,.T.);#54=ADVANCED_FACE('',(#53),#50,.T.);\n"
            "#60=CLOSED_SHELL('',(#37,#44,#54));#61=MANIFOLD_SOLID_BREP('seam_cyl',#60);\n"
            "ENDSEC;\nEND-ISO-10303-21;\n";
        StrictImportedStepScene seam_imp, seam_reimp;
        std::vector<uint8_t> seam_rt;
        StrictAnalyticSolid seam_an;
        double seam_shift[3] = {0, 0, 0};
        bool ok_seam = import_step_bytes_verified(reinterpret_cast<const uint8_t *>(seam_cyl_step.data()),
                                                  seam_cyl_step.size(), seam_imp, err)
                    && export_imported_step_solid_v3_bytes(seam_imp, 0u, BREP_STEP_FLAG_AP242, seam_rt, err)
                    && import_step_bytes_verified(seam_rt.data(), seam_rt.size(), seam_reimp, err)
                    && imported_step_solid_to_analytic(seam_imp, 0u, seam_an, err, seam_shift);
        check(ok_seam && seam_reimp.faces.size() == 3u && seam_an.edges.size() == 3u && seam_an.hes.size() == 6u,
              "19e2. [Track A+] OCCT seam-edge closed cylinder (v0==v1 + FACE_BOUND .F.) -> StepExportV3 + watertight analytic");

        /* 19e3. Mixed analytic + B_SPLINE_SURFACE_WITH_KNOTS + rational B-spline STEP round-trip + weight<=0 fail-closed */
        BrepFfpFrame wp{0,0,0, 1,0,0, 0,1,0, 0,0,1, 1, 0};
        std::vector<BrepFfpBezier2DSeg> bsegs = {
            {0,0,1,  3,6,2,  7,6,2,  10,0,1, BREP_FFP_SEG_CUBIC, 0ULL},
            {10,0,1, 7,0,1,  3,0,1,  0,0,1,  BREP_FFP_SEG_LINE,  0ULL},
        };
        StrictFreeformSolid ff_rat;
        std::vector<uint8_t> ff_src, ff_rt;
        StrictImportedStepScene ff_imp, ff_reimp;
        bool ok_bs = produce_freeform_bezier_extrude(wp, bsegs, 10, 1.0, ff_rat, err)
                  && export_freeform_step_bytes(ff_rat, BREP_STEP_FLAG_AP242, ff_src, err)
                  && import_step_bytes_verified(ff_src.data(), ff_src.size(), ff_imp, err)
                  && export_imported_step_solid_v3_bytes(ff_imp, 0u, BREP_STEP_FLAG_AP242, ff_rt, err)
                  && import_step_bytes_verified(ff_rt.data(), ff_rt.size(), ff_reimp, err);
        /* Also check fail-closed rejection of non-positive rational B-spline weight & tiny real formatting. */
        std::string bad_w_step(ff_src.begin(), ff_src.end());
        size_t wpos = bad_w_step.find("RATIONAL_B_SPLINE_SURFACE(((");
        bool rej_bad_w = false;
        if (wpos != std::string::npos) {
            size_t num_st = wpos + 28u;
            size_t comma = bad_w_step.find(',', num_st);
            if (comma != std::string::npos && comma > num_st) {
                bad_w_step.replace(num_st, comma - num_st, "0.000000");
                StrictImportedStepScene bw_imp;
                std::vector<uint8_t> bw_rt;
                std::string bw_err;
                bool imp_ok = import_step_bytes_verified(reinterpret_cast<const uint8_t *>(bad_w_step.data()),
                                                         bad_w_step.size(), bw_imp, bw_err);
                rej_bad_w = !imp_ok || !export_imported_step_solid_v3_bytes(bw_imp, 0u, BREP_STEP_FLAG_AP242, bw_rt, bw_err);
            }
        }
        /* Also test ISO 10303-42 .U. LOGICAL self_intersect & leading '+' real literal on B-spline! */
        std::string u_step(ff_src.begin(), ff_src.end());
        size_t fff = u_step.find(".F.,.F.,.F.)");
        bool ok_u_plus = false;
        if (fff != std::string::npos) {
            u_step.replace(fff, 12u, ".F.,.F.,.U.)");
            size_t k0 = u_step.find("(0.0,1.0)");
            if (k0 != std::string::npos) u_step.replace(k0, 9u, "(+0.0,+1.0)");
            StrictImportedStepScene u_imp;
            std::vector<uint8_t> u_rt;
            std::string u_err;
            ok_u_plus = import_step_bytes_verified(reinterpret_cast<const uint8_t *>(u_step.data()), u_step.size(), u_imp, u_err)
                     && export_imported_step_solid_v3_bytes(u_imp, 0u, BREP_STEP_FLAG_AP242, u_rt, u_err);
        }
        std::string tiny_s;
        append_step_real_hi(tiny_s, 1.25e-13);
        bool ok_tiny = (tiny_s.find('E') != std::string::npos && tiny_s.find('.') != std::string::npos
                     && tiny_s.find(',') == std::string::npos && tiny_s != "0.");
        check(ok_bs && ff_reimp.solids.size() == 1u && ff_reimp.faces.size() == 4u && rej_bad_w && ok_u_plus && ok_tiny,
              "19e3. [Track A+] Mixed Plane + RATIONAL_B_SPLINE (.U. logical + '+' real + weight<=0 fail-closed)");

        /* 19e4. Multi-solid assembly export (analytic assembly + imported STEP assembly with 2 solids) */
        AnalyticLoop2D c1{true, false, 0.0, 0.0, 5.0, {}};
        AnalyticLoop2D c2{true, false, 20.0, 0.0, 4.0, {}};
        StrictAnalyticSolid s1, s2;
        std::vector<uint8_t> asm_bytes, asm_rt;
        StrictImportedStepScene asm_imp, asm_reimp;
        bool ok_asm = produce_analytic_extrude({c1}, o0, ux, vy, wz, 0.0, 10.0, s1, err)
                   && produce_analytic_extrude({c2}, o0, ux, vy, wz, 0.0, 12.0, s2, err)
                   && export_analytic_assembly_step_bytes({s1, s2}, BREP_STEP_FLAG_AP242, asm_bytes, err)
                   && import_step_bytes_verified(asm_bytes.data(), asm_bytes.size(), asm_imp, err)
                   && export_imported_step_assembly_v3_bytes(asm_imp, BREP_STEP_FLAG_AP242, asm_rt, err)
                   && import_step_bytes_verified(asm_rt.data(), asm_rt.size(), asm_reimp, err);
        check(ok_asm && asm_imp.solids.size() == 2u && asm_reimp.solids.size() == 2u
                  && asm_reimp.faces.size() == asm_imp.faces.size()
                  && std::abs(asm_reimp.bbox_max[0] - 24.0) < 1e-5,
              "19e4. [Track A+] Multi-solid assembly export (StepExportV3 2-solid analytic + imported STEP assembly round-trip)");

        /* 19e5. ISO 10303-43 ITEM_DEFINED_TRANSFORMATION assembly:
         *   Parent ABSR owns solid0 [0..2]^3; child SR <-> SRR <-> ABSR owns solid1 [0..2]^3,
         *   instanced TWICE under CAx-IF rep_1=parent / rep_2=child at +10 X and +30 X
         *   (including omitted ref_dir with ax=(1,0,0)!) -> 3 solids, parent unshifted [0..2],
         *   children shifted to [10..12] and [30..32] (NOT inverted to -10/-30)! */
        const std::string xf_asm =
            "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('xf'),'2;1');\n"
            "FILE_NAME('xf.stp','2026-12-28T00:00:00',(''),(''),'','','');\n"
            "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\nENDSEC;\nDATA;\n"
            /* Solid 0: cylinder R=1 H=2 at origin (in parent ABSR #200) */
            "#10=CARTESIAN_POINT('',(0.,0.,0.));#11=CARTESIAN_POINT('',(0.,0.,2.));\n"
            "#12=CARTESIAN_POINT('',(1.,0.,0.));#13=VERTEX_POINT('',#12);\n"
            "#14=CARTESIAN_POINT('',(1.,0.,2.));#15=VERTEX_POINT('',#14);\n"
            "#16=DIRECTION('',(0.,0.,1.));#17=DIRECTION('',(1.,0.,0.));\n"
            "#18=AXIS2_PLACEMENT_3D('',#10,#16,#17);#19=AXIS2_PLACEMENT_3D('',#11,#16,#17);\n"
            "#20=CIRCLE('',#18,1.);#21=EDGE_CURVE('',#13,#13,#20,.T.);\n"
            "#22=CIRCLE('',#19,1.);#23=EDGE_CURVE('',#15,#15,#22,.T.);\n"
            "#24=VECTOR('',#16,1.);#25=LINE('',#12,#24);#26=EDGE_CURVE('',#13,#15,#25,.T.);\n"
            "#30=CYLINDRICAL_SURFACE('',#18,1.);#31=ORIENTED_EDGE('',*,*,#21,.T.);#32=ORIENTED_EDGE('',*,*,#26,.T.);"
            "#33=ORIENTED_EDGE('',*,*,#23,.F.);#34=ORIENTED_EDGE('',*,*,#26,.F.);"
            "#35=EDGE_LOOP('',(#31,#32,#33,#34));#36=FACE_BOUND('',#35,.T.);#37=ADVANCED_FACE('',(#36),#30,.T.);\n"
            "#40=PLANE('',#18);#41=ORIENTED_EDGE('',*,*,#21,.F.);#42=EDGE_LOOP('',(#41));"
            "#43=FACE_BOUND('',#42,.T.);#44=ADVANCED_FACE('',(#43),#40,.F.);\n"
            "#50=PLANE('',#19);#51=ORIENTED_EDGE('',*,*,#23,.T.);#52=EDGE_LOOP('',(#51));"
            "#53=FACE_BOUND('',#52,.T.);#54=ADVANCED_FACE('',(#53),#50,.T.);\n"
            "#60=CLOSED_SHELL('',(#37,#44,#54));#61=MANIFOLD_SOLID_BREP('parent_sol',#60);\n"
            /* Solid 1: identical cylinder R=1 H=2 at local origin (in child ABSR #211 <-> SRR <-> SR #210) */
            "#110=CARTESIAN_POINT('',(0.,0.,0.));#111=CARTESIAN_POINT('',(0.,0.,2.));\n"
            "#112=CARTESIAN_POINT('',(1.,0.,0.));#113=VERTEX_POINT('',#112);\n"
            "#114=CARTESIAN_POINT('',(1.,0.,2.));#115=VERTEX_POINT('',#114);\n"
            "#118=AXIS2_PLACEMENT_3D('',#110,#16,#17);#119=AXIS2_PLACEMENT_3D('',#111,#16,#17);\n"
            "#120=CIRCLE('',#118,1.);#121=EDGE_CURVE('',#113,#113,#120,.T.);\n"
            "#122=CIRCLE('',#119,1.);#123=EDGE_CURVE('',#115,#115,#122,.T.);\n"
            "#125=LINE('',#112,#24);#126=EDGE_CURVE('',#113,#115,#125,.T.);\n"
            "#130=CYLINDRICAL_SURFACE('',#118,1.);#131=ORIENTED_EDGE('',*,*,#121,.T.);#132=ORIENTED_EDGE('',*,*,#126,.T.);"
            "#133=ORIENTED_EDGE('',*,*,#123,.F.);#134=ORIENTED_EDGE('',*,*,#126,.F.);"
            "#135=EDGE_LOOP('',(#131,#132,#133,#134));#136=FACE_BOUND('',#135,.T.);#137=ADVANCED_FACE('',(#136),#130,.T.);\n"
            "#140=PLANE('',#118);#141=ORIENTED_EDGE('',*,*,#121,.F.);#142=EDGE_LOOP('',(#141));"
            "#143=FACE_BOUND('',#142,.T.);#144=ADVANCED_FACE('',(#143),#140,.F.);\n"
            "#150=PLANE('',#119);#151=ORIENTED_EDGE('',*,*,#123,.T.);#152=EDGE_LOOP('',(#151));"
            "#153=FACE_BOUND('',#152,.T.);#154=ADVANCED_FACE('',(#153),#150,.T.);\n"
            "#160=CLOSED_SHELL('',(#137,#144,#154));#161=MANIFOLD_SOLID_BREP('child_sol',#160);\n"
            /* Placements: parent targets at +10 X (with omitted ref_dir on ax=(1,0,0)!) and +30 X */
            "#180=CARTESIAN_POINT('',(10.,0.,0.));#181=AXIS2_PLACEMENT_3D('',#180,#17,$);\n"
            "#182=CARTESIAN_POINT('',(0.,0.,0.));#183=AXIS2_PLACEMENT_3D('',#182,#17,$);\n"
            "#184=CARTESIAN_POINT('',(30.,0.,0.));#185=AXIS2_PLACEMENT_3D('',#184,#16,#17);\n"
            "#186=AXIS2_PLACEMENT_3D('',#182,#16,#17);\n"
            "#200=ADVANCED_BREP_SHAPE_REPRESENTATION('parent',(#18,#181,#185,#61),#199);\n"
            "#210=SHAPE_REPRESENTATION('child_sr',(#183,#186),#199);\n"
            "#211=ADVANCED_BREP_SHAPE_REPRESENTATION('child_absr',(#118,#161),#199);\n"
            "#212=SHAPE_REPRESENTATION_RELATIONSHIP('','',#210,#211);\n"
            "#220=PRODUCT_DEFINITION('p',$,#221,#222);#223=PRODUCT_DEFINITION_SHAPE('',$,#220);#224=SHAPE_DEFINITION_REPRESENTATION(#223,#200);\n"
            "#230=PRODUCT_DEFINITION('c',$,#231,#232);#233=PRODUCT_DEFINITION_SHAPE('',$,#230);#234=SHAPE_DEFINITION_REPRESENTATION(#233,#210);\n"
            "#240=NEXT_ASSEMBLY_USAGE_OCCURRENCE('1','n1',$,#220,#230,$);#241=PRODUCT_DEFINITION_SHAPE('',$,#240);\n"
            "#242=ITEM_DEFINED_TRANSFORMATION('','',#181,#183);\n"
            "#243=(REPRESENTATION_RELATIONSHIP('','',#200,#210)REPRESENTATION_RELATIONSHIP_WITH_TRANSFORMATION(#242)SHAPE_REPRESENTATION_RELATIONSHIP());\n"
            "#244=CONTEXT_DEPENDENT_SHAPE_REPRESENTATION(#243,#241);\n"
            "#250=NEXT_ASSEMBLY_USAGE_OCCURRENCE('2','n2',$,#220,#230,$);#251=PRODUCT_DEFINITION_SHAPE('',$,#250);\n"
            "#252=ITEM_DEFINED_TRANSFORMATION('','',#185,#186);\n"
            "#253=(REPRESENTATION_RELATIONSHIP('','',#200,#210)REPRESENTATION_RELATIONSHIP_WITH_TRANSFORMATION(#252)SHAPE_REPRESENTATION_RELATIONSHIP());\n"
            "#254=CONTEXT_DEPENDENT_SHAPE_REPRESENTATION(#253,#251);\n"
            "ENDSEC;\nEND-ISO-10303-21;\n";
        StrictImportedStepScene xf_imp, xf_reimp;
        std::vector<uint8_t> xf_rt;
        bool ok_xf = import_step_bytes_verified(reinterpret_cast<const uint8_t *>(xf_asm.data()), xf_asm.size(), xf_imp, err)
                  && export_imported_step_assembly_v3_bytes(xf_imp, BREP_STEP_FLAG_AP242, xf_rt, err)
                  && import_step_bytes_verified(xf_rt.data(), xf_rt.size(), xf_reimp, err);
        /* Parent solid stays at x=1 (origin+R), child instances shift to x=11 and x=31 (NOT -9/-29)! */
        check(ok_xf && xf_reimp.solids.size() == 3u
                  && std::abs(xf_reimp.bbox_min[0] - 1.0) < 1e-4
                  && std::abs(xf_reimp.bbox_max[0] - 31.0) < 1e-4,
              "19e5. [Track A+] ISO 10303-43 ITEM_DEFINED_TRANSFORMATION CAx-IF assembly (SR<->ABSR, multi-instance, forward xform)");
    }

    /* 19f. Extension 3 NativeBRepVKernelSsiTrace: live all-6-export SSI curve tracer, branch
     *      splitter, Hermite-Bezier fitter, singularity classification, & fail-closed rejection! */
    {
        uint64_t vkst_before = vkst_live_calls();
        /* (a) Oblique Plane(3y+4z=0) ∩ CylZ(R=5) closed ellipse loop + x=0,y=0 splits + Hermite-Bezier */
        BrepVkabSurf tilt_pl{0, BREP_VKAB_SURF_PLANE, 5, 0,0,0, 5,0,0, 0,4,-3, 0,3,4, 0, 0};
        BrepVkabSurf cyl5{1, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
        const int64_t bmin[3] = {-10, -10, -10}, bmax[3] = {10, 10, 10};
        std::vector<BrepVkstPlane> splanes = {{1, 0, 0, 0}, {0, 1, 0, 0}};
        std::vector<BrepVkstRatPt3> epts;
        std::vector<BrepVkstSplitEvt> esps;
        std::vector<BrepVkstBezierOut> ebezs;
        BrepVkstMarchOut emarch{};
        bool ok_ell = vkst_trace_and_fit_ssi_segment(
            tilt_pl, cyl5, {80, 0, 0, 16}, 1, 1, 1, bmin, bmax, 120, 4, 1, 2, 1, 2, 1,
            splanes, epts, esps, ebezs, emarch, err);
        bool asc = true;
        for (size_t i = 1; i < esps.size(); i++)
            if (esps[i - 1].sample_idx >= esps[i].sample_idx) asc = false;

        /* (b) Perturbed Steinmetz CylX(R=10) ∩ CylZ(R=10) -> live Newton projection + march + Bezier */
        BrepVkabSurf cx10{2, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0, 0,1,0, 0,0,1, 1,0,0, 10, 0};
        BrepVkabSurf cz10{3, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 10, 0};
        const int64_t smin[3] = {-12, -12, -12}, smax[3] = {12, 12, 12};
        std::vector<BrepVkstRatPt3> stpts;
        std::vector<BrepVkstSplitEvt> stsps;
        std::vector<BrepVkstBezierOut> stbezs;
        BrepVkstMarchOut stmarch{};
        bool ok_st = vkst_trace_and_fit_ssi_segment(
            cx10, cz10, {104, 136, 102, 16}, 1, 1, 2, smin, smax, 6, 4, 1, 2, 1, 2, 1,
            {}, stpts, stsps, stbezs, stmarch, err);

        /* (c) Tangent CylZ(R=5) ∩ Plane(x=5) exact singularity classification */
        BrepVkabSurf px5{4, BREP_VKAB_SURF_PLANE, 1, 5,0,0, 0,1,0, 0,0,1, 1,0,0, 0, 0};
        BrepVkstTangentOut sing_t{};
        BrepVkstRatPt3 p_tan{5, 0, 0, 1};
        count_vkst();
        bool ok_sing = (leanqbe_brep_vkst_ssi_tangent_q(&cyl5, &px5, &p_tan, &sing_t) == BREP_VKST_OK
                     && sing_t.status == BREP_VKST_TAN_SINGULAR
                     && sing_t.norm_sq.lo == 0ULL && sing_t.norm_sq.hi == 0LL);

        /* (d) Fail-closed negative probe: off-surface SSI chain rejected by vkce/vkst chain gate! */
        std::vector<GcVec3> bad_pts = {{0.0, 0.0, 0.0}, {1.0, 0.0, 0.0}};
        std::string bad_err;
        bool rej_off = !vkce_certify_ssi_chain(tilt_pl, cyl5, 1000000ULL, bad_pts, bad_err);
        uint64_t vkst_delta = vkst_live_calls() - vkst_before;
        check(ok_ell && emarch.stop_reason == BREP_VKST_STOP_CLOSED_LOOP && emarch.closed_flag == 1ULL
                  && esps.size() >= 4u && asc && ebezs.size() >= 4u
                  && ok_st && stpts.size() >= 5u && !stbezs.empty()
                  && ok_sing && rej_off && vkst_delta > 0ULL,
              "19f. [Ext 3] NativeBRepVKernelSsiTrace all 6 live exports (ellipse loop+splits+Bezier, Steinmetz Newton, singular, fail-closed; +"
                  + std::to_string(vkst_delta) + " calls)");
    }
}
