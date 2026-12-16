/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * TESTS 14-19 (included by `dune3d_verified_doc_test.cpp`):
 *   Zero-OCCT native Dune 3D Document verification for:
 *     - Test 14: GroupChamfer (symmetric, asymmetric, 3-edge corner bevel, fail-closed)
 *     - Test 15: GroupFillet (single edge, 3-edge spherical corner, M14d concave notch, fail-closed)
 *     - Test 16: GroupPipe (3D non-planar peaked-roof mitered, closed genus-1 frame, 3D cubic-rail Bishop RMF)
 *     - Test 17: GroupLoft (ruled BrepShell + downstream Boolean cut, smooth C^2 rational Bezier)
 *     - Test 18: EntityBezier2D inside GroupExtrude (standalone NURBS + hole, & Boolean boss/cut on plate)
 *     - Test 19: Native brep_hlr export_projections (SVG + DXF), 4-Part Assembly + Multi-Body STEPExporter,
 *                and honest fail-closed STEPImporter diagnostic!
 */

    /* =====================================================================
     * TEST 14: Native Zero-OCCT GroupChamfer (Sym, Asym, 3-Edge Corner, Guard)
     * ===================================================================== */
    std::cout << "\n=== TEST 14: Native Zero-OCCT GroupChamfer (.d3ddoc) ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        add_rect_lines(doc, sk, xy, 0, 0, 20, 20);
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_name = "Box20";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 20};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_box = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        const unsigned int e_ne = sv_box ? find_edge_endpoints(*sv_box, {20, 20, 0}, {20, 20, 20}) : UINT32_MAX;
        const unsigned int e_tx = sv_box ? find_edge_endpoints(*sv_box, {0, 20, 20}, {20, 20, 20}) : UINT32_MAX;
        const unsigned int e_ty = sv_box ? find_edge_endpoints(*sv_box, {20, 0, 20}, {20, 20, 20}) : UINT32_MAX;
        check(e_ne != UINT32_MAX && e_tx != UINT32_MAX && e_ty != UINT32_MAX,
              "Test14 located 3 orthogonal corner edges at (20,20,20)");

        /* 14a: Symmetric single-edge chamfer d=3 (vol = 8000 - 90 = 7910) */
        auto &ch1 = doc.insert_group<GroupChamfer>(UUID::random(), ex.m_uuid);
        ch1.m_name = "Chamfer Sym d=3";
        ch1.m_radius = 3.0;
        if (e_ne != UINT32_MAX)
            ch1.m_edges.insert(e_ne);
        doc.set_group_generate_pending(ch1.m_uuid);
        doc.update_pending();
        const auto *sv_c1 = dynamic_cast<const SolidModelVerified *>(ch1.get_solid_model());
        check(sv_c1 != nullptr && sv_c1->m_stats.x64_watertight_ok && sv_c1->m_stats.naked_edges == 0
                      && std::abs(sv_c1->m_stats.exact_volume - 7910.0) < 1e-2,
              "Test14a GroupChamfer symmetric d=3 exact vol=7910.0");
        if (sv_c1) {
            const fs::path sp = out_dir / "test14a_chamfer_sym.step";
            sv_c1->export_step(sp);
            record_step_manifest("T14a_chamfer_sym", sp, 7910.0, 1e-3, 1);
        }

        /* 14b: Asymmetric chamfer d1=2, d2=5 (vol = 8000 - 100 = 7900) */
        ch1.m_radius = 2.0;
        ch1.m_radius2 = 5.0;
        doc.set_group_generate_pending(ch1.m_uuid);
        doc.update_pending();
        const auto *sv_c2 = dynamic_cast<const SolidModelVerified *>(ch1.get_solid_model());
        check(sv_c2 != nullptr && sv_c2->m_stats.x64_watertight_ok && sv_c2->m_stats.naked_edges == 0
                      && std::abs(sv_c2->m_stats.exact_volume - 7900.0) < 1e-2,
              "Test14b GroupChamfer asymmetric d1=2,d2=5 exact vol=7900.0");

        /* 14c: 3-edge convex corner chamfer d=3 -> 10 faces, exact corner bevel triangle, vol=7748.0 */
        ch1.m_radius = 3.0;
        ch1.m_radius2.reset();
        ch1.m_edges = {e_ne, e_tx, e_ty};
        doc.set_group_generate_pending(ch1.m_uuid);
        doc.update_pending();
        const auto *sv_c3 = dynamic_cast<const SolidModelVerified *>(ch1.get_solid_model());
        check(sv_c3 != nullptr && sv_c3->m_stats.x64_watertight_ok && sv_c3->m_stats.naked_edges == 0
                      && sv_c3->m_shell_acc.n_faces == 10u && std::abs(sv_c3->m_stats.exact_volume - 7748.0) < 1e-2,
              "Test14c GroupChamfer 3-edge corner d=3 -> 10 faces, exact vol=7748.0");
        if (sv_c3) {
            const fs::path sp = out_dir / "test14c_chamfer_3edge.step";
            sv_c3->export_step(sp);
            record_step_manifest("T14c_chamfer_3edge_corner", sp, 7748.0, 1e-3, 1);
        }

        /* 14d: Excessive chamfer fails closed with honest diagnostic message */
        ch1.m_radius = 25.0;
        doc.set_group_generate_pending(ch1.m_uuid);
        doc.update_pending();
        check(ch1.get_solid_model() == nullptr && !ch1.m_local_operation_messages.empty(),
              "Test14d excessive GroupChamfer d=25 failed closed with diagnostic error");
    }

    /* =====================================================================
     * TEST 15: Native Zero-OCCT GroupFillet (Single, 3-Edge Sphere, M14d Notch)
     * ===================================================================== */
    std::cout << "\n=== TEST 15: Native Zero-OCCT GroupFillet (.d3ddoc) ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        add_rect_lines(doc, sk, xy, 0, 0, 20, 20);
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 20};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_box = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        const unsigned int e_ne = sv_box ? find_edge_endpoints(*sv_box, {20, 20, 0}, {20, 20, 20}) : UINT32_MAX;
        const unsigned int e_tx = sv_box ? find_edge_endpoints(*sv_box, {0, 20, 20}, {20, 20, 20}) : UINT32_MAX;
        const unsigned int e_ty = sv_box ? find_edge_endpoints(*sv_box, {20, 0, 20}, {20, 20, 20}) : UINT32_MAX;

        /* 15a: Single convex edge fillet r=3 */
        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex.m_uuid);
        fil.m_name = "Fillet Box";
        fil.m_radius = 3.0;
        if (e_ne != UINT32_MAX)
            fil.m_edges.insert(e_ne);
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();
        const double exp_f1 = 8000.0 - 20.0 * (1.0 - 0.25 * M_PI) * 9.0;
        const auto *sv_f1 = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        check(sv_f1 != nullptr && sv_f1->m_stats.x64_watertight_ok && sv_f1->m_stats.naked_edges == 0
                      && std::abs(sv_f1->m_stats.exact_volume - exp_f1) < 0.05,
              "Test15a GroupFillet single edge r=3 exact vol=" + std::to_string(sv_f1 ? sv_f1->m_stats.exact_volume : 0));
        if (sv_f1) {
            const fs::path sp = out_dir / "test15a_fillet_single.step";
            sv_f1->export_step(sp);
            record_step_manifest("T15a_fillet_single_edge", sp, exp_f1, 2e-3, 1);
        }

        /* 15b: 3-edge orthogonal convex corner spherical octant blend r=3 */
        fil.m_edges = {e_ne, e_tx, e_ty};
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();
        const double exp_f3 = 7514.0 + 119.25 * M_PI;
        const auto *sv_f3 = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        check(sv_f3 != nullptr && sv_f3->m_stats.x64_watertight_ok && sv_f3->m_stats.naked_edges == 0
                      && std::abs(sv_f3->m_stats.exact_volume - exp_f3) < 0.1,
              "Test15b GroupFillet 3-edge spherical corner r=3 exact vol");
        if (sv_f3) {
            const fs::path sp = out_dir / "test15b_fillet_3edge.step";
            sv_f3->export_step(sp);
            record_step_manifest("T15b_fillet_3edge_sphere", sp, exp_f3, 2e-3, 1);
        }

        /* 15c: Excessive fillet fails closed with diagnostic */
        fil.m_radius = 25.0;
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();
        check(fil.get_solid_model() == nullptr && !fil.m_local_operation_messages.empty(),
              "Test15c excessive GroupFillet r=25 failed closed with diagnostic error");
    }
    {
        /* 15d: M14d stepped staircase concave notch fillet via GroupFillet */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        /* Stepped L+step profile: [0,20]x[0,20] minus [8,20]x[8,20] minus [12,20]x[4,8] */
        add_poly_lines(doc, sk, xy, {{0, 0}, {20, 0}, {20, 4}, {12, 4}, {12, 8}, {8, 8}, {8, 20}, {0, 20}});
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 10};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_st = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        const unsigned int e_c1 = sv_st ? find_vertical_edge(*sv_st, 12.0, 4.0, 10.0) : UINT32_MAX;
        const unsigned int e_c2 = sv_st ? find_vertical_edge(*sv_st, 8.0, 8.0, 10.0) : UINT32_MAX;
        check(e_c1 != UINT32_MAX && e_c2 != UINT32_MAX, "Test15d located both concave notch vertical edges");

        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex.m_uuid);
        fil.m_name = "Fillet M14d Concave Notch";
        fil.m_radius = 1.0;
        if (e_c1 != UINT32_MAX)
            fil.m_edges.insert(e_c1);
        if (e_c2 != UINT32_MAX)
            fil.m_edges.insert(e_c2);
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();

        const auto *sv_fn = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        const double exp_fn = 2240.0 + 2.0 * (1.0 - 0.25 * M_PI) * 1.0 * 10.0;
        check(sv_fn != nullptr && sv_fn->m_stats.x64_watertight_ok && sv_fn->m_stats.naked_edges == 0
                      && std::abs(sv_fn->m_stats.exact_volume - exp_fn) < 0.2,
              "Test15d GroupFillet concave staircase notch watertight OK (vol="
                      + std::to_string(sv_fn ? sv_fn->m_stats.exact_volume : 0.0) + " vs " + std::to_string(exp_fn)
                      + ")");
        if (sv_fn) {
            const fs::path sp = out_dir / "test15d_fillet_concave.step";
            sv_fn->export_step(sp);
            record_step_manifest("T15d_fillet_concave_notch", sp, exp_fn, 5e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 16: Native Zero-OCCT GroupPipe (3D Peaked-Roof, Closed Frame, Cubic Rail)
     * ===================================================================== */
    std::cout << "\n=== TEST 16: Native Zero-OCCT GroupPipe (Peaked-Roof, Closed Frame, Cubic Rail) ===\n";
    {
        /* 16a: Non-planar 3D peaked-roof / gable mitered pipe sweep */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID yz = ref.get_workplane_yz_uuid();
        UUID sk_prof = doc.get_groups_sorted().back()->m_uuid;
        auto &skp = doc.get_group<GroupSketch>(sk_prof);
        skp.m_name = "Sketch Gable Profile";
        skp.m_active_wrkpl = yz;
        /* YZ workplane: u = +Y, v = +Z -> 5-vertex gable pentagon width 4, wall 2, peak at z=4 */
        add_poly_lines(doc, sk_prof, yz, {{-2, 0}, {2, 0}, {2, 2}, {0, 4}, {-2, 2}});

        auto &sk_sp = doc.insert_group<GroupSketch>(UUID::random(), sk_prof);
        sk_sp.m_name = "Sketch 3D Spine";
        UUID s1 = add_line3d(doc, sk_sp.m_uuid, {0, 0, 0}, {20, 0, 0});
        UUID s2 = add_line3d(doc, sk_sp.m_uuid, {20, 0, 0}, {32, 16, 0});
        UUID s3 = add_line3d(doc, sk_sp.m_uuid, {32, 16, 0}, {32, 30, 14});

        auto &pipe = doc.insert_group<GroupPipe>(UUID::random(), sk_sp.m_uuid);
        pipe.m_name = "Pipe Peaked Roof 3D";
        pipe.m_wrkpl = yz;
        pipe.m_source_group = sk_prof;
        pipe.m_spine_entities = {s1, s2, s3};
        pipe.m_start_point = {s1, 1};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_p = dynamic_cast<const SolidModelVerified *>(pipe.get_solid_model());
        check(sv_p != nullptr && sv_p->m_stats.cert_rc == (int)BREP_OK && sv_p->m_stats.x64_watertight_ok
                      && sv_p->m_stats.naked_edges == 0 && sv_p->m_stats.exact_volume > 650.0,
              "Test16a GroupPipe non-planar 3D peaked-roof mitered sweep watertight (vol="
                      + std::to_string(sv_p ? sv_p->m_stats.exact_volume : 0.0) + ")");
        if (sv_p) {
            const fs::path sp = out_dir / "test16a_pipe_peaked_roof.step";
            sv_p->export_step(sp);
            record_step_manifest("T16a_pipe_peaked_roof_3d", sp, sv_p->m_stats.exact_volume, 5e-3, 1);
        }
    }
    {
        /* 16b: Closed square mitered frame (exact genus-1 chi=0, exact volume = 320.0) */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID yz = ref.get_workplane_yz_uuid();
        UUID sk_prof = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group<GroupSketch>(sk_prof).m_active_wrkpl = yz;
        add_rect_lines(doc, sk_prof, yz, -1, -1, 1, 1);

        auto &sk_sp = doc.insert_group<GroupSketch>(UUID::random(), sk_prof);
        UUID s1 = add_line3d(doc, sk_sp.m_uuid, {0, 0, 0}, {20, 0, 0});
        UUID s2 = add_line3d(doc, sk_sp.m_uuid, {20, 0, 0}, {20, 20, 0});
        UUID s3 = add_line3d(doc, sk_sp.m_uuid, {20, 20, 0}, {0, 20, 0});
        UUID s4 = add_line3d(doc, sk_sp.m_uuid, {0, 20, 0}, {0, 0, 0});

        auto &pipe = doc.insert_group<GroupPipe>(UUID::random(), sk_sp.m_uuid);
        pipe.m_name = "Pipe Closed Frame";
        pipe.m_wrkpl = yz;
        pipe.m_source_group = sk_prof;
        pipe.m_spine_entities = {s1, s2, s3, s4};
        pipe.m_start_point = {s1, 1};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_cl = dynamic_cast<const SolidModelVerified *>(pipe.get_solid_model());
        check(sv_cl != nullptr && sv_cl->m_stats.cert_rc == (int)BREP_OK && sv_cl->m_stats.x64_watertight_ok
                      && sv_cl->m_stats.naked_edges == 0 && std::abs(sv_cl->m_stats.exact_volume - 320.0) < 1e-2,
              "Test16b GroupPipe closed genus-1 square frame exact vol=320.0");
        if (sv_cl) {
            const fs::path sp = out_dir / "test16b_pipe_closed_frame.step";
            sv_cl->export_step(sp);
            record_step_manifest("T16b_pipe_closed_frame", sp, 320.0, 1e-3, 1);
        }
    }
    {
        /* 16c: 3D Cubic-Bezier Rail Bishop RMF sweep (live NativeBRepBezierCert x86-64!) */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID yz = ref.get_workplane_yz_uuid();
        UUID sk_prof = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group<GroupSketch>(sk_prof).m_active_wrkpl = yz;
        add_rect_lines(doc, sk_prof, yz, -1.5, -1.0, 1.5, 1.0);

        auto &sk_sp = doc.insert_group<GroupSketch>(UUID::random(), sk_prof);
        UUID sb = add_bezier3d(doc, sk_sp.m_uuid, {0, 0, 0}, {12, 0, 5}, {16, 12, 12}, {13, 16, 24});

        auto &pipe = doc.insert_group<GroupPipe>(UUID::random(), sk_sp.m_uuid);
        pipe.m_name = "Pipe 3D Cubic Rail";
        pipe.m_wrkpl = yz;
        pipe.m_source_group = sk_prof;
        pipe.m_spine_entities = {sb};
        pipe.m_start_point = {sb, 1};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_cb = dynamic_cast<const SolidModelVerified *>(pipe.get_solid_model());
        check(sv_cb != nullptr && sv_cb->m_has_freeform && sv_cb->m_stats.cert_rc == (int)BREP_OK
                      && sv_cb->m_stats.x64_watertight_ok && sv_cb->m_stats.naked_edges == 0
                      && sv_cb->m_stats.bezier_cert_ok && sv_cb->m_stats.n_bezier_checks > 0
                      && sv_cb->m_stats.exact_volume > 100.0,
              "Test16c GroupPipe 3D cubic-rail Bishop RMF freeform solid + live BezierCert="
                      + std::to_string(sv_cb ? sv_cb->m_stats.n_bezier_checks : 0u));
        if (sv_cb) {
            const fs::path sp = out_dir / "test16c_pipe_cubic_rail.step";
            sv_cb->export_step(sp);
            record_step_manifest("T16c_pipe_cubic_bishop", sp, sv_cb->m_stats.exact_volume, 2e-2, 1);

            /* P1-2 regression: export_stl must throw on unwritable path */
            bool stl_threw = false;
            try {
                sv_cb->export_stl(out_dir / "nonexistent_subdir_phase4b" / "fail.stl");
            }
            catch (const std::runtime_error &) {
                stl_threw = true;
            }
            check(stl_threw, "Test16c export_stl throws fail-closed on unwritable output path");
        }

        /* P1-3 regression: degenerate standalone cubic Bezier rail must fail closed (never degrade to polyline) */
        {
            Document bad_doc;
            auto &bref = bad_doc.get_reference_group();
            UUID byz = bref.get_workplane_yz_uuid();
            UUID bsk = bad_doc.get_groups_sorted().back()->m_uuid;
            bad_doc.get_group<GroupSketch>(bsk).m_active_wrkpl = byz;
            add_rect_lines(bad_doc, bsk, byz, -1.5, -1.0, 1.5, 1.0);
            auto &bsp = bad_doc.insert_group<GroupSketch>(UUID::random(), bsk);
            UUID bbad = add_bezier3d(bad_doc, bsp.m_uuid, {0, 0, 0}, {0, 0, 0}, {10, 0, 0}, {20, 0, 0});
            auto &bpipe = bad_doc.insert_group<GroupPipe>(UUID::random(), bsp.m_uuid);
            bpipe.m_wrkpl = byz;
            bpipe.m_source_group = bsk;
            bpipe.m_spine_entities = {bbad};
            bpipe.m_start_point = {bbad, 1};
            bad_doc.set_group_generate_pending(bref.m_uuid);
            bad_doc.update_pending();
            check(bpipe.get_solid_model() == nullptr && !bpipe.m_sweep_messages.empty(),
                  "Test16d degenerate standalone cubic Bezier pipe rail fails closed (no silent polyline fallback)");
        }
    }

    /* =====================================================================
     * TEST 17: Native Zero-OCCT GroupLoft (Ruled + Boolean Cut & Smooth C^2)
     * ===================================================================== */
    std::cout << "\n=== TEST 17: Native Zero-OCCT GroupLoft (Ruled + Bore Cut & Smooth C^2) ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk0 = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk0).m_name = "Loft Sec0 Square";
        add_rect_lines(doc, sk0, xy, -10, -10, 10, 10);

        auto &sk1 = doc.insert_group<GroupSketch>(UUID::random(), sk0);
        sk1.m_name = "Loft Sec1 Circle";
        auto &wp16 = doc.add_entity<EntityWorkplane>(UUID::random());
        wp16.m_group = sk1.m_uuid;
        wp16.m_origin = {0, 0, 16};
        wp16.m_normal = glm::quat_identity<double, glm::defaultp>();
        wp16.m_size = {30, 30};
        sk1.m_active_wrkpl = wp16.m_uuid;
        add_circle(doc, sk1.m_uuid, wp16.m_uuid, 0, 0, 6.0);

        /* 17a: Ruled loft (m_ruled=true -> BrepShell) + downstream Boolean bore cut */
        auto &loft_r = doc.insert_group<GroupLoft>(UUID::random(), sk1.m_uuid);
        loft_r.m_name = "Loft Ruled Sq2Circ";
        loft_r.m_ruled = true;
        loft_r.m_sources = {{xy, sk0}, {wp16.m_uuid, sk1.m_uuid}};

        auto &sk_bore = doc.insert_group<GroupSketch>(UUID::random(), loft_r.m_uuid);
        sk_bore.m_name = "Sketch Loft Bore";
        sk_bore.m_active_wrkpl = xy;
        add_circle(doc, sk_bore.m_uuid, xy, 0, 0, 3.0);

        auto &ex_bore = doc.insert_group<GroupExtrude>(UUID::random(), sk_bore.m_uuid);
        ex_bore.m_name = "Extrude Loft Bore Cut";
        ex_bore.m_wrkpl = xy;
        ex_bore.m_source_group = sk_bore.m_uuid;
        ex_bore.m_dvec = {0, 0, 16};
        ex_bore.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* 17b: Smooth C^2 rational Bezier loft (m_ruled=false -> BrepFreeformSolid + BezierCert!) */
        auto &loft_s = doc.insert_group<GroupLoft>(UUID::random(), ex_bore.m_uuid);
        loft_s.m_name = "Loft Smooth C2";
        loft_s.m_body.emplace();
        loft_s.m_body->m_name = "Body Smooth Loft";
        loft_s.m_ruled = false;
        loft_s.m_sources = {{xy, sk0}, {wp16.m_uuid, sk1.m_uuid}};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_lr = dynamic_cast<const SolidModelVerified *>(loft_r.get_solid_model());
        const auto *sv_cut = dynamic_cast<const SolidModelVerified *>(ex_bore.get_solid_model());
        const auto *sv_ls = dynamic_cast<const SolidModelVerified *>(loft_s.get_solid_model());
        check(sv_lr != nullptr && sv_lr->m_stats.cert_rc == (int)BREP_OK && sv_lr->m_stats.x64_watertight_ok
                      && sv_lr->m_stats.naked_edges == 0 && sv_lr->m_stats.exact_volume > 3500.0,
              "Test17a GroupLoft ruled square->circle BrepShell watertight (vol="
                      + std::to_string(sv_lr ? sv_lr->m_stats.exact_volume : 0.0) + ")");
        check(sv_cut != nullptr, "Test17a downstream Boolean cylindrical bore through GroupLoft produced solid");
        if (sv_lr && sv_cut) {
            const double exp_cut = sv_lr->m_stats.exact_volume - M_PI * 9.0 * 16.0;
            check(sv_cut->m_stats.cert_rc == (int)BREP_OK && sv_cut->m_stats.x64_watertight_ok
                          && sv_cut->m_stats.naked_edges == 0 && std::abs(sv_cut->m_stats.exact_volume - exp_cut) < 0.5,
                  "Test17a downstream Boolean cylindrical bore through GroupLoft CERT OK");
            const fs::path sp = out_dir / "test17a_loft_bored.step";
            sv_cut->export_step(sp);
            record_step_manifest("T17a_loft_ruled_bored", sp, exp_cut, 5e-3, 1);
        }
        check(sv_ls != nullptr && sv_ls->m_has_freeform && sv_ls->m_stats.cert_rc == (int)BREP_OK
                      && sv_ls->m_stats.x64_watertight_ok && sv_ls->m_stats.naked_edges == 0
                      && sv_ls->m_stats.bezier_cert_ok && sv_ls->m_stats.exact_volume > 3700.0
                      && sv_ls->m_stats.exact_volume < 4050.0,
              "Test17b GroupLoft smooth C^2 rational Bezier freeform solid watertight + BezierCert OK (vol="
                      + std::to_string(sv_ls ? sv_ls->m_stats.exact_volume : 0.0) + ")");
        if (sv_ls) {
            const fs::path sp = out_dir / "test17b_loft_smooth.step";
            sv_ls->export_step(sp);
            record_step_manifest("T17b_loft_smooth_c2", sp, sv_ls->m_stats.exact_volume, 2e-2, 1);
        }
    }

    /* =====================================================================
     * TEST 18: Native Zero-OCCT EntityBezier2D inside GroupExtrude
     *          (18a Standalone Mixed Line+Arc+Bezier2D+Hole -> Exact NURBS,
     *           18b Bezier2D Boss UNION + Downstream Cut on Plate!)
     * ===================================================================== */
    std::cout << "\n=== TEST 18: Native Zero-OCCT EntityBezier2D GroupExtrude ===\n";
    {
        /* 18a: Standalone Line + Arc + Cubic-Bezier2D + Circular Hole */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk).m_name = "Sketch Bezier Bracket";

        add_line(doc, sk, xy, {-10.0, 0.0}, {10.0, 0.0});
        add_arc(doc, sk, xy, {10.0, 0.0}, {14.0, 4.0}, {10.0, 4.0});
        add_bezier(doc, sk, xy, {14.0, 4.0}, {0.0, 14.0}, {14.0, 11.0}, {7.0, 14.0});
        add_bezier(doc, sk, xy, {0.0, 14.0}, {-10.0, 8.0}, {-6.0, 14.0}, {-10.0, 12.0});
        add_line(doc, sk, xy, {-10.0, 8.0}, {-10.0, 0.0});
        add_circle(doc, sk, xy, 0.0, 5.0, 2.5);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_name = "Extrude Bezier Bracket";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 10};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        check(sv != nullptr && sv->m_has_freeform && sv->m_has_acc && sv->m_stats.cert_rc == (int)BREP_OK
                      && sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0
                      && sv->m_stats.bezier_cert_ok && sv->m_stats.n_bezier_checks > 0
                      && sv->m_stats.exact_volume > 1500.0,
              "Test18a EntityBezier2D+Arc+Line+Hole GroupExtrude exact NURBS + companion BrepShell + BezierCert="
                      + std::to_string(sv ? sv->m_stats.n_bezier_checks : 0u));
        if (sv) {
            const fs::path sp = out_dir / "test18a_bezier2d_bracket.step";
            sv->export_step(sp);
            record_step_manifest("T18a_bezier2d_freeform_hole", sp, sv->m_stats.exact_volume, 2e-2, 1);
        }
    }
    {
        /* 18b: Base Plate + EntityBezier2D Boss UNION + Through-Hole & Overlapping Cut (100% Native Zero-OCCT!) */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_base = doc.get_groups_sorted().back()->m_uuid;
        add_rect_lines(doc, sk_base, xy, 0.0, 0.0, 30.0, 16.0);

        auto &ex_base = doc.insert_group<GroupExtrude>(UUID::random(), sk_base);
        ex_base.m_wrkpl = xy;
        ex_base.m_source_group = sk_base;
        ex_base.m_dvec = {0, 0, 10};

        auto &sk_bez = doc.insert_group<GroupSketch>(UUID::random(), ex_base.m_uuid);
        auto &wp_top = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_top.m_group = sk_bez.m_uuid;
        wp_top.m_origin = {0.0, 0.0, 10.0};
        wp_top.m_normal = glm::quat_identity<double, glm::defaultp>();
        wp_top.m_size = {40.0, 40.0};
        sk_bez.m_active_wrkpl = wp_top.m_uuid;
        add_line(doc, sk_bez.m_uuid, wp_top.m_uuid, {22.0, 4.0}, {27.0, 4.0});
        add_bezier(doc, sk_bez.m_uuid, wp_top.m_uuid, {27.0, 4.0}, {27.0, 12.0}, {29.5, 6.0}, {29.5, 10.0});
        add_line(doc, sk_bez.m_uuid, wp_top.m_uuid, {27.0, 12.0}, {22.0, 12.0});
        add_line(doc, sk_bez.m_uuid, wp_top.m_uuid, {22.0, 12.0}, {22.0, 4.0});

        auto &ex_bez = doc.insert_group<GroupExtrude>(UUID::random(), sk_bez.m_uuid);
        ex_bez.m_name = "Native Bezier Boss";
        ex_bez.m_wrkpl = wp_top.m_uuid;
        ex_bez.m_source_group = sk_bez.m_uuid;
        ex_bez.m_dvec = {0, 0, 4};
        ex_bez.m_operation = IGroupSolidModel::Operation::UNION;

        auto &sk_hole = doc.insert_group<GroupSketch>(UUID::random(), ex_bez.m_uuid);
        sk_hole.m_active_wrkpl = xy;
        add_circle(doc, sk_hole.m_uuid, xy, 6.0, 8.0, 2.5);
        auto &ex_hole = doc.insert_group<GroupExtrude>(UUID::random(), sk_hole.m_uuid);
        ex_hole.m_name = "Through Hole";
        ex_hole.m_wrkpl = xy;
        ex_hole.m_source_group = sk_hole.m_uuid;
        ex_hole.m_dvec = {0, 0, 10};
        ex_hole.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        auto &sk_ov = doc.insert_group<GroupSketch>(UUID::random(), ex_hole.m_uuid);
        sk_ov.m_active_wrkpl = wp_top.m_uuid;
        add_rect_lines(doc, sk_ov.m_uuid, wp_top.m_uuid, 23.0, 6.0, 26.0, 10.0);
        auto &ex_ov = doc.insert_group<GroupExtrude>(UUID::random(), sk_ov.m_uuid);
        ex_ov.m_name = "Overlap Cut On Bezier Boss";
        ex_ov.m_wrkpl = wp_top.m_uuid;
        ex_ov.m_source_group = sk_ov.m_uuid;
        ex_ov.m_dvec = {0, 0, 5};
        ex_ov.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_ov = dynamic_cast<const SolidModelVerified *>(ex_ov.get_solid_model());
        check(sv_ov != nullptr && sv_ov->m_stats.cert_rc == (int)BREP_OK && sv_ov->m_stats.x64_watertight_ok
                      && sv_ov->m_stats.naked_edges == 0 && sv_ov->m_stats.exact_volume > 4700.0,
              "Test18b native Bezier2D boss UNION + through-hole + overlapping cut CERT OK (vol="
                      + std::to_string(sv_ov ? sv_ov->m_stats.exact_volume : 0.0) + ")");
        if (sv_ov) {
            const fs::path sp = out_dir / "test18b_bezier_plate_cut.step";
            sv_ov->export_step(sp);
            record_step_manifest("T18b_bezier_boss_bool_cut", sp, sv_ov->m_stats.exact_volume, 5e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 19: 4-Part Assembly (.d3ddoc) + HLR SVG & DXF + Multi-Body STEP
     *          + Honest Fail-Closed STEPImporter Check
     * ===================================================================== */
    std::cout << "\n=== TEST 19: 4-Part Assembly + Native HLR SVG/DXF + Multi-Body STEP + STEPImporter ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID zx = ref.get_workplane_zx_uuid();

        /* Part 1: BasePlate [0,40]x[0,30]x[0,6] with 2 mounting holes */
        UUID sk_bp = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_bp).m_name = "Sketch BasePlate";
        add_rect_lines(doc, sk_bp, xy, 0, 0, 40, 30);
        add_circle(doc, sk_bp, xy, 8, 15, 3);
        add_circle(doc, sk_bp, xy, 32, 15, 3);
        auto &ex_bp = doc.insert_group<GroupExtrude>(UUID::random(), sk_bp);
        ex_bp.m_name = "BasePlate";
        ex_bp.m_wrkpl = xy;
        ex_bp.m_source_group = sk_bp;
        ex_bp.m_dvec = {0, 0, 6};

        /* Part 2: Collet (Lathe stepped sleeve offset at X=60) */
        auto &sk_col = doc.insert_group<GroupSketch>(UUID::random(), ex_bp.m_uuid);
        sk_col.m_name = "Sketch Collet";
        sk_col.m_body.emplace();
        sk_col.m_body->m_name = "Collet";
        auto &wp_col = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_col.m_group = sk_col.m_uuid;
        wp_col.m_origin = {60.0, 15.0, 0.0};
        wp_col.m_normal = doc.get_entity<EntityWorkplane>(zx).m_normal;
        wp_col.m_size = {30.0, 30.0};
        sk_col.m_active_wrkpl = wp_col.m_uuid;
        add_poly_lines(doc, sk_col.m_uuid, wp_col.m_uuid, {{0, 4}, {0, 10}, {6, 10}, {6, 7}, {14, 7}, {14, 4}});
        auto &lathe_col = doc.insert_group<GroupLathe>(UUID::random(), sk_col.m_uuid);
        lathe_col.m_name = "Collet";
        lathe_col.m_wrkpl = wp_col.m_uuid;
        lathe_col.m_source_group = sk_col.m_uuid;
        lathe_col.m_normal = xy;
        lathe_col.m_origin = {wp_col.m_uuid, 1};

        /* Part 3: Wedge (beveled prism at X=0, Y=40) */
        auto &sk_wdg = doc.insert_group<GroupSketch>(UUID::random(), lathe_col.m_uuid);
        sk_wdg.m_name = "Sketch Wedge";
        sk_wdg.m_body.emplace();
        sk_wdg.m_body->m_name = "Wedge";
        sk_wdg.m_active_wrkpl = xy;
        add_poly_lines(doc, sk_wdg.m_uuid, xy, {{0, 40}, {24, 40}, {24, 46}, {10, 56}, {0, 56}});
        auto &ex_wdg = doc.insert_group<GroupExtrude>(UUID::random(), sk_wdg.m_uuid);
        ex_wdg.m_name = "Wedge";
        ex_wdg.m_wrkpl = xy;
        ex_wdg.m_source_group = sk_wdg.m_uuid;
        ex_wdg.m_dvec = {0, 0, 10};

        /* Part 4: ShowerHolder (rounded arc bracket with central bore at X=50, Y=40) */
        auto &sk_sh = doc.insert_group<GroupSketch>(UUID::random(), ex_wdg.m_uuid);
        sk_sh.m_name = "Sketch ShowerHolder";
        sk_sh.m_body.emplace();
        sk_sh.m_body->m_name = "ShowerHolder";
        sk_sh.m_active_wrkpl = xy;
        add_line(doc, sk_sh.m_uuid, xy, {52, 40}, {68, 40});
        add_arc(doc, sk_sh.m_uuid, xy, {68, 40}, {70, 42}, {68, 42});
        add_line(doc, sk_sh.m_uuid, xy, {70, 42}, {70, 54});
        add_arc(doc, sk_sh.m_uuid, xy, {70, 54}, {68, 56}, {68, 54});
        add_line(doc, sk_sh.m_uuid, xy, {68, 56}, {52, 56});
        add_arc(doc, sk_sh.m_uuid, xy, {52, 56}, {50, 54}, {52, 54});
        add_line(doc, sk_sh.m_uuid, xy, {50, 54}, {50, 42});
        add_arc(doc, sk_sh.m_uuid, xy, {50, 42}, {52, 40}, {52, 42});
        add_circle(doc, sk_sh.m_uuid, xy, 60, 48, 4);
        auto &ex_sh = doc.insert_group<GroupExtrude>(UUID::random(), sk_sh.m_uuid);
        ex_sh.m_name = "ShowerHolder";
        ex_sh.m_wrkpl = xy;
        ex_sh.m_source_group = sk_sh.m_uuid;
        ex_sh.m_dvec = {0, 0, 12};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *m_bp = dynamic_cast<const SolidModelVerified *>(ex_bp.get_solid_model());
        const auto *m_col = dynamic_cast<const SolidModelVerified *>(lathe_col.get_solid_model());
        const auto *m_wdg = dynamic_cast<const SolidModelVerified *>(ex_wdg.get_solid_model());
        const auto *m_sh = dynamic_cast<const SolidModelVerified *>(ex_sh.get_solid_model());
        const double exp_bp = (40.0 * 30.0 - 2.0 * M_PI * 9.0) * 6.0;
        const double exp_col = M_PI * ((100.0 - 16.0) * 6.0 + (49.0 - 16.0) * 8.0);
        const double exp_wdg = (24.0 * 16.0 - 0.5 * 14.0 * 10.0) * 10.0;
        const double exp_sh = (20.0 * 16.0 - (4.0 - M_PI) * 4.0 - M_PI * 16.0) * 12.0;

        auto part_ok = [](const SolidModelVerified *m, double exp_v) {
            return m && m->has_valid_solid() && m->m_stats.cert_rc == (int)BREP_OK && m->m_stats.x64_watertight_ok
                   && m->m_stats.naked_edges == 0 && std::abs(m->m_stats.exact_volume - exp_v) < 0.05;
        };
        check(part_ok(m_bp, exp_bp) && part_ok(m_col, exp_col) && part_ok(m_wdg, exp_wdg) && part_ok(m_sh, exp_sh),
              "Test19 all 4 assembly parts CERT OK, watertight, 0 naked, exact analytic volumes");

        const fs::path assy_step = out_dir / "test19_assembly4_multi.step";
        if (m_bp && m_col && m_wdg && m_sh) {
            /* Multi-body HLR SVG & DXF export */
            const fs::path assy_svg = out_dir / "test19_assembly4_hlr.svg";
            const fs::path assy_dxf = out_dir / "test19_assembly4_hlr.dxf";
            const glm::dquat iso_q = glm::normalize(glm::quat_cast(glm::dmat3(
                    glm::normalize(glm::dvec3(1.0, -1.0, 0.0)), glm::normalize(glm::dvec3(1.0, 1.0, 2.0)),
                    glm::normalize(glm::dvec3(1.0, 1.0, -1.0)))));
            SolidModel::export_projections(assy_svg, {m_bp, m_col, m_wdg, m_sh}, {35, 30, 5}, iso_q);
            SolidModel::export_projections(assy_dxf, {m_bp, m_col, m_wdg, m_sh}, {35, 30, 5}, iso_q);

            const std::string svg_s = read_file_text(assy_svg);
            const std::string dxf_s = read_file_text(assy_dxf);
            check(svg_s.find("<svg") != std::string::npos && svg_s.find("id=\"visible\"") != std::string::npos
                          && svg_s.find("id=\"hidden\"") != std::string::npos
                          && (svg_s.find("<path d=\"M") != std::string::npos || svg_s.find("<line") != std::string::npos),
                  "Test19 4-part assembly native HLR SVG exported with visible + hidden analytic curves ("
                          + std::to_string(svg_s.size()) + " bytes)");
            check(dxf_s.find("ENTITIES") != std::string::npos && dxf_s.find("VISIBLE") != std::string::npos
                          && dxf_s.find("HIDDEN") != std::string::npos && dxf_s.find("LINE") != std::string::npos,
                  "Test19 4-part assembly native HLR DXF exported with VISIBLE + HIDDEN layers ("
                          + std::to_string(dxf_s.size()) + " bytes)");

            /* Multi-body AP214 STEPExporter (4 distinct bodies in one STEP file!) */
            STEPExporter exporter("Assembly4_ZeroOCCT");
            m_bp->add_to_step_exporter(exporter, "BasePlate");
            m_col->add_to_step_exporter(exporter, "Collet");
            m_wdg->add_to_step_exporter(exporter, "Wedge");
            m_sh->add_to_step_exporter(exporter, "ShowerHolder");
            exporter.write(assy_step);
            const double total_vol = exp_bp + exp_col + exp_wdg + exp_sh;
            record_step_manifest("T19_assembly4_multibody", assy_step, total_vol, 3e-3, 4);
        }

        /* Honest fail-closed STEPImporter check on an existing STEP file (zero OCCT!) */
        g_last_import_warning.clear();
        auto imp_res = STEPImporter::import(assy_step);
        auto imp_sh = STEPImporter::import_shapes(assy_step);
        check(fs::exists(assy_step) && imp_res.faces.empty() && imp_sh == nullptr
                      && g_last_import_warning.find("zero-OCCT mode") != std::string::npos,
              "Test19 STEPImporter fails closed with zero-OCCT diagnostic on existing STEP file");
    }
