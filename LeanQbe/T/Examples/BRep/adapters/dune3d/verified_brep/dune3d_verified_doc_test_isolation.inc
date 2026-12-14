/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * TEST 13 (included by `dune3d_verified_doc_test.cpp`):
 *   Live `SolidModelVerified` 3-Tier Non-Cascading Fallback Isolation,
 *   `ResolvedPredecessor` Rule-of-Five move semantics, `{UNION, DIFFERENCE}`
 *   commutation vs `INTERSECTION` fail-closed, conservative curved-surface AABB
 *   overlap, hardened Tier 3 analytical re-ingestion, and wrap-around
 *   `[ARC0, LINE1, ARC2]` Cayley arc loop extrusion.
 */

    /* =====================================================================
     * TEST 13: Live SolidModelVerified Fallback Isolation (Tier 1/2/3),
     *          Rule-of-Five, INTERSECTION Fail-Closed, Curved-AABB Overlap,
     *          Hardened Tier 3 Re-Ingestion, & Wrap-Around Cayley Arcs!
     * ===================================================================== */
    std::cout << "\n=== TEST 13: Live SolidModelVerified Fallback Isolation & Hardening ===\n";

    /* 13a: ResolvedPredecessor Rule-of-Five compile-time traits & move semantics */
    {
        using RP = verified_detail::ResolvedPredecessor;
        static_assert(!std::is_copy_constructible_v<RP>, "ResolvedPredecessor must not be copy-constructible");
        static_assert(!std::is_copy_assignable_v<RP>, "ResolvedPredecessor must not be copy-assignable");
        static_assert(std::is_move_constructible_v<RP>, "ResolvedPredecessor must be move-constructible");
        static_assert(std::is_move_assignable_v<RP>, "ResolvedPredecessor must be move-assignable");

        RP a{};
        brep_make_box_i64(&a.reingested_shell, 0, 0, 0, 4, 4, 4);
        a.has_reingested_shell = true;
        a.kind = verified_detail::PredKind::REINGESTED_OCC;

        RP b(std::move(a));
        check(!a.has_reingested_shell && a.reingested_shell.surfs == nullptr
                      && a.kind == verified_detail::PredKind::NONE && b.has_reingested_shell
                      && b.reingested_shell.n_faces == 6u && b.kind == verified_detail::PredKind::REINGESTED_OCC,
              "Test13a ResolvedPredecessor move ctor transfers BrepShell ownership cleanly (0 double-free)");

        RP c{};
        brep_make_box_i64(&c.reingested_shell, 0, 0, 0, 2, 2, 2);
        c.has_reingested_shell = true;
        c = std::move(b);
        check(!b.has_reingested_shell && b.reingested_shell.surfs == nullptr && c.has_reingested_shell
                      && c.reingested_shell.n_faces == 6u,
              "Test13a ResolvedPredecessor move assignment frees old shell and transfers cleanly");
    }

    /* 13b + 13c: Real Dune 3D Document Tier 2 Disjoint-Boolean Commutation, persistent ISOLATED,
     *            viewport/mesh/volume/STEP fidelity, overlapping & INTERSECTION fail-closed,
     *            GroupSolidModelOperation & GroupLinearArray propagation! */
    {
        const fs::path doc13_path = out_dir / "test13_fallback_isolation.d3ddoc";
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();

        /* Step 1: Verified base plate [0, 30] x [0, 16] x [0, 10] */
        UUID sk_base = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_base).m_name = "Sketch Plate13";
        add_rect_lines(doc, sk_base, xy, 0.0, 0.0, 30.0, 16.0);
        auto &ex_base = doc.insert_group<GroupExtrude>(UUID::random(), sk_base);
        ex_base.m_name = "Base Plate13";
        ex_base.m_wrkpl = xy;
        ex_base.m_source_group = sk_base;
        ex_base.m_dvec = {0, 0, 10};

        /* Step 2: Localized OCCT fallback via EntityBezier2D boss on RIGHT end x in [22, 29], z in [10, 14] */
        auto &sk_bez = doc.insert_group<GroupSketch>(UUID::random(), ex_base.m_uuid);
        sk_bez.m_name = "Sketch Bezier Boss";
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
        ex_bez.m_name = "OCC Bezier Boss";
        ex_bez.m_wrkpl = wp_top.m_uuid;
        ex_bez.m_source_group = sk_bez.m_uuid;
        ex_bez.m_dvec = {0, 0, 4};
        ex_bez.m_operation = IGroupSolidModel::Operation::UNION;

        /* Step 3: Downstream DISJOINT verified circular through-hole on LEFT end (6, 8), R=2.5 (Tier 2!) */
        auto &sk_hole = doc.insert_group<GroupSketch>(UUID::random(), ex_bez.m_uuid);
        sk_hole.m_name = "Sketch Disjoint Hole";
        sk_hole.m_active_wrkpl = xy;
        add_circle(doc, sk_hole.m_uuid, xy, 6.0, 8.0, 2.5);
        auto &ex_hole = doc.insert_group<GroupExtrude>(UUID::random(), sk_hole.m_uuid);
        ex_hole.m_name = "Verified Disjoint Hole";
        ex_hole.m_wrkpl = xy;
        ex_hole.m_source_group = sk_hole.m_uuid;
        ex_hole.m_dvec = {0, 0, 10};
        ex_hole.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* Step 4: SECOND downstream DISJOINT verified boss [2, 10] x [1, 4] x [10, 13]
         *         (predecessor is now last_v != nullptr carrying deferred Bezier op -> MUST keep ISOLATED!) */
        auto &sk_b2 = doc.insert_group<GroupSketch>(UUID::random(), ex_hole.m_uuid);
        sk_b2.m_name = "Sketch Disjoint Boss2";
        sk_b2.m_active_wrkpl = wp_top.m_uuid;
        add_rect_lines(doc, sk_b2.m_uuid, wp_top.m_uuid, 2.0, 1.0, 10.0, 4.0);
        auto &ex_b2 = doc.insert_group<GroupExtrude>(UUID::random(), sk_b2.m_uuid);
        ex_b2.m_name = "Verified Disjoint Boss2";
        ex_b2.m_wrkpl = wp_top.m_uuid;
        ex_b2.m_source_group = sk_b2.m_uuid;
        ex_b2.m_dvec = {0, 0, 3};
        ex_b2.m_operation = IGroupSolidModel::Operation::UNION;

        /* Step 5: Downstream OVERLAPPING pocket [23, 26] x [6, 10] x [10, 15] cutting the deferred Bezier boss!
         *         MUST fail closed to SolidModelOcc (never commute past overlapping deferred op!). */
        auto &sk_ov = doc.insert_group<GroupSketch>(UUID::random(), ex_b2.m_uuid);
        sk_ov.m_name = "Sketch Overlap Cut";
        sk_ov.m_active_wrkpl = wp_top.m_uuid;
        add_rect_lines(doc, sk_ov.m_uuid, wp_top.m_uuid, 23.0, 6.0, 26.0, 10.0);
        auto &ex_ov = doc.insert_group<GroupExtrude>(UUID::random(), sk_ov.m_uuid);
        ex_ov.m_name = "Overlap Cut FailClosed";
        ex_ov.m_wrkpl = wp_top.m_uuid;
        ex_ov.m_source_group = sk_ov.m_uuid;
        ex_ov.m_dvec = {0, 0, 5};
        ex_ov.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* Separate body B2 for INTERSECTION fail-closed directly on a Tier-2 isolated SolidModelVerified! */
        auto &sk_i_base = doc.insert_group<GroupSketch>(UUID::random(), ex_ov.m_uuid);
        sk_i_base.m_name = "Sketch Inter Body Base";
        sk_i_base.m_body.emplace();
        sk_i_base.m_body->m_name = "Body Inter Guard";
        sk_i_base.m_active_wrkpl = xy;
        add_rect_lines(doc, sk_i_base.m_uuid, xy, 0.0, 0.0, 30.0, 16.0);
        auto &ex_i_base = doc.insert_group<GroupExtrude>(UUID::random(), sk_i_base.m_uuid);
        ex_i_base.m_name = "Inter Base";
        ex_i_base.m_wrkpl = xy;
        ex_i_base.m_source_group = sk_i_base.m_uuid;
        ex_i_base.m_dvec = {0, 0, 10};

        auto &ex_i_bez = doc.insert_group<GroupExtrude>(UUID::random(), ex_i_base.m_uuid);
        ex_i_bez.m_name = "Inter OCC Bezier";
        ex_i_bez.m_wrkpl = wp_top.m_uuid;
        ex_i_bez.m_source_group = sk_bez.m_uuid;
        ex_i_bez.m_dvec = {0, 0, 4};
        ex_i_bez.m_operation = IGroupSolidModel::Operation::UNION;

        /* Disjoint region x in [0, 12], but op == INTERSECTION -> MUST fail closed to OCC! */
        auto &sk_inter = doc.insert_group<GroupSketch>(UUID::random(), ex_i_bez.m_uuid);
        sk_inter.m_name = "Sketch Disjoint Inter";
        sk_inter.m_active_wrkpl = xy;
        add_rect_lines(doc, sk_inter.m_uuid, xy, 0.0, 0.0, 12.0, 16.0);
        auto &ex_inter = doc.insert_group<GroupExtrude>(UUID::random(), sk_inter.m_uuid);
        ex_inter.m_name = "Inter Disjoint FailClosed";
        ex_inter.m_wrkpl = xy;
        ex_inter.m_source_group = sk_inter.m_uuid;
        ex_inter.m_dvec = {0, 0, 14};
        ex_inter.m_operation = IGroupSolidModel::Operation::INTERSECTION;

        /* Separate small verified tool body at x in [-8, 4] (strictly disjoint from Bezier boss) */
        auto &sk_tool = doc.insert_group<GroupSketch>(UUID::random(), ex_inter.m_uuid);
        sk_tool.m_name = "Sketch Disjoint Tool";
        sk_tool.m_body.emplace();
        sk_tool.m_body->m_name = "Body Disjoint Tool";
        sk_tool.m_active_wrkpl = xy;
        add_rect_lines(doc, sk_tool.m_uuid, xy, -8.0, 2.0, 4.0, 12.0);
        auto &ex_tool = doc.insert_group<GroupExtrude>(UUID::random(), sk_tool.m_uuid);
        ex_tool.m_name = "Disjoint Tool";
        ex_tool.m_wrkpl = xy;
        ex_tool.m_source_group = sk_tool.m_uuid;
        ex_tool.m_dvec = {0, 0, 10};

        /* 13c-1: 2-body GroupSolidModelOperation UNION (isolated ex_b2 U disjoint ex_tool -> Verified ISOLATED!) */
        auto &op_u13 = doc.insert_group<GroupSolidModelOperation>(UUID::random(), ex_tool.m_uuid);
        op_u13.m_name = "Bool Union Isolated";
        op_u13.m_body.emplace();
        op_u13.m_body->m_name = "Body Bool Union Iso";
        op_u13.m_operation = IGroupSolidModel::Operation::UNION;
        op_u13.m_source_group_argument = ex_b2.m_uuid;
        op_u13.m_source_group_tool = ex_tool.m_uuid;

        /* 13c-2: 2-body GroupSolidModelOperation INTERSECTION (isolated ex_b2 ∩ ex_tool -> MUST fail closed!) */
        auto &op_i13 = doc.insert_group<GroupSolidModelOperation>(UUID::random(), op_u13.m_uuid);
        op_i13.m_name = "Bool Inter Isolated FailClosed";
        op_i13.m_body.emplace();
        op_i13.m_body->m_name = "Body Bool Inter Iso";
        op_i13.m_operation = IGroupSolidModel::Operation::INTERSECTION;
        op_i13.m_source_group_argument = ex_b2.m_uuid;
        op_i13.m_source_group_tool = ex_tool.m_uuid;

        /* 13c-3: GroupLinearArray (Sources::BODY) of isolated ex_b2 -> MUST fail closed to OCCT (preserving Bezier)! */
        auto &arr13 = doc.insert_group<GroupLinearArray>(UUID::random(), op_i13.m_uuid);
        arr13.m_name = "Array Isolated Body FailClosed";
        arr13.m_body.emplace();
        arr13.m_body->m_name = "Body Array Iso";
        arr13.m_sources = GroupReplicate::Sources::BODY;
        arr13.m_source_group = ex_b2.m_uuid;
        arr13.m_count = 2;
        arr13.m_dvec = {0.0, 25.0, 0.0};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc13_path);

        /* Reload in BOTH Verified (1) and Pure OCCT (0) modes for exact A/B parity! */
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc13_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc13_path);

        auto get_sm = [](const Document &d, const char *nm) -> const SolidModel * {
            const auto *g = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(d, nm));
            return g ? g->get_solid_model() : nullptr;
        };

        const SolidModel *m_bez_v = get_sm(dv, "OCC Bezier Boss");
        check(m_bez_v != nullptr && !m_bez_v->is_verified_brep() && !m_bez_v->get_occ_shape().IsNull(),
              "Test13b Bezier boss genuinely fell back to SolidModelOcc with non-null delta m_shape");

        const auto *sv_hole = dynamic_cast<const SolidModelVerified *>(get_sm(dv, "Verified Disjoint Hole"));
        const double occ_v_hole = compute_occ_volume(get_sm(do_, "Verified Disjoint Hole")->get_occ_shape_acc());
        check(sv_hole != nullptr && sv_hole->m_stats.isolated_from_occ && sv_hole->m_stats.commuted_occ_count == 1u
                      && sv_hole->m_stats.deferred_replay_ok && sv_hole->m_deferred_occ_ops.size() == 1u
                      && sv_hole->verified_status_string().find("ISOLATED commuted=1") != std::string::npos,
              "Test13b Tier 2 commuted disjoint hole past OCCT Bezier boss as SolidModelVerified (ISOLATED)");
        if (sv_hole) {
            const double mesh_v = compute_faces_signed_volume(sv_hole->m_faces);
            const double acc_v = compute_occ_volume(sv_hole->get_occ_shape_acc());
            check(std::abs(sv_hole->m_stats.exact_volume - occ_v_hole) < 0.05
                          && std::abs(acc_v - occ_v_hole) < 0.05 && std::abs(mesh_v - occ_v_hole) < 2.0,
                  "Test13b Tier 2 viewport mesh, exact_volume, and get_occ_shape_acc include deferred Bezier boss ("
                          + std::to_string(sv_hole->m_stats.exact_volume) + " vs OCC " + std::to_string(occ_v_hole)
                          + ", mesh=" + std::to_string(mesh_v) + ")");
            const fs::path step13 = out_dir / "test13b_isolated.step";
            sv_hole->export_step(step13);
            STEPControl_Reader sr;
            bool step_ok = (sr.ReadFile(step13.c_str()) == IFSelect_RetDone && sr.TransferRoots() > 0);
            double sv_step = step_ok ? compute_occ_volume(sr.OneShape()) : 0.0;
            check(step_ok && std::abs(sv_step - occ_v_hole) < 0.05,
                  "Test13b export_step on Tier 2 isolated model preserves deferred Bezier boss (vol="
                          + std::to_string(sv_step) + ")");
        }

        const auto *sv_b2 = dynamic_cast<const SolidModelVerified *>(get_sm(dv, "Verified Disjoint Boss2"));
        const double occ_v_b2 = compute_occ_volume(get_sm(do_, "Verified Disjoint Boss2")->get_occ_shape_acc());
        check(sv_b2 != nullptr && sv_b2->m_stats.isolated_from_occ && sv_b2->m_stats.commuted_occ_count == 1u
                      && sv_b2->m_stats.deferred_replay_ok
                      && sv_b2->verified_status_string().find("ISOLATED commuted=1") != std::string::npos
                      && std::abs(sv_b2->m_stats.exact_volume - occ_v_b2) < 0.05,
              "Test13b subsequent disjoint verified feature preserves ISOLATED status & combined volume ("
                      + std::to_string(sv_b2 ? sv_b2->m_stats.exact_volume : 0.0) + " vs OCC "
                      + std::to_string(occ_v_b2) + ")");

        const SolidModel *m_ov = get_sm(dv, "Overlap Cut FailClosed");
        const double occ_v_ov = compute_occ_volume(get_sm(do_, "Overlap Cut FailClosed")->get_occ_shape_acc());
        check(m_ov != nullptr && !m_ov->is_verified_brep()
                      && std::abs(compute_occ_volume(m_ov->get_occ_shape_acc()) - occ_v_ov) < 0.05,
              "Test13b overlapping cut on deferred Bezier boss failed closed to OCCT with exact volume");

        const SolidModel *m_int = get_sm(dv, "Inter Disjoint FailClosed");
        const double occ_v_int = compute_occ_volume(get_sm(do_, "Inter Disjoint FailClosed")->get_occ_shape_acc());
        check(m_int != nullptr && !m_int->is_verified_brep()
                      && std::abs(compute_occ_volume(m_int->get_occ_shape_acc()) - occ_v_int) < 0.05,
              "Test13b disjoint INTERSECTION past OCCT Bezier boss failed closed (never commutes INTERSECTION!)");

        const auto *sv_bu = dynamic_cast<const SolidModelVerified *>(get_sm(dv, "Bool Union Isolated"));
        const double occ_v_bu = compute_occ_volume(get_sm(do_, "Bool Union Isolated")->get_occ_shape_acc());
        check(sv_bu != nullptr && sv_bu->m_stats.isolated_from_occ && sv_bu->m_stats.deferred_replay_ok
                      && std::abs(sv_bu->m_stats.exact_volume - occ_v_bu) < 0.05,
              "Test13c 2-body UNION with disjoint tool propagated deferred Bezier op as SolidModelVerified");

        const SolidModel *m_bi = get_sm(dv, "Bool Inter Isolated FailClosed");
        const double occ_v_bi = compute_occ_volume(get_sm(do_, "Bool Inter Isolated FailClosed")->get_occ_shape_acc());
        check(m_bi != nullptr && !m_bi->is_verified_brep()
                      && std::abs(compute_occ_volume(m_bi->get_occ_shape_acc()) - occ_v_bi) < 0.05,
              "Test13c 2-body INTERSECTION on isolated body failed closed to OCCT with exact volume");

        const SolidModel *m_arr = get_sm(dv, "Array Isolated Body FailClosed");
        const double occ_v_arr = compute_occ_volume(get_sm(do_, "Array Isolated Body FailClosed")->get_occ_shape_acc());
        check(m_arr != nullptr && !m_arr->is_verified_brep()
                      && std::abs(compute_occ_volume(m_arr->get_occ_shape_acc()) - occ_v_arr) < 0.1,
              "Test13c GroupLinearArray(BODY) on isolated body failed closed to OCCT preserving Bezier boss");
    }

    /* 13d: Real Dune 3D Tier 3 Analytical Re-Ingestion (GroupChamfer -> overlapping verified bore)
     *      + Hardened negative re-ingestion tests (tiny non-convex notch, oblique cylinder, multi-solid) */
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_b = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_b).m_name = "Sketch Chamfer Box13";
        add_rect_lines(doc, sk_b, xy, 0.0, 0.0, 20.0, 20.0);

        auto &ex_b = doc.insert_group<GroupExtrude>(UUID::random(), sk_b);
        ex_b.m_name = "Box13";
        ex_b.m_wrkpl = xy;
        ex_b.m_source_group = sk_b;
        ex_b.m_dvec = {0, 0, 20};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_box = dynamic_cast<const SolidModelVerified *>(ex_b.get_solid_model());
        unsigned int ch_eid = sv_box ? find_vertical_edge(*sv_box, 20.0, 0.0, 20.0) : UINT32_MAX;
        check(sv_box != nullptr && ch_eid != UINT32_MAX, "Test13d located vertical box edge for OCCT GroupChamfer");

        auto &ch = doc.insert_group<GroupChamfer>(UUID::random(), ex_b.m_uuid);
        ch.m_name = "OCCT Chamfer13";
        ch.m_radius = 4.0;
        if (ch_eid != UINT32_MAX)
            ch.m_edges.insert(ch_eid);

        auto &sk_bore = doc.insert_group<GroupSketch>(UUID::random(), ch.m_uuid);
        sk_bore.m_name = "Sketch Reingest Bore13";
        sk_bore.m_active_wrkpl = xy;
        add_circle(doc, sk_bore.m_uuid, xy, 10.0, 10.0, 4.0);
        auto &ex_bore = doc.insert_group<GroupExtrude>(UUID::random(), sk_bore.m_uuid);
        ex_bore.m_name = "Verified Reingested Bore13";
        ex_bore.m_wrkpl = xy;
        ex_bore.m_source_group = sk_bore.m_uuid;
        ex_bore.m_dvec = {0, 0, 20};
        ex_bore.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ch.m_uuid);
        doc.update_pending();

        const auto *sv_re = dynamic_cast<const SolidModelVerified *>(ex_bore.get_solid_model());
        const double exp_re = 8000.0 - 0.5 * 4.0 * 4.0 * 20.0 - M_PI * 16.0 * 20.0;
        check(sv_re != nullptr && sv_re->m_stats.reingested_from_occ && sv_re->m_stats.cert_rc == (int)BREP_OK
                      && sv_re->m_stats.x64_watertight_ok && sv_re->m_stats.naked_edges == 0
                      && sv_re->verified_status_string().find("REINGESTED") != std::string::npos
                      && std::abs(sv_re->m_stats.exact_volume - exp_re) < 0.05,
              "Test13d Tier 3 re-ingested real OCCT GroupChamfer box and executed certified overlapping bore (vol="
                      + std::to_string(sv_re ? sv_re->m_stats.exact_volume : 0.0) + " vs " + std::to_string(exp_re)
                      + ")");

        /* Direct Tier 3 fail-closed negative tests */
        BrepCtx ctx{};
        brep_ctx_init(&ctx, 0);
        {
            /* Tiny non-convex notch (< 1e-6 relative volume!) MUST be rejected (never convex-hulled!) */
            TopoDS_Shape big = BRepPrimAPI_MakeBox(gp_Pnt(0, 0, 0), gp_Pnt(20, 20, 20)).Shape();
            TopoDS_Shape notch = BRepPrimAPI_MakeBox(gp_Pnt(9.95, 9.95, 19.95), gp_Pnt(10.05, 10.05, 20.5)).Shape();
            TopoDS_Shape notched = BRepAlgoAPI_Cut(big, notch).Shape();
            BrepShell sh_bad{};
            std::string reason;
            bool ok_re = SolidModelVerified::try_reingest_occ_shape(notched, ctx, sh_bad, reason);
            brep_shell_free(&sh_bad);
            check(!ok_re, "Test13d Tier 3 rejected tiny non-convex notched polyhedron (" + reason + ")");
        }
        {
            /* Oblique-capped cylinder (n_plane == 2 && n_cyl == 1 with 15-deg tilted top cap!) MUST be rejected! */
            TopoDS_Shape cyl = BRepPrimAPI_MakeCylinder(5.0, 20.0).Shape();
            TopoDS_Shape cutter = BRepPrimAPI_MakeBox(gp_Pnt(-20, -20, 12), gp_Pnt(20, 20, 30)).Shape();
            gp_Trsf tilt;
            tilt.SetRotation(gp_Ax1(gp_Pnt(0, 0, 12), gp_Dir(0, 1, 0)), 15.0 * M_PI / 180.0);
            TopoDS_Shape tilted_cutter = BRepBuilderAPI_Transform(cutter, tilt, true).Shape();
            TopoDS_Shape oblique_cyl = BRepAlgoAPI_Cut(cyl, tilted_cutter).Shape();
            BrepShell sh_bad{};
            std::string reason;
            bool ok_re = SolidModelVerified::try_reingest_occ_shape(oblique_cyl, ctx, sh_bad, reason);
            brep_shell_free(&sh_bad);
            check(!ok_re, "Test13d Tier 3 rejected oblique-capped cylinder (" + reason + ")");
        }
        {
            /* Multi-solid compound MUST be rejected! */
            BRep_Builder bb;
            TopoDS_Compound comp;
            bb.MakeCompound(comp);
            bb.Add(comp, BRepPrimAPI_MakeBox(gp_Pnt(0, 0, 0), gp_Pnt(5, 5, 5)).Shape());
            bb.Add(comp, BRepPrimAPI_MakeBox(gp_Pnt(10, 0, 0), gp_Pnt(15, 5, 5)).Shape());
            BrepShell sh_bad{};
            std::string reason;
            bool ok_re = SolidModelVerified::try_reingest_occ_shape(comp, ctx, sh_bad, reason);
            brep_shell_free(&sh_bad);
            check(!ok_re, "Test13d Tier 3 rejected multi-solid compound (" + reason + ")");
        }
    }

    /* 13e: Conservative curved-surface AABB overlap check (Cayley arc bulging past gverts!) */
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk).m_name = "Sketch Arc Bulge";
        const double c45 = 10.0 * std::cos(M_PI / 4.0);
        const double s45 = 10.0 * std::sin(M_PI / 4.0);
        /* Circular sector from -45 deg to +45 deg around (0,0), R=10:
         * vertices sit at (0,0) and (7.071, +-7.071), while arc bulges out to X = 10.0! */
        add_line(doc, sk, xy, {0.0, 0.0}, {c45, -s45});
        add_arc(doc, sk, xy, {c45, -s45}, {c45, s45}, {0.0, 0.0});
        add_line(doc, sk, xy, {c45, s45}, {0.0, 0.0});

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_name = "Arc Bulge Sector";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 10};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        check(sv != nullptr && sv->has_valid_solid(), "Test13e Cayley -45..+45 deg arc sector built via SolidModelVerified");
        if (sv) {
            TopoDS_Shape box_hit_bulge = BRepPrimAPI_MakeBox(gp_Pnt(8.0, -2.0, 0.0), gp_Pnt(12.0, 2.0, 10.0)).Shape();
            TopoDS_Shape box_far = BRepPrimAPI_MakeBox(gp_Pnt(12.0, -2.0, 0.0), gp_Pnt(15.0, 2.0, 10.0)).Shape();
            bool disj_hit = SolidModelVerified::shell_occ_bbox_disjoint(sv->m_shell, box_hit_bulge, 1e-4);
            bool disj_far = SolidModelVerified::shell_occ_bbox_disjoint(sv->m_shell, box_far, 1e-4);
            check(!disj_hit && disj_far,
                  "Test13e conservative curved-surface AABB caught bulge overlap at X in [8,12] (beyond gverts maxX=7.07) & allowed far [12,15]");
        }
    }

    /* 13f: Wrap-around [ARC0, LINE1, ARC2] Cayley arc loop extrusion! */
    {
        const fs::path doc13f_path = out_dir / "test13f_wrap_arc.d3ddoc";
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk).m_name = "Sketch Wrap Arc";
        /* Add ARC0 (0..50 deg), then LINE1 closing from 110 deg back to 0 deg, then ARC2 (50..110 deg):
         * In closed loop order, ARC0 and ARC2 are adjacent across wrap-around around LINE1! */
        const double R = 10.0;
        const glm::dvec2 p0(R, 0.0);
        const glm::dvec2 p1(R * std::cos(50.0 * M_PI / 180.0), R * std::sin(50.0 * M_PI / 180.0));
        const glm::dvec2 p2(R * std::cos(110.0 * M_PI / 180.0), R * std::sin(110.0 * M_PI / 180.0));
        add_arc(doc, sk, xy, p0, p1, {0.0, 0.0});
        add_line(doc, sk, xy, p2, p0);
        add_arc(doc, sk, xy, p1, p2, {0.0, 0.0});

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_name = "Extrude Wrap Arc";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 5};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc13f_path);

        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc13f_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc13f_path);
        const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, "Extrude Wrap Arc"));
        const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
        const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, "Extrude Wrap Arc"));
        const double occ_v =
                (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.naked_edges == 0 && std::abs(sv->m_stats.exact_volume - occ_v) < 0.05,
              "Test13f wrap-around [ARC0, LINE1, ARC2] Cayley arc loop extruded cleanly via SolidModelVerified (vol="
                      + std::to_string(sv ? sv->m_stats.exact_volume : 0.0) + " vs OCC " + std::to_string(occ_v)
                      + ")");
    }
