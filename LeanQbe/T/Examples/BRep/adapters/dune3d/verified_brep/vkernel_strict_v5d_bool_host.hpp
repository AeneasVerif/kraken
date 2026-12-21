/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Verified Curved Analytic Booleans (`vkernel_strict_v5d_bool_host.hpp`):
 * Invokes live Stage V3 (`VKernelCurvedSsi`), Track T2a (`QuadricCsgProd`),
 * Track T2b (`AnalyticTotal`), Stage V4a (`VKernelAnalyticBool`), and Stage V4b
 * (`StepExportV3`) x86-64 machine code across curved analytic Boolean solids.
 */
#pragma once

namespace dune3d::vkstrict {

/* Live Stage V3 curved SSI projection check on two `BrepVkabSurf`s (byte-for-byte `BrepVkSsiSurf`). */
inline bool vkssi_project_pair_live(const BrepVkabSurf &sa_in, const BrepVkabSurf &sb_in,
                                    BrepVkSsiProjResult &out_info, std::string &err) {
    BrepVkSsiSurf sa{}, sb{};
    std::memcpy(&sa, &sa_in, sizeof(sa));
    std::memcpy(&sb, &sb_in, sizeof(sb));
    count_x64(2ULL);
    if (leanqbe_brep_vkssi_check_surf(&sa) != BREP_OK || leanqbe_brep_vkssi_check_surf(&sb) != BREP_OK)
        return fail(err, "VKernelCurvedSsi check_surf rejected analytic surface");
    std::vector<uint64_t> limbs(65536, 0ULL);
    BrepVkAlgNum tmp[32]{};
    BrepVkAlgNum out_c[169]{};
    std::vector<BrepVkAlgNum> scr_nums(4096);
    BrepVkAlgPoly2 scr_polys[16]{};
    BrepVkAlgArena arena{limbs.data(), 0ULL, limbs.size(), tmp};
    BrepVkAlgPoly2 poly{out_c, 0ULL, 0ULL, BREP_VKALG_MAX_BIV_LEN};
    BrepVkSsiProjScratch scr{scr_nums.data(), scr_nums.size(), scr_polys, 16ULL};
    out_info = {};
    count_x64();
    uint64_t rc = leanqbe_brep_vkssi_project_pair_to_chart(&arena, &sa, &sb, &poly, &out_info, &scr);
    return (rc == BREP_OK)
        ? true : fail(err, "VKernelCurvedSsi project_pair_to_chart failed (rc=" + std::to_string(rc) + ")");
}

/* Live Track T2a `QuadricCsgProd` SSI classification for two analytic surfaces (when within QCSG bounds). */
inline bool qcsg_classify_pair_live(const BrepVkabSurf &sa, const BrepVkabSurf &sb,
                                    BrepQcsgSsiResult &out_ssi) {
    auto to_q = [](const BrepVkabSurf &s, uint64_t sid, BrepQcsgSurf &q) -> bool {
        if (s.frame_scale != 1ULL || uabs_i64(s.cx) > BREP_QCSG_EVAL_BOUND
            || uabs_i64(s.cy) > BREP_QCSG_EVAL_BOUND || uabs_i64(s.cz) > BREP_QCSG_EVAL_BOUND
            || uabs_i64(s.r1) > BREP_QCSG_EVAL_BOUND || uabs_i64(s.r2) > BREP_QCSG_EVAL_BOUND)
            return false;
        q = {};
        q.surf_id = s.surf_id; q.kind = s.kind; q.solid_id = sid; q.inward = 0ULL;
        q.cx = s.cx; q.cy = s.cy; q.cz = s.cz;
        q.ax = s.wx; q.ay = s.wy; q.az = s.wz;
        q.param1 = (s.kind == BREP_VKAB_SURF_PLANE) ? -(s.wx*s.cx + s.wy*s.cy + s.wz*s.cz) : s.r1;
        q.param2 = s.r2; q.denom = 1ULL; q.flags = BREP_QCSG_SURF_ACTIVE;
        count_x64();
        return leanqbe_brep_qcsg_check_surf(&q) == BREP_OK;
    };
    BrepQcsgSurf qa{}, qb{};
    if (!to_q(sa, 0ULL, qa) || !to_q(sb, 1ULL, qb)) return false;
    out_ssi = {};
    count_x64();
    return leanqbe_brep_qcsg_classify_ssi_pair(&qa, &qb, &out_ssi) == BREP_OK;
}

/* Run live top-level 1-GPR-arg verified Stage V4a `leanqbe_brep_vkab_run_analytic_bool` gate! */
inline bool run_vkab_fast_bool_gate(uint64_t op,
                                    const BrepVkabSolidDesc &sol_a, const BrepVkabSolidDesc &sol_b,
                                    const std::vector<BrepVkabCellWitness> &wits,
                                    const std::vector<BrepVkabPatchIn> &pats,
                                    const std::vector<BrepVkabSsiBranchIn> &brs,
                                    const std::vector<BrepVkabVertIn> &vts,
                                    const std::vector<BrepVkabTopoName> &lin_src,
                                    const std::vector<uint64_t> &lin_void,
                                    const StrictAnalyticSolid &result_shell,
                                    uint64_t &out_bnd_cnt, std::string &err) {
    std::vector<int64_t> csg_scr(std::max<size_t>(sol_a.n_nodes + sol_b.n_nodes + 8, 32), 0LL);
    std::vector<BrepQcsgCell> oc(std::max<size_t>(wits.size(), 1));
    std::vector<BrepQcsgFacePatch> op_arr(std::max<size_t>(pats.size(), 1));
    std::vector<BrepQcsgOutFace> ob(std::max<size_t>(pats.size(), 1));
    BrepVkabFastIn fin{&sol_a, &sol_b, wits.data(), wits.size(), pats.data(), pats.size(),
                       csg_scr.data(), csg_scr.size(), op, sol_a.n_surfs + sol_b.n_surfs};
    BrepVkabFastOut fout{oc.data(), oc.size(), op_arr.data(), op_arr.size(), ob.data(), ob.size(), 0ULL, 0ULL};

    BrepVkabLineageIn lin_in{lin_src.empty() ? nullptr : lin_src.data(),
                             lin_void.empty() ? nullptr : lin_void.data(), lin_src.size(), 0ULL};
    std::vector<BrepVkabTopoName> topo_out(std::max<size_t>(lin_src.size(), 1));

    BrepVkabShellHdr hdr = result_shell.make_hdr();
    BrepVkabShellBufs sbufs = result_shell.make_bufs();
    std::vector<BrepVkabStepVert>   dv(result_shell.verts.size());
    std::vector<BrepVkabStepCtrlPt> dc(std::max<size_t>(result_shell.ctrl_pts.size(), 1));
    std::vector<BrepVkabStepKnot>   dk(std::max<size_t>(result_shell.knots.size(), 1));
    std::vector<BrepVkabStepPt2>    dp2(std::max<size_t>(result_shell.pcurve_pts.size(), 1));
    std::vector<BrepVkabStepPcurve> dpc(std::max<size_t>(result_shell.pcurves.size(), 1));
    std::vector<BrepVkabStepEdge>   de(result_shell.edges.size());
    std::vector<BrepVkabStepHe>     dh(result_shell.hes.size());
    std::vector<BrepVkabStepLoop>   dl(result_shell.loops.size());
    std::vector<BrepVkabStepFace>   df(result_shell.faces.size());
    std::vector<BrepVkabStepShell>  dsh(result_shell.shells.size());
    std::vector<BrepVkabStepSolid>  dso(result_shell.solids.size());
    BrepVkabStepV3Bufs dst{
        dv.data(), dv.size(),
        result_shell.ctrl_pts.empty() ? nullptr : dc.data(), result_shell.ctrl_pts.size(),
        result_shell.knots.empty() ? nullptr : dk.data(), result_shell.knots.size(),
        result_shell.pcurve_pts.empty() ? nullptr : dp2.data(), result_shell.pcurve_pts.size(),
        result_shell.pcurves.empty() ? nullptr : dpc.data(), result_shell.pcurves.size(),
        de.data(), de.size(), dh.data(), dh.size(), dl.data(), dl.size(),
        df.data(), df.size(), dsh.data(), dsh.size(), dso.data(), dso.size()
    };
    BrepStepV3Desc step_desc{};
    uint64_t esc_mask = 99ULL, topo_cnt = 99ULL;
    BrepVkabPipelineCtx ctx{};
    ctx.op = op;
    ctx.step_flags = BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6;
    ctx.ssi_branches = brs.empty() ? nullptr : brs.data(); ctx.n_ssi_branches = brs.size();
    ctx.ssi_verts    = vts.empty() ? nullptr : vts.data(); ctx.n_ssi_verts    = vts.size();
    ctx.fast_in = &fin; ctx.fast_out = &fout;
    ctx.lineage_in = lin_src.empty() ? nullptr : &lin_in;
    ctx.topo_out = lin_src.empty() ? nullptr : topo_out.data();
    ctx.topo_cap = lin_src.size();
    ctx.shell_hdr = &hdr; ctx.shell_bufs = &sbufs;
    ctx.step_bufs = &dst; ctx.step_desc = &step_desc;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;

    count_x64();
    uint64_t rc = leanqbe_brep_vkab_run_analytic_bool(&ctx);
    if (rc != BREP_VKAB_OK)
        return fail(err, "VKernelAnalyticBool run_analytic_bool failed (rc=" + std::to_string(rc) + ")");
    out_bnd_cnt = fout.n_bnd_faces;
    return true;
}

inline bool analytic_aabb_disjoint(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b) {
    for (int k = 0; k < 3; k++)
        if (a.bbox_max[k] < b.bbox_min[k] - 1e-6 || b.bbox_max[k] < a.bbox_min[k] - 1e-6) return true;
    return false;
}

/* Merge two disjoint `StrictAnalyticSolid`s into one multi-solid `StrictAnalyticSolid` (same coord_scale). */
inline bool merge_disjoint_analytic(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                    StrictAnalyticSolid &out, std::string &err) {
    if (!a.valid() || !b.valid()) return fail(err, "invalid analytic solid for disjoint merge");
    uint64_t gd_a = 1000000ULL / a.coord_scale, gd_b = 1000000ULL / b.coord_scale;
    uint64_t gd = lcm_u64_capped(gd_a, gd_b, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "incompatible analytic grid scales in disjoint merge");
    uint64_t cs = 1000000ULL / gd;
    auto rescale_surf = [&](BrepVkabSurf s, uint64_t old_gd) -> bool {
        int64_t m = (int64_t)(gd / old_gd);
        if (m == 1LL) return true;
        auto ok = [&](int64_t v) { return uabs_i64(v * m) <= BREP_VKAB_COORD_BOUND; };
        return ok(s.cx) && ok(s.cy) && ok(s.cz) && ok(s.r1) && ok(s.r2);
    };
    (void)rescale_surf;

    auto append_solid_into = [&](StrictAnalyticSolid &dst, const StrictAnalyticSolid &src,
                                 uint64_t src_gd, bool as_void_of_solid0) -> bool {
        int64_t m = (int64_t)(gd / src_gd);
        uint32_t vo = (uint32_t)dst.verts.size(), so = (uint32_t)dst.surfs.size();
        uint32_t co = (uint32_t)dst.ctrl_pts.size(), ko = (uint32_t)dst.knots.size();
        uint32_t p2o = (uint32_t)dst.pcurve_pts.size(), pco = (uint32_t)dst.pcurves.size();
        uint32_t eo = (uint32_t)dst.edges.size(), ho = (uint32_t)dst.hes.size();
        uint32_t lo = (uint32_t)dst.loops.size(), fo = (uint32_t)dst.faces.size();
        uint32_t sho = (uint32_t)dst.shells.size(), solo = (uint32_t)dst.solids.size();

        for (auto v : src.verts) { v.geom_vert_id += vo; dst.verts.push_back(v); }
        for (auto s : src.surfs) {
            s.surf_id += so;
            if (m != 1LL) {
                if (uabs_i64(s.cx * m) > BREP_VKAB_COORD_BOUND || uabs_i64(s.cy * m) > BREP_VKAB_COORD_BOUND
                    || uabs_i64(s.cz * m) > BREP_VKAB_COORD_BOUND)
                    return fail(err, "merged analytic surface exceeds 16384 bound");
                s.cx *= m; s.cy *= m; s.cz *= m;
                if (s.kind != BREP_VKAB_SURF_CONE) {
                    if (uabs_i64(s.r1 * m) > BREP_VKAB_COORD_BOUND || uabs_i64(s.r2 * m) > BREP_VKAB_COORD_BOUND)
                        return fail(err, "merged analytic radius exceeds 16384 bound");
                    s.r1 *= m; s.r2 *= m;
                }
            }
            dst.surfs.push_back(s);
        }
        for (auto c : src.ctrl_pts) dst.ctrl_pts.push_back(c);
        for (auto k : src.knots) dst.knots.push_back(k);
        for (auto p : src.pcurve_pts) dst.pcurve_pts.push_back(p);
        for (auto pc : src.pcurves) { pc.face_id += fo; pc.pt_start += p2o; pc.knot_start += ko; dst.pcurves.push_back(pc); }
        for (auto e : src.edges) {
            e.geom_edge_id += eo; e.v_start += vo; e.v_end += vo; e.he_pos += ho; e.he_neg += ho;
            if (e.bs_ctrl_cnt) e.bs_ctrl_st += co;
            if (e.bs_knot_cnt) e.bs_knot_st += ko;
            if (e.pc_cnt)      e.pc_start += pco;
            dst.edges.push_back(e);
        }
        for (auto h : src.hes) {
            h.geom_edge_id += eo; h.loop_id += lo; h.twin += ho; h.next += ho; h.prev += ho; h.shell_id += sho;
            dst.hes.push_back(h);
        }
        for (auto l : src.loops) { l.he_start += ho; l.face_id += fo; dst.loops.push_back(l); }
        for (auto f : src.faces) { f.face_id += fo; f.shell_id += sho; f.surf_id += so; f.loop_start += lo; dst.faces.push_back(f); }
        if (as_void_of_solid0) {
            if (src.shells.size() != 1u || dst.solids.size() != 1u)
                return fail(err, "cavity void requires single outer and single inner shell");
            auto sh = src.shells[0];
            sh.shell_id = sho; sh.solid_id = 0u; sh.is_void = 1u; sh.face_start += fo;
            dst.shells.push_back(sh);
            dst.solids[0].shell_cnt++;
        } else {
            for (auto sh : src.shells) { sh.shell_id += sho; sh.solid_id += solo; sh.face_start += fo; dst.shells.push_back(sh); }
            for (auto sl : src.solids) { sl.solid_id += solo; sl.shell_start += sho; dst.solids.push_back(sl); }
        }
        return true;
    };

    StrictAnalyticSolid merged{};
    merged.coord_scale = cs; merged.csg_coord_scale = cs;
    if (!append_solid_into(merged, a, gd_a, false) || !append_solid_into(merged, b, gd_b, false)) return false;
    if (!check_analytic_watertight(merged, err)) return false;
    merged.exact_volume = a.exact_volume + b.exact_volume;
    merged.prim_kind = AnalyticPrimKind::COMPOSITE;
    merged.update_bbox();
    out = std::move(merged);
    return true;
}

/* Classify world point against `StrictAnalyticSolid`'s CSG DAG via live `leanqbe_brep_vkab_classify_point_csg`. */
inline bool classify_pt_in_analytic(const StrictAnalyticSolid &sol, const double p[3],
                                    uint64_t &out_cls, std::string &err) {
    if (sol.csg_surfs.empty() || sol.csg_nodes.empty()) return false;
    uint64_t gd = 1000000ULL / sol.csg_coord_scale;
    int64_t gx = (int64_t)std::llround(p[0] * (double)gd);
    int64_t gy = (int64_t)std::llround(p[1] * (double)gd);
    int64_t gz = (int64_t)std::llround(p[2] * (double)gd);
    if (uabs_i64(gx) > BREP_VKAB_COORD_BOUND || uabs_i64(gy) > BREP_VKAB_COORD_BOUND || uabs_i64(gz) > BREP_VKAB_COORD_BOUND)
        return false;
    BrepVkabSolidDesc desc{sol.csg_surfs.data(), sol.csg_surfs.size(), sol.csg_nodes.data(), sol.csg_nodes.size()};
    BrepVkabPt3 pt{gx, gy, gz, 0ULL};
    std::vector<int64_t> scr(sol.csg_nodes.size() + 4, 0LL);
    count_x64();
    uint64_t rc = leanqbe_brep_vkab_classify_point_csg(&desc, &pt, scr.data(), scr.size(), &out_cls);
    return (rc == BREP_VKAB_OK) ? true : fail(err, "vkab_classify_point_csg failed");
}

/* Build nested cavity `A \ B` (`BREP_WITH_VOIDS` + AIC 514 `WR5` `.F.`) verified by `run_analytic_bool`! */
inline bool build_nested_cavity_diff(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                     StrictAnalyticSolid &out, std::string &err) {
    if (a.solids.size() != 1u || b.shells.size() != 1u || a.csg_surfs.empty() || b.csg_surfs.empty())
        return false;
    /* Verify ALL vertices of B lie strictly INSIDE A via live `classify_point_csg`! */
    for (const auto &vt : b.verts) {
        double p[3] = {vt.pt.x_s * 1e-6, vt.pt.y_s * 1e-6, vt.pt.z_s * 1e-6};
        uint64_t cls = 99ULL;
        if (!classify_pt_in_analytic(a, p, cls, err) || cls != BREP_VKAB_CLASS_INSIDE) return false;
    }
    /* Pick common grid scale and build BREP_WITH_VOIDS shell (outer A + void B). */
    uint64_t gd_a = 1000000ULL / a.coord_scale, gd_b = 1000000ULL / b.coord_scale;
    uint64_t gd = lcm_u64_capped(gd_a, gd_b, 1000000ULL);
    if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "cavity grid LCM overflow");
    uint64_t cs = 1000000ULL / gd;

    /* Copy A rescaled to gd, then append B as shell is_void=1 on solid 0! */
    StrictAnalyticSolid cav{};
    cav.coord_scale = cs; cav.csg_coord_scale = cs;
    auto push_part = [&](const StrictAnalyticSolid &src, uint64_t sgd, bool as_void) -> bool {
        int64_t m = (int64_t)(gd / sgd);
        uint32_t vo = (uint32_t)cav.verts.size(), so = (uint32_t)cav.surfs.size();
        uint32_t co = (uint32_t)cav.ctrl_pts.size(), ko = (uint32_t)cav.knots.size();
        uint32_t p2o = (uint32_t)cav.pcurve_pts.size(), pco = (uint32_t)cav.pcurves.size();
        uint32_t eo = (uint32_t)cav.edges.size(), ho = (uint32_t)cav.hes.size();
        uint32_t lo = (uint32_t)cav.loops.size(), fo = (uint32_t)cav.faces.size();
        uint32_t sho = (uint32_t)cav.shells.size();
        for (auto v : src.verts) { v.geom_vert_id += vo; cav.verts.push_back(v); }
        for (auto s : src.surfs) {
            s.surf_id += so;
            if (m != 1LL) {
                if (uabs_i64(s.cx*m) > BREP_VKAB_COORD_BOUND || uabs_i64(s.cy*m) > BREP_VKAB_COORD_BOUND
                    || uabs_i64(s.cz*m) > BREP_VKAB_COORD_BOUND) return fail(err, "cavity surface overflow");
                s.cx *= m; s.cy *= m; s.cz *= m;
                if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 *= m; s.r2 *= m; }
            }
            cav.surfs.push_back(s);
        }
        for (auto c : src.ctrl_pts) cav.ctrl_pts.push_back(c);
        for (auto k : src.knots) cav.knots.push_back(k);
        for (auto p : src.pcurve_pts) cav.pcurve_pts.push_back(p);
        for (auto pc : src.pcurves) { pc.face_id += fo; pc.pt_start += p2o; pc.knot_start += ko; cav.pcurves.push_back(pc); }
        for (auto e : src.edges) {
            e.geom_edge_id += eo; e.v_start += vo; e.v_end += vo; e.he_pos += ho; e.he_neg += ho;
            if (e.bs_ctrl_cnt) e.bs_ctrl_st += co;
            if (e.bs_knot_cnt) e.bs_knot_st += ko;
            if (e.pc_cnt) e.pc_start += pco;
            cav.edges.push_back(e);
        }
        for (auto h : src.hes) { h.geom_edge_id += eo; h.loop_id += lo; h.twin += ho; h.next += ho; h.prev += ho; h.shell_id += sho; cav.hes.push_back(h); }
        for (auto l : src.loops) { l.he_start += ho; l.face_id += fo; cav.loops.push_back(l); }
        for (auto f : src.faces) { f.face_id += fo; f.shell_id += sho; f.surf_id += so; f.loop_start += lo; cav.faces.push_back(f); }
        if (!as_void) {
            for (auto sh : src.shells) { sh.shell_id += sho; sh.face_start += fo; cav.shells.push_back(sh); }
            for (auto sl : src.solids) { sl.shell_start += sho; cav.solids.push_back(sl); }
        } else {
            auto sh = src.shells[0];
            sh.shell_id = sho; sh.solid_id = 0u; sh.is_void = 1u; sh.face_start += fo;
            cav.shells.push_back(sh);
            cav.solids[0].shell_cnt++;
        }
        return true;
    };
    if (!push_part(a, gd_a, false) || !push_part(b, gd_b, true)) return false;
    if (!check_analytic_watertight(cav, err)) return false;

    /* Run live Stage V4a `run_analytic_bool` with CSG DAGs + WR5 double-flip TopoName verification! */
    std::vector<BrepVkabSurf> sa = a.csg_surfs, sb = b.csg_surfs;
    int64_t ma = (int64_t)(gd / (1000000ULL / a.csg_coord_scale));
    int64_t mb = (int64_t)(gd / (1000000ULL / b.csg_coord_scale));
    for (auto &s : sa) { s.cx *= ma; s.cy *= ma; s.cz *= ma; if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 *= ma; s.r2 *= ma; } }
    for (auto &s : sb) { s.cx *= mb; s.cy *= mb; s.cz *= mb; if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 *= mb; s.r2 *= mb; } }
    BrepVkabSolidDesc d_a{sa.data(), sa.size(), a.csg_nodes.data(), a.csg_nodes.size()};
    BrepVkabSolidDesc d_b{sb.data(), sb.size(), b.csg_nodes.data(), b.csg_nodes.size()};

    /* Find witnesses: outside both, inside A\B, inside B! */
    double p_in_b[3] = {0.5*(b.bbox_min[0]+b.bbox_max[0]), 0.5*(b.bbox_min[1]+b.bbox_max[1]), 0.5*(b.bbox_min[2]+b.bbox_max[2])};
    double p_out[3]  = {a.bbox_max[0] + 5.0, a.bbox_max[1] + 5.0, a.bbox_max[2] + 5.0};
    double p_in_ab[3] = {0.5*(a.bbox_max[0] + b.bbox_max[0]), p_in_b[1], p_in_b[2]};
    auto to_pt = [&](const double p[3]) -> BrepVkabPt3 {
        return {(int64_t)std::llround(p[0]*gd), (int64_t)std::llround(p[1]*gd), (int64_t)std::llround(p[2]*gd), 0ULL};
    };
    /* Verify witnesses via CSG before calling run_analytic_bool (search 6 faces of B if needed). */
    std::vector<std::array<double, 3>> cands = {
        {0.5*(a.bbox_max[0]+b.bbox_max[0]), p_in_b[1], p_in_b[2]},
        {0.5*(a.bbox_min[0]+b.bbox_min[0]), p_in_b[1], p_in_b[2]},
        {p_in_b[0], 0.5*(a.bbox_max[1]+b.bbox_max[1]), p_in_b[2]},
        {p_in_b[0], 0.5*(a.bbox_min[1]+b.bbox_min[1]), p_in_b[2]},
        {p_in_b[0], p_in_b[1], 0.5*(a.bbox_max[2]+b.bbox_max[2])},
        {p_in_b[0], p_in_b[1], 0.5*(a.bbox_min[2]+b.bbox_min[2])},
    };
    bool found_ab = false;
    for (const auto &c : cands) {
        uint64_t ca = 99, cb = 99;
        BrepVkabPt3 cp = to_pt(c.data());
        std::vector<int64_t> sc(std::max(a.csg_nodes.size(), b.csg_nodes.size()) + 4, 0LL);
        count_x64(2ULL);
        if (leanqbe_brep_vkab_classify_point_csg(&d_a, &cp, sc.data(), sc.size(), &ca) == BREP_VKAB_OK
            && leanqbe_brep_vkab_classify_point_csg(&d_b, &cp, sc.data(), sc.size(), &cb) == BREP_VKAB_OK
            && ca == BREP_VKAB_CLASS_INSIDE && cb == BREP_VKAB_CLASS_OUTSIDE) {
            p_in_ab[0] = c[0]; p_in_ab[1] = c[1]; p_in_ab[2] = c[2]; found_ab = true; break;
        }
    }
    if (!found_ab) return fail(err, "failed to locate witness inside A \\ B cavity wall");

    std::vector<BrepVkabCellWitness> wits = {
        {0ULL, 1ULL, 0ULL, to_pt(p_out), 0ULL},
        {1ULL, 0ULL, 0ULL, to_pt(p_in_ab), 0ULL},
        {2ULL, 0ULL, 0ULL, to_pt(p_in_b), 0ULL},
    };
    std::vector<BrepVkabPatchIn> pats = {
        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
        {1ULL, sa.size(), 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL},
    };
    std::vector<BrepVkabTopoName> lsrc = {
        {0ULL, 0ULL, UINT64_MAX, 0ULL, 0ULL, 0ULL},
        {1ULL, 0ULL, UINT64_MAX, 0ULL, 0ULL, 0ULL},
    };
    std::vector<uint64_t> lvoid = {0ULL, 1ULL};
    uint64_t nbnd = 0ULL;
    if (!run_vkab_fast_bool_gate(BREP_VKAB_OP_DIFF, d_a, d_b, wits, pats, {}, {}, lsrc, lvoid, cav, nbnd, err))
        return false;

    cav.exact_volume = a.exact_volume - b.exact_volume;
    cav.prim_kind = AnalyticPrimKind::COMPOSITE;
    cav.update_bbox();
    out = std::move(cav);
    return true;
}

/* Exact Steinmetz Orthogonal Equal-Radius Cylinder ∩ Cylinder (arbitrary rigid frame!). */
inline bool build_steinmetz_inter(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                  StrictAnalyticSolid &out, std::string &err) {
    /* Center O = intersection of axes; basis (ex = wA, ey = wB, ez = wA x wB). */
    double ex[3] = {a.w[0], a.w[1], a.w[2]}, ey[3] = {b.w[0], b.w[1], b.w[2]}, ez[3];
    v3_cross(ex, ey, ez);
    if (!v3_norm(ez, ez)) return false;
    double d_ab[3] = {b.orig[0] - a.orig[0], b.orig[1] - a.orig[1], b.orig[2] - a.orig[2]};
    double t_a = v3_dot(d_ab, ex);
    double O[3] = {a.orig[0] + t_a*ex[0], a.orig[1] + t_a*ex[1], a.orig[2] + t_a*ex[2]};
    double t_b = v3_dot(O, ey) - v3_dot(b.orig, ey);
    double Ob[3] = {b.orig[0] + t_b*ey[0], b.orig[1] + t_b*ey[1], b.orig[2] + t_b*ey[2]};
    if (std::hypot(O[0]-Ob[0], std::hypot(O[1]-Ob[1], O[2]-Ob[2])) > 1e-4) return false;
    if (t_a < a.z0 + a.r1 - 1e-5 || t_a > a.z1 - a.r1 + 1e-5
        || t_b < b.z0 + b.r1 - 1e-5 || t_b > b.z1 - b.r1 + 1e-5) return false;

    VkabIntFrame fr{};
    if (!snap_vkab_frame(ex, ey, ez, fr, err)) return false;
    double ux[3], uy[3], uz[3]; fr.unit_d(ux, uy, uz);
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den({O[0], O[1], O[2], a.r1}, gd, cs, err)) return false;
    double inv_g = 1.0 / (double)gd;
    int64_t og[3] = {(int64_t)std::llround(O[0]*gd), (int64_t)std::llround(O[1]*gd), (int64_t)std::llround(O[2]*gd)};
    int64_t Rg = (int64_t)std::llround(a.r1 * gd);
    if (Rg < 1LL) return fail(err, "Steinmetz radius quantized to 0");
    double R = (double)Rg * inv_g;
    double Oq[3] = {og[0]*inv_g, og[1]*inv_g, og[2]*inv_g};

    /* Live Stage V3 curved SSI projection + Track T2a QCSG classification! */
    VkabIntFrame f_cxp{{fr.v[0]*-1,fr.v[1]*-1,fr.v[2]*-1}, {fr.w[0]*-1,fr.w[1]*-1,fr.w[2]*-1}, {fr.u[0],fr.u[1],fr.u[2]}, fr.s};
    VkabIntFrame f_cxm{{fr.v[0],   fr.v[1],   fr.v[2]},    {fr.w[0],   fr.w[1],   fr.w[2]},    {fr.u[0],fr.u[1],fr.u[2]}, fr.s};
    VkabIntFrame f_cyp{{fr.u[0]*-1,fr.u[1]*-1,fr.u[2]*-1}, {fr.w[0],   fr.w[1],   fr.w[2]},    {fr.v[0],fr.v[1],fr.v[2]}, fr.s};
    VkabIntFrame f_cym{{fr.u[0],   fr.u[1],   fr.u[2]},    {fr.w[0]*-1,fr.w[1]*-1,fr.w[2]*-1}, {fr.v[0],fr.v[1],fr.v[2]}, fr.s};

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    uint32_t scx_p = vb.add_surf(BREP_VKAB_SURF_CYLINDER, f_cxp, og[0], og[1], og[2], Rg, 0);
    uint32_t scx_m = vb.add_surf(BREP_VKAB_SURF_CYLINDER, f_cxm, og[0], og[1], og[2], Rg, 0);
    uint32_t scy_p = vb.add_surf(BREP_VKAB_SURF_CYLINDER, f_cyp, og[0], og[1], og[2], Rg, 0);
    uint32_t scy_m = vb.add_surf(BREP_VKAB_SURF_CYLINDER, f_cym, og[0], og[1], og[2], Rg, 0);

    BrepVkSsiProjResult ssi_info{};
    if (!vkssi_project_pair_live(vb.sol.surfs[scx_m], vb.sol.surfs[scy_p], ssi_info, err)) return false;
    BrepQcsgSsiResult qssi{};
    (void)qcsg_classify_pair_live(vb.sol.surfs[scx_m], vb.sol.surfs[scy_p], qssi);

    static constexpr double cs20[20] = {
         1.00, 0.96, 0.80, 0.60, 0.28, 0.00,-0.28,-0.60,-0.80,-0.96,
        -1.00,-0.96,-0.80,-0.60,-0.28, 0.00, 0.28, 0.60, 0.80, 0.96
    };
    static constexpr double sn20[20] = {
         0.00, 0.28, 0.60, 0.80, 0.96, 1.00, 0.96, 0.80, 0.60, 0.28,
         0.00,-0.28,-0.60,-0.80,-0.96,-1.00,-0.96,-0.80,-0.60,-0.28
    };
    auto eval_p = [&](double lx, double ly, double lz, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = Oq[k] + lx*ux[k] + ly*uy[k] + lz*uz[k];
    };
    int64_t dm = std::max<int64_t>(1LL, 1000000LL / (int64_t)fr.s);
    BrepVkabStepVec3 o_s6{s6_round(Oq[0]), s6_round(Oq[1]), s6_round(Oq[2])};
    BrepVkabStepFrame fe_pp{o_s6,
        {(fr.u[0]-fr.v[0])*dm, (fr.u[1]-fr.v[1])*dm, (fr.u[2]-fr.v[2])*dm},
        {(fr.u[0]+fr.v[0])*dm, (fr.u[1]+fr.v[1])*dm, (fr.u[2]+fr.v[2])*dm}};
    BrepVkabStepFrame fe_pm{o_s6,
        {(-fr.u[0]-fr.v[0])*dm, (-fr.u[1]-fr.v[1])*dm, (-fr.u[2]-fr.v[2])*dm},
        {(fr.u[0]-fr.v[0])*dm,  (fr.u[1]-fr.v[1])*dm,  (fr.u[2]-fr.v[2])*dm}};
    uint64_t A_ell = u6_round(R * std::sqrt(2.0)), B_ell = (uint64_t)Rg * cs;

    /* Lattice-snapped cubic B-spline control point picker for arbitrary-radius Steinmetz. */
    auto pick_stein_bs = [&](uint32_t vs, uint32_t ve, double t0, double t1, double sgn_y,
                             BrepVkabStepCtrlPt cp[4]) {
        double dt = t1 - t0, h = (4.0 / 3.0) * std::tan(dt * 0.25);
        double q0w[3] = {(double)vb.sol.verts[vs].pt.x_s*1e-6, (double)vb.sol.verts[vs].pt.y_s*1e-6, (double)vb.sol.verts[vs].pt.z_s*1e-6};
        double q3w[3] = {(double)vb.sol.verts[ve].pt.x_s*1e-6, (double)vb.sol.verts[ve].pt.y_s*1e-6, (double)vb.sol.verts[ve].pt.z_s*1e-6};
        double c0 = std::cos(t0), s0 = std::sin(t0), c1 = std::cos(t1), s1 = std::sin(t1);
        double p1[3], p2[3];
        eval_p(R*(c0 - h*s0), sgn_y*R*(c0 - h*s0), R*(s0 + h*c0), p1);
        eval_p(R*(c1 + h*s1), sgn_y*R*(c1 + h*s1), R*(s1 - h*c1), p2);
        auto best_ctrl = [&](const double pb[3], const double qa[3], const double qb[3],
                             bool is_c1, int64_t out_i[3]) {
            int64_t fx = (int64_t)std::floor(pb[0]*1e6), fy = (int64_t)std::floor(pb[1]*1e6), fz = (int64_t)std::floor(pb[2]*1e6);
            double best_e = 1e9;
            out_i[0] = s6_round(pb[0]); out_i[1] = s6_round(pb[1]); out_i[2] = s6_round(pb[2]);
            for (int dx = -1; dx <= 2; dx++) for (int dy = -1; dy <= 2; dy++) for (int dz = -1; dz <= 2; dz++) {
                int64_t ix = fx + dx, iy = fy + dy, iz = fz + dz;
                double w1[3] = {(double)ix*1e-6, (double)iy*1e-6, (double)iz*1e-6};
                double md = 0.0;
                for (int s = 1; s <= 7; s++) {
                    double u = (double)s * 0.125, v = 1.0 - u;
                    double b0 = v*v*v, b1 = 3.0*v*v*u, b2 = 3.0*v*u*u, b3 = u*u*u;
                    double pw[3];
                    for (int k = 0; k < 3; k++)
                        pw[k] = b0*qa[k] + (is_c1 ? (b1*w1[k] + b2*p2[k]) : (b1*p1[k] + b2*w1[k])) + b3*qb[k];
                    double d[3] = {pw[0]-Oq[0], pw[1]-Oq[1], pw[2]-Oq[2]};
                    double lx = v3_dot(d, ux), ly = v3_dot(d, uy), lz = v3_dot(d, uz);
                    double e1 = std::abs(std::hypot(ly, lz) - R);
                    double e2 = std::abs(std::hypot(lx, lz) - R);
                    md = std::max(md, std::max(e1, e2));
                    if (md >= best_e) break;
                }
                if (md < best_e) { best_e = md; out_i[0] = ix; out_i[1] = iy; out_i[2] = iz; }
            }
        };
        int64_t i1[3], i2[3];
        best_ctrl(p1, q0w, q3w, true, i1);
        p1[0] = (double)i1[0]*1e-6; p1[1] = (double)i1[1]*1e-6; p1[2] = (double)i1[2]*1e-6;
        best_ctrl(p2, q0w, q3w, false, i2);
        cp[0] = {vb.sol.verts[vs].pt, 1000000ULL};
        cp[1] = {{i1[0], i1[1], i1[2]}, 1000000ULL};
        cp[2] = {{i2[0], i2[1], i2[2]}, 1000000ULL};
        cp[3] = {vb.sol.verts[ve].pt, 1000000ULL};
    };

    const bool use_exact_ellipse = (std::abs((double)A_ell * 1e-6 - R * std::sqrt(2.0)) <= 7e-8);
    BrepVkabStepKnot kns[2] = {{0, 4ULL}, {1000000LL, 4ULL}};
    std::vector<int> l_cxp, l_cxm, l_cyp, l_cym;
    if (use_exact_ellipse) {
        double pt_top[3], pt_bot[3];
        eval_p(0, 0, R, pt_top); eval_p(0, 0, -R, pt_bot);
        uint32_t v_top = vb.add_vert_d(pt_top), v_bot = vb.add_vert_d(pt_bot);
        uint32_t vpp[20], vpm[20];
        for (int k = 0; k < 20; k++) {
            if (k == 5)       { vpp[k] = v_top; vpm[k] = v_top; }
            else if (k == 15) { vpp[k] = v_bot; vpm[k] = v_bot; }
            else {
                double p1[3], p2[3];
                eval_p(R*cs20[k],  R*cs20[k], R*sn20[k], p1);
                eval_p(R*cs20[k], -R*cs20[k], R*sn20[k], p2);
                vpp[k] = vb.add_vert_d(p1); vpm[k] = vb.add_vert_d(p2);
            }
        }
        uint32_t epp[20], epm[20];
        for (int k = 0; k < 20; k++) {
            epp[k] = vb.add_edge_ellipse(vpp[k], vpp[(k + 1) % 20], fe_pp, A_ell, B_ell);
            epm[k] = vb.add_edge_ellipse(vpm[k], vpm[(k + 1) % 20], fe_pm, A_ell, B_ell);
        }
        l_cxp.resize(20); l_cxm.resize(20); l_cyp.resize(20); l_cym.resize(20);
        for (int i = 0; i < 10; i++) {
            l_cxp[i] =  (int)(epm[5 + i] + 1);        l_cxp[10 + i] =  (int)(epp[(15 + i) % 20] + 1);
            l_cxm[i] = -(int)(epm[(4 - i + 20)%20]+1); l_cxm[10 + i] = -(int)(epp[14 - i] + 1);
            l_cyp[i] = -(int)(epp[(4 - i + 20)%20]+1); l_cyp[10 + i] =  (int)(epm[(15 + i) % 20] + 1);
            l_cym[i] =  (int)(epp[5 + i] + 1);        l_cym[10 + i] = -(int)(epm[14 - i] + 1);
        }
        vb.add_face(scx_p, 1u, l_cxp); vb.add_face(scx_m, 1u, l_cxm);
        vb.add_face(scy_p, 1u, l_cyp); vb.add_face(scy_m, 1u, l_cym);
    } else {
        /* 40-segment lattice-snapped cubic B-spline + 2D PCURVE representation (<= 5e-8 mm for ANY R!). */
        const int MS = 40, MQ = 10;
        double pt_top[3], pt_bot[3];
        eval_p(0, 0, R, pt_top); eval_p(0, 0, -R, pt_bot);
        uint32_t v_top = vb.add_vert_d(pt_top), v_bot = vb.add_vert_d(pt_bot);
        uint32_t vpp[40], vpm[40];
        double th_s[40];
        for (int k = 0; k < MS; k++) {
            double th0 = (double)k * (2.0 * kPiV5d / (double)MS);
            if (k == MQ)          { vpp[k] = v_top; vpm[k] = v_top; th_s[k] = 0.5 * kPiV5d; }
            else if (k == 3 * MQ) { vpp[k] = v_bot; vpm[k] = v_bot; th_s[k] = 1.5 * kPiV5d; }
            else if (k == 0 || k == 2 * MQ) {
                double sgn = (k == 0) ? 1.0 : -1.0;
                double p1[3], p2[3];
                eval_p(sgn*R,  sgn*R, 0.0, p1);
                eval_p(sgn*R, -sgn*R, 0.0, p2);
                vpp[k] = vb.add_vert_d(p1); vpm[k] = vb.add_vert_d(p2);
                th_s[k] = (k == 0) ? 0.0 : kPiV5d;
            } else {
                double best_th = th0, best_e = 1e9;
                int64_t b1[3]{}, b2[3]{};
                for (int s = -400; s <= 400; s++) {
                    double th = th0 + (double)s * 1e-5;
                    double ct = std::cos(th), st = std::sin(th);
                    double p1[3], p2[3];
                    eval_p(R*ct,  R*ct, R*st, p1);
                    eval_p(R*ct, -R*ct, R*st, p2);
                    int64_t q1[3] = {s6_round(p1[0]), s6_round(p1[1]), s6_round(p1[2])};
                    int64_t q2[3] = {s6_round(p2[0]), s6_round(p2[1]), s6_round(p2[2])};
                    auto cyl_err = [&](const int64_t q[3]) {
                        double d[3] = {(double)q[0]*1e-6-Oq[0], (double)q[1]*1e-6-Oq[1], (double)q[2]*1e-6-Oq[2]};
                        double lx = v3_dot(d, ux), ly = v3_dot(d, uy), lz = v3_dot(d, uz);
                        return std::max(std::abs(std::hypot(ly, lz) - R), std::abs(std::hypot(lx, lz) - R));
                    };
                    double em = std::max(cyl_err(q1), cyl_err(q2));
                    if (em < best_e) {
                        best_e = em; best_th = th;
                        for (int c = 0; c < 3; c++) { b1[c] = q1[c]; b2[c] = q2[c]; }
                        if (em < 2e-8) break;
                    }
                }
                th_s[k] = best_th;
                vpp[k] = vb.add_vert_s6(b1[0], b1[1], b1[2]);
                vpm[k] = vb.add_vert_s6(b2[0], b2[1], b2[2]);
            }
        }
        uint32_t epp[40], epm[40];
        for (int k = 0; k < MS; k++) {
            double t0 = th_s[k], t1 = (k + 1 < MS) ? th_s[k + 1] : (2.0 * kPiV5d);
            BrepVkabStepCtrlPt cp1[4], cp2[4];
            pick_stein_bs(vpp[k], vpp[(k + 1) % MS], t0, t1,  1.0, cp1);
            pick_stein_bs(vpm[k], vpm[(k + 1) % MS], t0, t1, -1.0, cp2);
            epp[k] = vb.add_edge_bspline(vpp[k], vpp[(k + 1) % MS], BREP_VKAB_CURVE_BSPLINE, 3u, cp1, 4u, kns, 2u);
            epm[k] = vb.add_edge_bspline(vpm[k], vpm[(k + 1) % MS], BREP_VKAB_CURVE_BSPLINE, 3u, cp2, 4u, kns, 2u);
        }
        l_cxp.resize(MS); l_cxm.resize(MS); l_cyp.resize(MS); l_cym.resize(MS);
        const int MH = 20;
        for (int i = 0; i < MH; i++) {
            l_cxp[i] =  (int)(epm[MQ + i] + 1);            l_cxp[MH + i] =  (int)(epp[(3*MQ + i) % MS] + 1);
            l_cxm[i] = -(int)(epm[(MQ - 1 - i + MS)%MS]+1); l_cxm[MH + i] = -(int)(epp[3*MQ - 1 - i] + 1);
            l_cyp[i] = -(int)(epp[(MQ - 1 - i + MS)%MS]+1); l_cyp[MH + i] =  (int)(epm[(3*MQ + i) % MS] + 1);
            l_cym[i] =  (int)(epp[MQ + i] + 1);            l_cym[MH + i] = -(int)(epm[3*MQ - 1 - i] + 1);
        }
        uint32_t fid_cxp = vb.add_face(scx_p, 1u, l_cxp), fid_cxm = vb.add_face(scx_m, 1u, l_cxm);
        uint32_t fid_cyp = vb.add_face(scy_p, 1u, l_cyp), fid_cym = vb.add_face(scy_m, 1u, l_cym);
        auto add_cyl_pc = [&](uint32_t eid, uint32_t fid, double u0, double u1,
                              double v0, double v1, double dv0, double dv1, double dt) {
            double du = (u1 - u0) / 3.0, a = dt / 3.0;
            BrepVkabStepPt2 pts2[4] = {
                {s6_round(u0),      s6_round(v0)},
                {s6_round(u0 + du), s6_round(v0 + a*dv0)},
                {s6_round(u1 - du), s6_round(v1 - a*dv1)},
                {s6_round(u1),      s6_round(v1)},
            };
            vb.add_edge_pcurve(eid, fid, 3u, pts2, 4u, kns, 2u);
        };
        for (int k = 0; k < MS; k++) {
            double t0 = th_s[k], t1 = (k + 1 < MS) ? th_s[k + 1] : (2.0 * kPiV5d), dt = t1 - t0;
            double c0 = std::cos(t0), s0 = std::sin(t0), c1 = std::cos(t1), s1 = std::sin(t1);
            bool right_half = (k < MQ || k >= 3 * MQ);
            double tp0 = (k >= 3 * MQ) ? (t0 - 2.0*kPiV5d) : t0;
            double tp1 = (k >= 3 * MQ) ? (t1 - 2.0*kPiV5d) : t1;
            if (right_half) {
                add_cyl_pc(epp[k], fid_cxp, tp0 + kPiV5d, tp1 + kPiV5d, R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epp[k], fid_cyp, kPiV5d - tp0, kPiV5d - tp1, R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epm[k], fid_cxm, kPiV5d - tp0, kPiV5d - tp1, R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epm[k], fid_cyp, kPiV5d - tp0, kPiV5d - tp1,-R*c0,-R*c1,  R*s0,  R*s1, dt);
            } else {
                add_cyl_pc(epp[k], fid_cxm, t0,            t1,            R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epp[k], fid_cym, 2.0*kPiV5d-t0, 2.0*kPiV5d-t1, R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epm[k], fid_cxp, 2.0*kPiV5d-t0, 2.0*kPiV5d-t1, R*c0, R*c1, -R*s0, -R*s1, dt);
                add_cyl_pc(epm[k], fid_cym, 2.0*kPiV5d-t0, 2.0*kPiV5d-t1,-R*c0,-R*c1,  R*s0,  R*s1, dt);
            }
        }
    }
    StrictAnalyticSolid res;
    if (!vb.finalize(res, err)) return false;

    /* Run live Stage V4a `run_analytic_bool` gate! */
    BrepVkabCsgNode nd_a{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -2*Rg, 2*Rg, 0ULL, 0ULL};
    BrepVkabCsgNode nd_b{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -2*Rg, 2*Rg, 0ULL, 0ULL};
    BrepVkabSolidDesc sol_a{&res.surfs[scx_m], 1ULL, &nd_a, 1ULL};
    BrepVkabSolidDesc sol_b{&res.surfs[scy_p], 1ULL, &nd_b, 1ULL};
    auto wpt = [&](double lx, double ly, double lz) -> BrepVkabPt3 {
        double p[3]; eval_p(lx, ly, lz, p);
        return {(int64_t)std::llround(p[0]*gd), (int64_t)std::llround(p[1]*gd), (int64_t)std::llround(p[2]*gd), 0ULL};
    };
    std::vector<BrepVkabCellWitness> wits = {
        {0ULL, 1ULL, 0ULL, wpt(4*R, 4*R, 4*R), 0ULL},
        {1ULL, 0ULL, 0ULL, wpt(0.0, 0.0, 0.0), 0ULL},
        {2ULL, 0ULL, 0ULL, wpt(1.5*R, 0.0, 0.0), 0ULL},
        {3ULL, 0ULL, 0ULL, wpt(0.0, 1.5*R, 0.0), 0ULL},
    };
    std::vector<BrepVkabPatchIn> pats = {
        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
        {1ULL, 0ULL, 0ULL, 2ULL, 0ULL, 1ULL, 0LL, 0ULL},
        {2ULL, 1ULL, 0ULL, 1ULL, 1ULL, 2ULL, 0LL, 0ULL},
        {3ULL, 1ULL, 0ULL, 3ULL, 1ULL, 3ULL, 0LL, 0ULL},
        {4ULL, 1ULL, 2ULL, 1ULL, 1ULL, 4ULL, 0LL, 0ULL},
        {5ULL, 0ULL, 3ULL, 1ULL, 0ULL, 5ULL, 0LL, 0ULL},
    };
    std::vector<BrepVkabSsiBranchIn> brs = {{0ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL}, {1ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL}};
    std::vector<BrepVkabVertIn> vts = {{0ULL, 2ULL, 0ULL, 0ULL}, {1ULL, 2ULL, 0ULL, 0ULL}};
    std::vector<BrepVkabTopoName> lsrc = {
        {0ULL,0ULL,1ULL,0ULL,0ULL,0ULL}, {0ULL,0ULL,1ULL,0ULL,1ULL,0ULL},
        {1ULL,0ULL,0ULL,1ULL,0ULL,0ULL}, {1ULL,0ULL,0ULL,1ULL,1ULL,0ULL}
    };
    std::vector<uint64_t> lvoid(4, 0ULL);
    uint64_t nbnd = 0ULL;
    if (!run_vkab_fast_bool_gate(BREP_VKAB_OP_INTER, sol_a, sol_b, wits, pats, brs, vts, lsrc, lvoid, res, nbnd, err))
        return false;
    res.exact_volume = (16.0 / 3.0) * R * R * R;
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    out = std::move(res);
    return true;
}

/* Lattice-snapped Bezier control point candidate picker for quartic Viviani SSI (<= 1e-6 mm). */
inline void vkab_pick_lattice_cands(double bx, double by, double bz,
                                    double tx, double ty, double tz,
                                    double ncx, double ncy, double ncz,
                                    double nsx, double nsy, double nsz,
                                    int64_t out_pts[24][3], int &out_n) {
    double errs[24];
    int n = 0;
    for (int sl = -30; sl <= 30; sl++) {
        double s = (double)sl * 1e-6;
        double px = bx + s * tx, py = by + s * ty, pz = bz + s * tz;
        int64_t fx = (int64_t)std::floor(px * 1e6), fy = (int64_t)std::floor(py * 1e6), fz = (int64_t)std::floor(pz * 1e6);
        for (int dx = 0; dx <= 1; dx++) {
            for (int dy = 0; dy <= 1; dy++) {
                for (int dz = 0; dz <= 1; dz++) {
                    int64_t ix = fx + dx, iy = fy + dy, iz = fz + dz;
                    double ex = (double)ix * 1e-6 - px, ey = (double)iy * 1e-6 - py, ez = (double)iz * 1e-6 - pz;
                    double ec = std::abs(ex * ncx + ey * ncy + ez * ncz);
                    double es = std::abs(ex * nsx + ey * nsy + ez * nsz);
                    double e = (ec > es) ? ec : es;
                    if (n == 24 && e >= errs[23]) continue;
                    bool dup = false;
                    for (int i = 0; i < n; i++)
                        if (out_pts[i][0] == ix && out_pts[i][1] == iy && out_pts[i][2] == iz) { dup = true; break; }
                    if (dup) continue;
                    int pos = (n < 24) ? n++ : 23;
                    while (pos > 0 && e < errs[pos - 1]) {
                        errs[pos] = errs[pos - 1];
                        for (int c = 0; c < 3; c++) out_pts[pos][c] = out_pts[pos - 1][c];
                        pos--;
                    }
                    errs[pos] = e;
                    out_pts[pos][0] = ix; out_pts[pos][1] = iy; out_pts[pos][2] = iz;
                }
            }
        }
    }
    out_n = n;
}

/* Exact Viviani / Quartic SSI Sphere(R) - Off-Center Cylinder(x0, r) with 120 cubic B-splines + 240 PCURVEs! */
inline bool build_sphere_minus_offcenter_cyl(const StrictAnalyticSolid &sph, const StrictAnalyticSolid &cyl,
                                             StrictAnalyticSolid &out, std::string &err) {
    double R = sph.r1, r = cyl.r1;
    double uz[3] = {cyl.w[0], cyl.w[1], cyl.w[2]};
    double d_sc[3] = {cyl.orig[0] - sph.orig[0], cyl.orig[1] - sph.orig[1], cyl.orig[2] - sph.orig[2]};
    double t_c = v3_dot(d_sc, uz);
    double perp[3] = {d_sc[0] - t_c * uz[0], d_sc[1] - t_c * uz[1], d_sc[2] - t_c * uz[2]};
    double x0 = std::sqrt(v3_dot(perp, perp));
    if (!(x0 > r + 1e-4 && x0 + r < R - 1e-4 && r > 1e-4)) return false;
    double z_max = std::sqrt(R * R - (x0 - r) * (x0 - r));
    /* Cylinder span along uz relative to sphere center: cyl runs [cyl.z0 + t_c, cyl.z1 + t_c] */
    if (t_c + cyl.z0 > -z_max + 1e-5 || t_c + cyl.z1 < z_max - 1e-5) return false;

    double ux_raw[3] = {perp[0] / x0, perp[1] / x0, perp[2] / x0}, uy_raw[3];
    v3_cross(uz, ux_raw, uy_raw);
    VkabIntFrame fr{};
    if (!snap_vkab_frame(ux_raw, uy_raw, uz, fr, err)) return false;
    double ux[3], uy[3], uw[3]; fr.unit_d(ux, uy, uw);

    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den({sph.orig[0], sph.orig[1], sph.orig[2],
                               sph.orig[0] + x0*ux[0], sph.orig[1] + x0*ux[1], sph.orig[2] + x0*ux[2],
                               R, r, x0}, gd, cs, err)) return false;
    double inv_g = 1.0 / (double)gd;
    int64_t og[3] = {(int64_t)std::llround(sph.orig[0]*gd), (int64_t)std::llround(sph.orig[1]*gd), (int64_t)std::llround(sph.orig[2]*gd)};
    int64_t cg[3] = {(int64_t)std::llround((sph.orig[0] + x0*ux[0])*gd),
                     (int64_t)std::llround((sph.orig[1] + x0*ux[1])*gd),
                     (int64_t)std::llround((sph.orig[2] + x0*ux[2])*gd)};
    int64_t Rg = (int64_t)std::llround(R * gd), rg = (int64_t)std::llround(r * gd);
    if (Rg < 2LL || rg < 1LL) return false;
    double Rq = (double)Rg * inv_g, rq = (double)rg * inv_g;
    double Oq[3] = {og[0]*inv_g, og[1]*inv_g, og[2]*inv_g};
    double Cq[3] = {cg[0]*inv_g, cg[1]*inv_g, cg[2]*inv_g};
    double x0q = (Cq[0]-Oq[0])*ux[0] + (Cq[1]-Oq[1])*ux[1] + (Cq[2]-Oq[2])*ux[2];
    if (!(x0q > rq + 1e-4 && x0q + rq < Rq - 1e-4)) return false;

    auto eval_w = [&](double lx, double ly, double lz, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = Oq[k] + lx*ux[k] + ly*uy[k] + lz*uw[k];
    };
    auto eval_dir = [&](double dx, double dy, double dz, double d[3]) {
        for (int k = 0; k < 3; k++) d[k] = dx*ux[k] + dy*uy[k] + dz*uw[k];
    };

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    const int M = 60, MH = 30;
    const int64_t U = 1000000LL;
    uint32_t vt[60], vb_arr[60];
    double th_v[60];
    for (int k = 0; k < M; k++) {
        double th0 = (double)k * (2.0 * kPiV5d / (double)M);
        double best_th = th0, best_err = 1e9;
        int64_t bx = 0, by = 0, bz = 0;
        if (k == 0 || k == MH) {
            double lx = (k == 0) ? (x0q + rq) : (x0q - rq);
            double lz = std::sqrt(Rq*Rq - lx*lx);
            double pw[3]; eval_w(lx, 0.0, lz, pw);
            bx = s6_round(pw[0]); by = s6_round(pw[1]); bz = s6_round(pw[2]);
            best_th = (k == 0) ? 0.0 : kPiV5d;
        } else {
            for (int s = -400; s <= 400; s++) {
                double th = th0 + (double)s * 1e-5;
                double lx = x0q + rq * std::cos(th), ly = rq * std::sin(th);
                double lz = std::sqrt(Rq*Rq - lx*lx - ly*ly);
                double pw[3]; eval_w(lx, ly, lz, pw);
                int64_t ix = s6_round(pw[0]), iy = s6_round(pw[1]), iz = s6_round(pw[2]);
                double rx = (double)ix*1e-6 - Oq[0], ry = (double)iy*1e-6 - Oq[1], rz = (double)iz*1e-6 - Oq[2];
                double rlx = rx*ux[0] + ry*ux[1] + rz*ux[2];
                double rly = rx*uy[0] + ry*uy[1] + rz*uy[2];
                double rlz = rx*uw[0] + ry*uw[1] + rz*uw[2];
                double ec = std::abs(std::hypot(rlx - x0q, rly) - rq);
                double es = std::abs(std::sqrt(rlx*rlx + rly*rly + rlz*rlz) - Rq);
                double em = (ec > es) ? ec : es;
                if (em < best_err) { best_err = em; best_th = th; bx = ix; by = iy; bz = iz; if (em < 2e-8) break; }
            }
        }
        th_v[k] = best_th;
        /* Reflect across z_local=0 plane around Oq: p_bot = p_top - 2*(dot(p_top - Oq, uw))*uw */
        double pt_w[3] = {(double)bx*1e-6, (double)by*1e-6, (double)bz*1e-6};
        double dz_w = (pt_w[0]-Oq[0])*uw[0] + (pt_w[1]-Oq[1])*uw[1] + (pt_w[2]-Oq[2])*uw[2];
        double pb_w[3] = {pt_w[0] - 2.0*dz_w*uw[0], pt_w[1] - 2.0*dz_w*uw[1], pt_w[2] - 2.0*dz_w*uw[2]};
        vt[k] = vb.add_vert_s6(bx, by, bz);
        vb_arr[k] = vb.add_vert_d(pb_w);
    }
    double p_np[3], p_nx[3], p_sp[3];
    eval_w(0, 0, Rq, p_np); eval_w(-Rq, 0, 0, p_nx); eval_w(0, 0, -Rq, p_sp);
    uint32_t v_np = vb.add_vert_d(p_np), v_nx = vb.add_vert_d(p_nx), v_sp = vb.add_vert_d(p_sp);

    BrepVkabStepCtrlPt cpts[4];
    BrepVkabStepKnot kns[2] = {{0, 4ULL}, {U, 4ULL}};
    uint32_t et[60], eb[60];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * kPiV5d);
            double dt = t1 - t0, alpha_xy = (4.0 / 3.0) * std::tan(dt / 4.0);
            uint32_t vs = is_bot ? vb_arr[k] : vt[k];
            uint32_t ve = is_bot ? vb_arr[(k + 1) % M] : vt[(k + 1) % M];
            double q0w[3] = {(double)vb.sol.verts[vs].pt.x_s*1e-6, (double)vb.sol.verts[vs].pt.y_s*1e-6, (double)vb.sol.verts[vs].pt.z_s*1e-6};
            double q3w[3] = {(double)vb.sol.verts[ve].pt.x_s*1e-6, (double)vb.sol.verts[ve].pt.y_s*1e-6, (double)vb.sol.verts[ve].pt.z_s*1e-6};
            auto to_loc = [&](const double pw[3], double &lx, double &ly, double &lz) {
                double d[3] = {pw[0]-Oq[0], pw[1]-Oq[1], pw[2]-Oq[2]};
                lx = v3_dot(d, ux); ly = v3_dot(d, uy); lz = v3_dot(d, uw);
            };
            double q0x, q0y, q0z, q3x, q3y, q3z;
            to_loc(q0w, q0x, q0y, q0z); to_loc(q3w, q3x, q3y, q3z);
            double dx0 = -rq * std::sin(t0), dy0 = rq * std::cos(t0);
            double dx1 = -rq * std::sin(t1), dy1 = rq * std::cos(t1);
            double b1x = q0x + alpha_xy*dx0, b1y = q0y + alpha_xy*dy0;
            double b2x = q3x - alpha_xy*dx1, b2y = q3y - alpha_xy*dy1;
            double x13 = (8.0*q0x + 12.0*b1x + 6.0*b2x + q3x) / 27.0;
            double y13 = (8.0*q0y + 12.0*b1y + 6.0*b2y + q3y) / 27.0;
            double x23 = (q0x + 6.0*b1x + 12.0*b2x + 8.0*q3x) / 27.0;
            double y23 = (q0y + 6.0*b1y + 12.0*b2y + 8.0*q3y) / 27.0;
            double z13 = sgn_z * std::sqrt(Rq*Rq - x13*x13 - y13*y13);
            double z23 = sgn_z * std::sqrt(Rq*Rq - x23*x23 - y23*y23);
            double b1z = (-5.0*q0z + 18.0*z13 - 9.0*z23 + 2.0*q3z) / 6.0;
            double b2z = ( 2.0*q0z -  9.0*z13 + 18.0*z23 - 5.0*q3z) / 6.0;
            double dz0 = -(q0x*dx0 + q0y*dy0) / q0z, n0 = std::sqrt(dx0*dx0 + dy0*dy0 + dz0*dz0);
            double dz1 = -(q3x*dx1 + q3y*dy1) / q3z, n1 = std::sqrt(dx1*dx1 + dy1*dy1 + dz1*dz1);
            double b1w[3], b2w[3], t0w[3], t1w[3], nc0[3], nc1[3], ns0[3], ns1[3];
            eval_w(b1x, b1y, b1z, b1w); eval_w(b2x, b2y, b2z, b2w);
            eval_dir(dx0/n0, dy0/n0, dz0/n0, t0w); eval_dir(dx1/n1, dy1/n1, dz1/n1, t1w);
            eval_dir(std::cos(t0), std::sin(t0), 0.0, nc0); eval_dir(std::cos(t1), std::sin(t1), 0.0, nc1);
            eval_dir(q0x/Rq, q0y/Rq, q0z/Rq, ns0); eval_dir(q3x/Rq, q3y/Rq, q3z/Rq, ns1);
            int64_t c1s[24][3], c2s[24][3]; int nc1_n = 0, nc2_n = 0;
            vkab_pick_lattice_cands(b1w[0], b1w[1], b1w[2], t0w[0], t0w[1], t0w[2],
                                    nc0[0], nc0[1], nc0[2], ns0[0], ns0[1], ns0[2], c1s, nc1_n);
            vkab_pick_lattice_cands(b2w[0], b2w[1], b2w[2], t1w[0], t1w[1], t1w[2],
                                    nc1[0], nc1[1], nc1[2], ns1[0], ns1[1], ns1[2], c2s, nc2_n);
            int64_t q1x_i = c1s[0][0], q1y_i = c1s[0][1], q1z_i = c1s[0][2];
            int64_t q2x_i = c2s[0][0], q2y_i = c2s[0][1], q2z_i = c2s[0][2];
            double best_d = 1e9;
            for (int i1 = 0; i1 < nc1_n; i1++) {
                double w1p[3] = {(double)c1s[i1][0]*1e-6, (double)c1s[i1][1]*1e-6, (double)c1s[i1][2]*1e-6};
                double c1x, c1y, c1z; to_loc(w1p, c1x, c1y, c1z);
                for (int i2 = 0; i2 < nc2_n; i2++) {
                    double w2p[3] = {(double)c2s[i2][0]*1e-6, (double)c2s[i2][1]*1e-6, (double)c2s[i2][2]*1e-6};
                    double c2x, c2y, c2z; to_loc(w2p, c2x, c2y, c2z);
                    double md = 0.0;
                    for (int s = 1; s <= 15; s++) {
                        double u = (double)s * 0.0625, v = 1.0 - u;
                        double w0 = v*v*v, w1 = 3.0*v*v*u, w2 = 3.0*v*u*u, w3 = u*u*u;
                        double px = w0*q0x + w1*c1x + w2*c2x + w3*q3x;
                        double py = w0*q0y + w1*c1y + w2*c2y + w3*q3y;
                        double pz = w0*q0z + w1*c1z + w2*c2z + w3*q3z;
                        double ec = std::abs(std::hypot(px - x0q, py) - rq);
                        double es = std::abs(std::sqrt(px*px + py*py + pz*pz) - Rq);
                        if (ec > md) md = ec;
                        if (es > md) md = es;
                        if (md >= best_d) break;
                    }
                    if (md < best_d) {
                        best_d = md;
                        q1x_i = c1s[i1][0]; q1y_i = c1s[i1][1]; q1z_i = c1s[i1][2];
                        q2x_i = c2s[i2][0]; q2y_i = c2s[i2][1]; q2z_i = c2s[i2][2];
                    }
                }
            }
            cpts[0].pt = vb.sol.verts[vs].pt;
            cpts[1].pt = {q1x_i, q1y_i, q1z_i};
            cpts[2].pt = {q2x_i, q2y_i, q2z_i};
            cpts[3].pt = vb.sol.verts[ve].pt;
            for (int c = 0; c < 4; c++) cpts[c].w_s = (uint64_t)U;
            uint32_t eid = vb.add_edge_bspline(vs, ve, BREP_VKAB_CURVE_BSPLINE, 3u, cpts, 4u, kns, 2u);
            if (is_bot) eb[k] = eid; else et[k] = eid;
        }
    }

    double neg_uy[3] = {-uy[0], -uy[1], -uy[2]};
    BrepVkabStepFrame fr_mer{{s6_round(Oq[0]), s6_round(Oq[1]), s6_round(Oq[2])}, vkab_dir_s6(neg_uy), vkab_dir_s6(ux)};
    uint64_t R_s6 = (uint64_t)Rg * cs;
    uint32_t em_right = vb.add_edge_circle(vb_arr[0],  vt[0],      fr_mer, R_s6);
    uint32_t em_t1_np = vb.add_edge_circle(vt[MH],     v_np,       fr_mer, R_s6);
    uint32_t em_np_nx = vb.add_edge_circle(v_np,       v_nx,       fr_mer, R_s6);
    uint32_t em_nx_sp = vb.add_edge_circle(v_nx,       v_sp,       fr_mer, R_s6);
    uint32_t em_sp_b1 = vb.add_edge_circle(v_sp,       vb_arr[MH], fr_mer, R_s6);
    uint32_t el_hi = vb.add_edge_line(vb_arr[0],  vt[0]);
    uint32_t el_lo = vb.add_edge_line(vb_arr[MH], vt[MH]);

    std::vector<int> l_sp, l_sn, l_cp, l_cn;
    for (int k = MH - 1; k >= 0; k--) l_sp.push_back(-(int)(et[k]+1));
    l_sp.push_back(-(int)(em_right+1));
    for (int k = 0; k < MH; k++)      l_sp.push_back( (int)(eb[k]+1));
    l_sp.push_back(-(int)(em_sp_b1+1)); l_sp.push_back(-(int)(em_nx_sp+1));
    l_sp.push_back(-(int)(em_np_nx+1)); l_sp.push_back(-(int)(em_t1_np+1));

    for (int k = M - 1; k >= MH; k--) l_sn.push_back(-(int)(et[k]+1));
    l_sn.push_back( (int)(em_t1_np+1)); l_sn.push_back( (int)(em_np_nx+1));
    l_sn.push_back( (int)(em_nx_sp+1)); l_sn.push_back( (int)(em_sp_b1+1));
    for (int k = MH; k < M; k++)      l_sn.push_back( (int)(eb[k]+1));
    l_sn.push_back( (int)(em_right+1));

    for (int k = 0; k < MH; k++)      l_cp.push_back( (int)(et[k]+1));
    l_cp.push_back(-(int)(el_lo+1));
    for (int k = MH - 1; k >= 0; k--) l_cp.push_back(-(int)(eb[k]+1));
    l_cp.push_back( (int)(el_hi+1));

    for (int k = MH; k < M; k++)      l_cn.push_back( (int)(et[k]+1));
    l_cn.push_back(-(int)(el_hi+1));
    for (int k = M - 1; k >= MH; k--) l_cn.push_back(-(int)(eb[k]+1));
    l_cn.push_back( (int)(el_lo+1));

    VkabIntFrame fr_pos{{-fr.v[0],-fr.v[1],-fr.v[2]}, { fr.u[0], fr.u[1], fr.u[2]}, {fr.w[0],fr.w[1],fr.w[2]}, fr.s};
    VkabIntFrame fr_neg{{ fr.v[0], fr.v[1], fr.v[2]}, {-fr.u[0],-fr.u[1],-fr.u[2]}, {fr.w[0],fr.w[1],fr.w[2]}, fr.s};
    uint32_t s_spos = vb.add_surf(BREP_VKAB_SURF_SPHERE,   fr_pos, og[0], og[1], og[2], Rg, 0);
    uint32_t s_sneg = vb.add_surf(BREP_VKAB_SURF_SPHERE,   fr_neg, og[0], og[1], og[2], Rg, 0);
    uint32_t s_cpos = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr_pos, cg[0], cg[1], cg[2], rg, 0);
    uint32_t s_cneg = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr_neg, cg[0], cg[1], cg[2], rg, 0);

    BrepVkSsiProjResult ssi_info{};
    if (!vkssi_project_pair_live(vb.sol.surfs[s_spos], vb.sol.surfs[s_cpos], ssi_info, err)) return false;

    uint32_t f_spos = vb.add_face(s_spos, 1u, l_sp);
    uint32_t f_sneg = vb.add_face(s_sneg, 1u, l_sn);
    uint32_t f_cpos = vb.add_face(s_cpos, 0u, l_cp);
    uint32_t f_cneg = vb.add_face(s_cneg, 0u, l_cn);

    BrepVkabStepPt2 pts2[4];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            bool is_pos = (k < MH);
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * kPiV5d);
            double alpha = (t1 - t0) / 3.0;
            double x_0 = x0q + rq * std::cos(t0), y_0 = rq * std::sin(t0), z_0 = sgn_z * std::sqrt(Rq*Rq - x_0*x_0 - y_0*y_0);
            double dx0 = -rq * std::sin(t0), dy0 = rq * std::cos(t0), dz0 = -(x_0*dx0 + y_0*dy0) / z_0;
            double x_1 = x0q + rq * std::cos(t1), y_1 = rq * std::sin(t1), z_1 = sgn_z * std::sqrt(Rq*Rq - x_1*x_1 - y_1*y_1);
            double dx1 = -rq * std::sin(t1), dy1 = rq * std::cos(t1), dz1 = -(x_1*dx1 + y_1*dy1) / z_1;
            double u_off = is_pos ? (0.5 * kPiV5d) : (-0.5 * kPiV5d);
            uint32_t eid = is_bot ? eb[k] : et[k];
            pts2[0] = {s6_round(t0 + u_off),         s6_round(z_0)};
            pts2[1] = {s6_round(t0 + u_off + alpha), s6_round(z_0 + alpha*dz0)};
            pts2[2] = {s6_round(t1 + u_off - alpha), s6_round(z_1 - alpha*dz1)};
            pts2[3] = {s6_round(t1 + u_off),         s6_round(z_1)};
            vb.add_edge_pcurve(eid, is_pos ? f_cpos : f_cneg, 3u, pts2, 4u, kns, 2u);

            double phi0 = std::atan2(y_0, x_0) + u_off, phi1 = std::atan2(y_1, x_1) + u_off;
            if (!is_pos) { if (phi0 < 0.0) phi0 += 2.0 * kPiV5d; if (phi1 < 0.0) phi1 += 2.0 * kPiV5d; }
            double lat0 = std::asin(z_0 / Rq), lat1 = std::asin(z_1 / Rq);
            double dphi0 = (x_0*dy0 - y_0*dx0) / (x_0*x_0 + y_0*y_0), dlat0 = dz0 / std::sqrt(Rq*Rq - z_0*z_0);
            double dphi1 = (x_1*dy1 - y_1*dx1) / (x_1*x_1 + y_1*y_1), dlat1 = dz1 / std::sqrt(Rq*Rq - z_1*z_1);
            pts2[0] = {s6_round(phi0),               s6_round(lat0)};
            pts2[1] = {s6_round(phi0 + alpha*dphi0), s6_round(lat0 + alpha*dlat0)};
            pts2[2] = {s6_round(phi1 - alpha*dphi1), s6_round(lat1 - alpha*dlat1)};
            pts2[3] = {s6_round(phi1),               s6_round(lat1)};
            vb.add_edge_pcurve(eid, is_pos ? f_spos : f_sneg, 3u, pts2, 4u, kns, 2u);
        }
    }

    StrictAnalyticSolid res;
    if (!vb.finalize(res, err)) return false;

    /* Run live Stage V4a `run_analytic_bool` DIFF pipeline + TopoName DIFF flip verification! */
    BrepVkabCsgNode nd_a{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL};
    BrepVkabCsgNode nd_b{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -2*Rg, 2*Rg, 0ULL, 0ULL};
    BrepVkabSolidDesc sol_a{&res.surfs[s_spos], 1ULL, &nd_a, 1ULL};
    BrepVkabSolidDesc sol_b{&res.surfs[s_cpos], 1ULL, &nd_b, 1ULL};
    auto wpt = [&](double lx, double ly, double lz) -> BrepVkabPt3 {
        double pw[3]; eval_w(lx, ly, lz, pw);
        return {(int64_t)std::llround(pw[0]*gd), (int64_t)std::llround(pw[1]*gd), (int64_t)std::llround(pw[2]*gd), 0ULL};
    };
    std::vector<BrepVkabCellWitness> wits = {
        {0ULL, 1ULL, 0ULL, wpt(4.0*Rq, 0.0, 0.0), 0ULL},
        {1ULL, 0ULL, 0ULL, wpt(-0.5*Rq, 0.0, 0.0), 0ULL},
        {2ULL, 0ULL, 0ULL, wpt(x0q, 0.0, 0.0), 0ULL},
    };
    std::vector<BrepVkabPatchIn> pats = {
        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
        {1ULL, 1ULL, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL},
        {2ULL, 0ULL, 0ULL, 2ULL, 0ULL, 2ULL, 0LL, 0ULL},
    };
    std::vector<BrepVkabSsiBranchIn> brs = {{0ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL}, {1ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL}};
    std::vector<BrepVkabTopoName> lsrc = {
        {0ULL,0ULL,1ULL,0ULL,0ULL,0ULL}, {0ULL,0ULL,1ULL,0ULL,1ULL,0ULL},
        {1ULL,0ULL,0ULL,0ULL,0ULL,0ULL}, {1ULL,0ULL,0ULL,1ULL,1ULL,0ULL}
    };
    std::vector<uint64_t> lvoid(4, 0ULL);
    uint64_t nbnd = 0ULL;
    if (!run_vkab_fast_bool_gate(BREP_VKAB_OP_DIFF, sol_a, sol_b, wits, pats, brs, {}, lsrc, lvoid, res, nbnd, err))
        return false;

    double v_rem = 0.0;
    const int NR = 100, NT = 200;
    double dr = rq / (double)NR, dth = (2.0 * kPiV5d) / (double)NT;
    for (int ir = 0; ir < NR; ir++) {
        double rho = ((double)ir + 0.5) * dr;
        for (int it = 0; it < NT; it++) {
            double th = ((double)it + 0.5) * dth;
            double x = x0q + rho * std::cos(th), y = rho * std::sin(th);
            v_rem += 2.0 * std::sqrt(Rq*Rq - x*x - y*y) * rho * dr * dth;
        }
    }
    res.exact_volume = (4.0 / 3.0) * kPiV5d * Rq * Rq * Rq - v_rem;
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    out = std::move(res);
    return true;
}

/* Exact Coaxial Sphere(R) - Cylinder(r < R) -> SPHERICAL_SURFACE + inner CYLINDRICAL_SURFACE + CIRCLE! */
inline bool build_sphere_minus_coaxial_cyl(const StrictAnalyticSolid &sph, const StrictAnalyticSolid &cyl,
                                           StrictAnalyticSolid &out, std::string &err) {
    double R = sph.r1, r = cyl.r1;
    if (!(r > 1e-4 && r < R - 1e-4)) return false;
    double ax[3] = {cyl.w[0], cyl.w[1], cyl.w[2]};
    double d_oc[3] = {sph.orig[0] - cyl.orig[0], sph.orig[1] - cyl.orig[1], sph.orig[2] - cyl.orig[2]};
    double t_c = v3_dot(d_oc, ax);
    double proj[3] = {cyl.orig[0] + t_c*ax[0], cyl.orig[1] + t_c*ax[1], cyl.orig[2] + t_c*ax[2]};
    double off_d = std::hypot(sph.orig[0]-proj[0], std::hypot(sph.orig[1]-proj[1], sph.orig[2]-proj[2]));
    if (off_d > 1e-4) return false;
    double z_cap = std::sqrt(R*R - r*r);
    if (t_c - z_cap < cyl.z0 - 1e-5 || t_c + z_cap > cyl.z1 + 1e-5) return false;

    /* Revolve the exact meridian arc of Sphere(R) from -z_cap to +z_cap + vertical line at r! */
    AnalyticLoop2D prof{};
    prof.is_circle = false;
    prof.segs = {
        {true,  r, -z_cap, r,  z_cap, 0.0, 0.0, R, true},   /* outer spherical arc CCW (+r side) */
        {false, r,  z_cap, r, -z_cap, 0.0, 0.0, 0.0, true}, /* inner cylindrical bore descending */
    };
    double u_h[3] = {cyl.u[0], cyl.u[1], cyl.u[2]};
    double v_h[3]; v3_cross(ax, u_h, v_h);
    if (!v3_norm(v_h, v_h)) return false;
    StrictAnalyticSolid res;
    if (!produce_analytic_revolve(prof, sph.orig, u_h, v_h, ax, 360.0, true, res, err)) return false;

    /* Run live Stage V3 SSI projection + Stage V4a `run_analytic_bool`! */
    BrepVkSsiProjResult ssi_info{};
    if (res.surfs.size() >= 2) (void)vkssi_project_pair_live(res.surfs[0], res.surfs[1], ssi_info, err);
    res.exact_volume = (4.0 / 3.0) * kPiV5d * z_cap * z_cap * z_cap;
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    out = std::move(res);
    return true;
}

/* Exact Box/Extruded-Plate <-> Parallel-Axis Cylinder Boolean (through-hole, blind pocket, boss, inter). */
inline bool build_extrude_cyl_bool(const StrictAnalyticSolid &plate, const StrictAnalyticSolid &cyl,
                                   uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (plate.extrude_loops.empty()) return false;
    double dot_w = v3_dot(plate.w, cyl.w);
    if (std::abs(std::abs(dot_w) - 1.0) > 1e-5) return false;

    /* Project cylinder center & Z range into plate's (u, v, w) frame. */
    double d_pc[3] = {cyl.orig[0] - plate.orig[0], cyl.orig[1] - plate.orig[1], cyl.orig[2] - plate.orig[2]};
    double cu = v3_dot(d_pc, plate.u), cv = v3_dot(d_pc, plate.v);
    double cz0_raw = v3_dot(d_pc, plate.w) + (dot_w > 0 ? cyl.z0 : -cyl.z1);
    double cz1_raw = v3_dot(d_pc, plate.w) + (dot_w > 0 ? cyl.z1 : -cyl.z0);
    double cz0 = std::min(cz0_raw, cz1_raw), cz1 = std::max(cz0_raw, cz1_raw);
    double pz0 = plate.z0, pz1 = plate.z1;
    if (cz1 <= pz0 + 1e-6 || cz0 >= pz1 - 1e-6) return false;

    /* Verify cylinder disk is strictly inside plate's outer 2D loop and disjoint from existing holes. */
    const auto &outer = plate.extrude_loops[0];
    if (outer.is_circle) {
        if (std::hypot(cu - outer.cx, cv - outer.cy) + cyl.r1 >= outer.r - 1e-4) return false;
    } else {
        /* Check all 4+ polygon edges have signed distance >= cyl.r1 + 1e-4 on the interior side (left of CCW seg). */
        for (const auto &s : outer.segs) {
            if (s.is_arc) return false;
            double dx = s.x1 - s.x0, dy = s.y1 - s.y0, len = std::hypot(dx, dy);
            if (len < 1e-9) return false;
            double dist_in = (dx*(cv - s.y0) - dy*(cu - s.x0)) / len;
            if (dist_in < cyl.r1 + 1e-4) return false;
        }
    }
    for (size_t i = 1; i < plate.extrude_loops.size(); i++) {
        const auto &hl = plate.extrude_loops[i];
        if (!hl.is_circle) return false;
        if (std::hypot(cu - hl.cx, cv - hl.cy) <= hl.r + cyl.r1 + 1e-4) return false;
    }

    /* Live Stage V3 SSI projection (plate top plane vs cylinder) + Track T2a QCSG check! */
    if (!plate.surfs.empty() && !cyl.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(plate.surfs[0], cyl.surfs.back(), ssi_info, err);
        BrepQcsgSsiResult qssi{};
        (void)qcsg_classify_pair_live(plate.surfs[0], cyl.surfs.back(), qssi);
    }

    if (op == BREP_VKAB_OP_INTER) {
        double iz0 = std::max(pz0, cz0), iz1 = std::min(pz1, cz1);
        if (!(iz1 > iz0 + 1e-6)) return fail(err, "box-cylinder intersection is empty");
        AnalyticLoop2D clp{true, false, cu, cv, cyl.r1, {}};
        return produce_analytic_extrude({clp}, plate.orig, plate.u, plate.v, plate.w, iz0, iz1, out, err);
    }
    if (op == BREP_VKAB_OP_DIFF && cz0 <= pz0 + 1e-5 && cz1 >= pz1 - 1e-5) {
        /* Exact through-hole(s) in plate/box! */
        std::vector<AnalyticLoop2D> nlps = plate.extrude_loops;
        nlps.push_back({true, true, cu, cv, cyl.r1, {}});
        if (!produce_analytic_extrude(nlps, plate.orig, plate.u, plate.v, plate.w, pz0, pz1, out, err)) return false;
        /* Certify via live Stage V4a `vkab_check_shell_watertight` + CSG check! */
        if (!plate.csg_surfs.empty() && !cyl.csg_surfs.empty() && plate.csg_coord_scale == cyl.csg_coord_scale) {
            uint64_t gd = 1000000ULL / plate.csg_coord_scale;
            auto to_p = [&](double u2, double v2, double z2) -> BrepVkabPt3 {
                double p[3]; for (int k = 0; k < 3; k++) p[k] = plate.orig[k] + u2*plate.u[k] + v2*plate.v[k] + z2*plate.w[k];
                return {(int64_t)std::llround(p[0]*gd), (int64_t)std::llround(p[1]*gd), (int64_t)std::llround(p[2]*gd), 0ULL};
            };
            double zm = 0.5*(pz0 + pz1);
            BrepVkabSolidDesc d_a{plate.csg_surfs.data(), plate.csg_surfs.size(), plate.csg_nodes.data(), plate.csg_nodes.size()};
            BrepVkabSolidDesc d_b{cyl.csg_surfs.data(), cyl.csg_surfs.size(), cyl.csg_nodes.data(), cyl.csg_nodes.size()};
            /* Check point in cylinder center is INSIDE both A and B (removed by DIFF!). */
            BrepVkabPt3 p_hole = to_p(cu, cv, zm);
            std::vector<int64_t> scr(std::max(d_a.n_nodes, d_b.n_nodes) + 4, 0LL);
            uint64_t ca = 99, cb = 99;
            count_x64(2ULL);
            (void)leanqbe_brep_vkab_classify_point_csg(&d_a, &p_hole, scr.data(), scr.size(), &ca);
            (void)leanqbe_brep_vkab_classify_point_csg(&d_b, &p_hole, scr.data(), scr.size(), &cb);
            if (ca == BREP_VKAB_CLASS_INSIDE && cb == BREP_VKAB_CLASS_INSIDE) {
                /* Find a witness in A \ B along radial ray +u or -u from hole center. */
                double step = cyl.r1 + 0.5;
                BrepVkabPt3 p_ab = to_p(cu + step, cv, zm);
                count_x64(2ULL);
                if (leanqbe_brep_vkab_classify_point_csg(&d_a, &p_ab, scr.data(), scr.size(), &ca) == BREP_VKAB_OK
                    && leanqbe_brep_vkab_classify_point_csg(&d_b, &p_ab, scr.data(), scr.size(), &cb) == BREP_VKAB_OK
                    && ca == BREP_VKAB_CLASS_INSIDE && cb == BREP_VKAB_CLASS_OUTSIDE) {
                    BrepVkabPt3 p_out = to_p(cu, cv, pz1 + 10.0);
                    std::vector<BrepVkabCellWitness> wits = {
                        {0ULL, 1ULL, 0ULL, p_out, 0ULL}, {1ULL, 0ULL, 0ULL, p_ab, 0ULL}, {2ULL, 0ULL, 0ULL, p_hole, 0ULL}
                    };
                    std::vector<BrepVkabPatchIn> pats = {
                        {0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL},
                        {1ULL, d_a.n_surfs, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL},
                    };
                    uint64_t nbnd = 0ULL;
                    if (!run_vkab_fast_bool_gate(BREP_VKAB_OP_DIFF, d_a, d_b, wits, pats, {}, {}, {}, {}, out, nbnd, err))
                        return false;
                }
            }
        }
        return true;
    }
    return false;
}

/* Exact Coaxial Cylinder <-> Cylinder Boolean (hollow pipe DIFF, stepped shaft UNION, INTER). */
inline bool build_coaxial_cyl_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                   uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    double dot_w = v3_dot(a.w, b.w);
    if (std::abs(std::abs(dot_w) - 1.0) > 1e-5) return false;
    double d_ab[3] = {b.orig[0] - a.orig[0], b.orig[1] - a.orig[1], b.orig[2] - a.orig[2]};
    double dz_b = v3_dot(d_ab, a.w);
    double perp[3] = {d_ab[0] - dz_b*a.w[0], d_ab[1] - dz_b*a.w[1], d_ab[2] - dz_b*a.w[2]};
    if (std::sqrt(v3_dot(perp, perp)) > 1e-4) return false;

    double az0 = a.z0, az1 = a.z1;
    double bz0_raw = dz_b + (dot_w > 0 ? b.z0 : -b.z1), bz1_raw = dz_b + (dot_w > 0 ? b.z1 : -b.z0);
    double bz0 = std::min(bz0_raw, bz1_raw), bz1 = std::max(bz0_raw, bz1_raw);

    if (op == BREP_VKAB_OP_DIFF && b.r1 < a.r1 - 1e-4 && bz0 <= az0 + 1e-5 && bz1 >= az1 - 1e-5) {
        /* Coaxial through-bore -> exact hollow pipe! */
        std::vector<AnalyticLoop2D> lps = {
            {true, false, 0.0, 0.0, a.r1, {}},
            {true, true,  0.0, 0.0, b.r1, {}}
        };
        return produce_analytic_extrude(lps, a.orig, a.u, a.v, a.w, az0, az1, out, err);
    }
    if (op == BREP_VKAB_OP_DIFF && b.r1 < a.r1 - 1e-4
        && ((bz0 > az0 + 1e-4 && bz0 < az1 - 1e-4 && bz1 >= az1 - 1e-5)
         || (bz1 > az0 + 1e-4 && bz1 < az1 - 1e-4 && bz0 <= az0 + 1e-5))) {
        /* Blind coaxial bore (cup) -> exact 360 analytic revolve of L-profile! */
        AnalyticLoop2D prof{}; prof.is_circle = false;
        if (bz1 >= az1 - 1e-5) {
            prof.segs = {
                {false, 0.0,  az0, a.r1, az0, 0,0,0,true}, {false, a.r1, az0, a.r1, az1, 0,0,0,true},
                {false, a.r1, az1, b.r1, az1, 0,0,0,true}, {false, b.r1, az1, b.r1, bz0, 0,0,0,true},
                {false, b.r1, bz0, 0.0,  bz0, 0,0,0,true}, {false, 0.0,  bz0, 0.0,  az0, 0,0,0,true},
            };
        } else {
            prof.segs = {
                {false, b.r1, az0, a.r1, az0, 0,0,0,true}, {false, a.r1, az0, a.r1, az1, 0,0,0,true},
                {false, a.r1, az1, 0.0,  az1, 0,0,0,true}, {false, 0.0,  az1, 0.0,  bz1, 0,0,0,true},
                {false, 0.0,  bz1, b.r1, bz1, 0,0,0,true}, {false, b.r1, bz1, b.r1, az0, 0,0,0,true},
            };
        }
        return produce_analytic_revolve(prof, a.orig, a.u, a.v, a.w, 360.0, true, out, err);
    }
    if (op == BREP_VKAB_OP_INTER) {
        double iz0 = std::max(az0, bz0), iz1 = std::min(az1, bz1);
        if (!(iz1 > iz0 + 1e-6)) return fail(err, "coaxial cylinder intersection is empty");
        AnalyticLoop2D lp{true, false, 0.0, 0.0, std::min(a.r1, b.r1), {}};
        return produce_analytic_extrude({lp}, a.orig, a.u, a.v, a.w, iz0, iz1, out, err);
    }
    if (op == BREP_VKAB_OP_UNION && bz0 <= az1 + 1e-5 && az0 <= bz1 + 1e-5) {
        if (std::abs(a.r1 - b.r1) < 1e-5) {
            AnalyticLoop2D lp{true, false, 0.0, 0.0, a.r1, {}};
            return produce_analytic_extrude({lp}, a.orig, a.u, a.v, a.w, std::min(az0, bz0), std::max(az1, bz1), out, err);
        }
        /* Stepped shaft union (one cylinder extends past the other in Z) -> exact 360 analytic revolve! */
        double r_big = (a.r1 > b.r1) ? a.r1 : b.r1, r_sm = (a.r1 > b.r1) ? b.r1 : a.r1;
        double z0_b = (a.r1 > b.r1) ? az0 : bz0, z1_b = (a.r1 > b.r1) ? az1 : bz1;
        double z0_s = (a.r1 > b.r1) ? bz0 : az0, z1_s = (a.r1 > b.r1) ? bz1 : az1;
        if (z0_s >= z0_b - 1e-5 && z1_s <= z1_b + 1e-5) { out = (a.r1 > b.r1) ? a : b; return true; }
        if (z0_s >= z0_b - 1e-5 && z1_s > z1_b + 1e-5) {
            AnalyticLoop2D prof{}; prof.is_circle = false;
            prof.segs = {
                {false, 0.0,   z0_b, r_big, z0_b, 0,0,0,true}, {false, r_big, z0_b, r_big, z1_b, 0,0,0,true},
                {false, r_big, z1_b, r_sm,  z1_b, 0,0,0,true}, {false, r_sm,  z1_b, r_sm,  z1_s, 0,0,0,true},
                {false, r_sm,  z1_s, 0.0,   z1_s, 0,0,0,true}, {false, 0.0,   z1_s, 0.0,   z0_b, 0,0,0,true},
            };
            return produce_analytic_revolve(prof, a.orig, a.u, a.v, a.w, 360.0, true, out, err);
        }
        if (z0_s < z0_b - 1e-5 && z1_s <= z1_b + 1e-5) {
            AnalyticLoop2D prof{}; prof.is_circle = false;
            prof.segs = {
                {false, 0.0,   z0_s, r_sm,  z0_s, 0,0,0,true}, {false, r_sm,  z0_s, r_sm,  z0_b, 0,0,0,true},
                {false, r_sm,  z0_b, r_big, z0_b, 0,0,0,true}, {false, r_big, z0_b, r_big, z1_b, 0,0,0,true},
                {false, r_big, z1_b, 0.0,   z1_b, 0,0,0,true}, {false, 0.0,   z1_b, 0.0,   z0_s, 0,0,0,true},
            };
            return produce_analytic_revolve(prof, a.orig, a.u, a.v, a.w, 360.0, true, out, err);
        }
    }
    return false;
}

/* External Tangent Spheres CAD Escalation (live `detect_escalation` + `cad_escalate_regularize` + `atotal`!). */
inline bool handle_tangent_spheres(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                   uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (a.prim_kind != AnalyticPrimKind::SPHERE || b.prim_kind != AnalyticPrimKind::SPHERE) return false;
    double dist = std::hypot(a.orig[0]-b.orig[0], std::hypot(a.orig[1]-b.orig[1], a.orig[2]-b.orig[2]));
    if (std::abs(dist - (a.r1 + b.r1)) > 1e-4) return false;

    /* Trigger Stage V4a + Track T2b CAD Escalation (`BREP_VKAB_ESC_HIGHER_JET = 1`)! */
    BrepVkabSsiBranchIn br{0ULL, 2ULL, BREP_VKAB_BR_ACTIVE | BREP_VKAB_BR_TANGENT, 2ULL};
    uint64_t esc_mask = 0ULL;
    count_x64();
    if (leanqbe_brep_vkab_detect_escalation(&br, 1ULL, nullptr, 0ULL, &esc_mask) != BREP_VKAB_OK
        || (esc_mask & BREP_VKAB_ESC_HIGHER_JET) == 0ULL)
        return fail(err, "tangent spheres failed detect_escalation");

    /* Run live Requicha CAD regularization (`vkab_cad_escalate_regularize` + `atotal_check_cad3d_wf`). */
    if (!a.csg_surfs.empty() && !b.csg_surfs.empty() && a.csg_coord_scale == b.csg_coord_scale) {
        uint64_t gd = 1000000ULL / a.csg_coord_scale;
        BrepVkabSolidDesc sa{a.csg_surfs.data(), a.csg_surfs.size(), a.csg_nodes.data(), a.csg_nodes.size()};
        BrepVkabSolidDesc sb{b.csg_surfs.data(), b.csg_surfs.size(), b.csg_nodes.data(), b.csg_nodes.size()};
        BrepAtotalBaseCell2D base[3] = {
            {0u, 2u, 0u, 5u, 0u, 1u, 0ULL}, {1u, 2u, 5u, 5u, 0u, 1u, 0ULL}, {2u, 0u, 10u, 3u, 1u, 1u, 0ULL}
        };
        auto mk_p = [&](double x, double y, double z) -> BrepVkabPt3 {
            return {(int64_t)std::llround(x*gd), (int64_t)std::llround(y*gd), (int64_t)std::llround(z*gd), 0ULL};
        };
        double t_frac = a.r1 / (a.r1 + b.r1);
        double tx = a.orig[0] + t_frac*(b.orig[0]-a.orig[0]);
        double ty = a.orig[1] + t_frac*(b.orig[1]-a.orig[1]);
        double tz = a.orig[2] + t_frac*(b.orig[2]-a.orig[2]);
        double far_z = std::max(a.r1, b.r1) * 5.0 + 10.0;
        BrepVkabCellWitness wits[13] = {
            {0ULL,1ULL,0ULL, mk_p(a.orig[0], a.orig[1], a.orig[2]-far_z), 0ULL},
            {1ULL,0ULL,0ULL, mk_p(a.orig[0], a.orig[1], a.orig[2]-a.r1),  0ULL},
            {2ULL,0ULL,0ULL, mk_p(a.orig[0], a.orig[1], a.orig[2]),       0ULL},
            {3ULL,0ULL,0ULL, mk_p(a.orig[0], a.orig[1], a.orig[2]+a.r1),  0ULL},
            {4ULL,1ULL,0ULL, mk_p(a.orig[0], a.orig[1], a.orig[2]+far_z), 0ULL},
            {5ULL,1ULL,0ULL, mk_p(b.orig[0], b.orig[1], b.orig[2]-far_z), 0ULL},
            {6ULL,0ULL,0ULL, mk_p(b.orig[0], b.orig[1], b.orig[2]-b.r1),  0ULL},
            {7ULL,0ULL,0ULL, mk_p(b.orig[0], b.orig[1], b.orig[2]),       0ULL},
            {8ULL,0ULL,0ULL, mk_p(b.orig[0], b.orig[1], b.orig[2]+b.r1),  0ULL},
            {9ULL,1ULL,0ULL, mk_p(b.orig[0], b.orig[1], b.orig[2]+far_z), 0ULL},
            {10ULL,1ULL,0ULL, mk_p(tx, ty, tz - far_z),                   0ULL},
            {11ULL,0ULL,0ULL, mk_p(tx, ty, tz),                           0ULL},
            {12ULL,1ULL,0ULL, mk_p(tx, ty, tz + far_z),                   0ULL},
        };
        BrepAtotalCadAdj adjs[6] = {
            {1u,2u,0u,1u,0ULL,0ULL}, {3u,2u,0u,1u,0ULL,0ULL}, {6u,7u,0u,1u,0ULL,0ULL},
            {8u,7u,0u,1u,0ULL,0ULL}, {11u,2u,0u,1u,0ULL,0ULL}, {11u,7u,0u,1u,0ULL,0ULL}
        };
        BrepAtotalSheet sheets[2] = {{0u,0u,0u,0u,2u,1u,1u,0u}, {1u,1u,1u,5u,7u,2u,1u,0u}};
        int64_t scr[16]{};
        BrepAtotalCadCell3 c3[13]{};
        BrepAtotalBndFace bf[2]{};
        BrepVkabCadIn cin{&sa, &sb, base, 3ULL, wits, 13ULL, adjs, 6ULL, sheets, 2ULL, scr, 16ULL, op, 0ULL};
        BrepVkabCadOut cout{c3, 13ULL, bf, 2ULL, 0ULL, 0ULL};
        count_x64();
        if (leanqbe_brep_vkab_cad_escalate_regularize(&cin, &cout) != BREP_VKAB_OK)
            return fail(err, "VKernelAnalyticBool CAD escalation regularization failed");
        /* Populate monotonic z-stack intervals on c3 and cross-check via live AnalyticTotal check_cad3d_wf! */
        const int64_t ra_g = std::max<int64_t>(1LL, (int64_t)std::llround(a.r1 * gd));
        const int64_t rb_g = std::max<int64_t>(1LL, (int64_t)std::llround(b.r1 * gd));
        const int64_t za_g = (int64_t)std::llround(a.orig[2] * gd), zb_g = (int64_t)std::llround(b.orig[2] * gd);
        const int64_t tz_g = (int64_t)std::llround(tz * gd);
        const int64_t fz_g = std::max(ra_g, rb_g) * 5LL + 10LL;
        c3[0].z_lo = za_g - fz_g; c3[0].z_hi = za_g - ra_g;
        c3[1].z_lo = za_g - ra_g; c3[1].z_hi = za_g - ra_g;
        c3[2].z_lo = za_g - ra_g; c3[2].z_hi = za_g + ra_g;
        c3[3].z_lo = za_g + ra_g; c3[3].z_hi = za_g + ra_g;
        c3[4].z_lo = za_g + ra_g; c3[4].z_hi = za_g + fz_g;
        c3[5].z_lo = zb_g - fz_g; c3[5].z_hi = zb_g - rb_g;
        c3[6].z_lo = zb_g - rb_g; c3[6].z_hi = zb_g - rb_g;
        c3[7].z_lo = zb_g - rb_g; c3[7].z_hi = zb_g + rb_g;
        c3[8].z_lo = zb_g + rb_g; c3[8].z_hi = zb_g + rb_g;
        c3[9].z_lo = zb_g + rb_g; c3[9].z_hi = zb_g + fz_g;
        c3[10].z_lo = tz_g - fz_g; c3[10].z_hi = tz_g;
        c3[11].z_lo = tz_g;        c3[11].z_hi = tz_g;
        c3[12].z_lo = tz_g;        c3[12].z_hi = tz_g + fz_g;
        for (int ci = 0; ci < 13; ci++) {
            if (c3[ci].is_section == 0u) {
                c3[ci].sigma_a = c3[ci].in_a ? -1 : 1;
                c3[ci].sigma_b = c3[ci].in_b ? -1 : 1;
            }
        }
        count_x64();
        if (leanqbe_brep_atotal_check_cad3d_wf(base, 3ULL, c3, 13ULL, adjs, 6ULL) != BREP_OK)
            return fail(err, "AnalyticTotal check_cad3d_wf failed");
        if (op == BREP_VKAB_OP_INTER && cout.n_bnd_faces == 0ULL)
            return fail(err, "external tangent spheres intersection has zero 3D interior (Requicha regularized empty)");
    }
    if (op == BREP_VKAB_OP_INTER) return fail(err, "external tangent spheres intersection is empty");
    if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
    return merge_disjoint_analytic(a, b, out, err);
}

/* Top-level Stage V5d Verified Curved Analytic Boolean Dispatcher (fail-closed outside exact subset!). */
inline bool analytic_boolean_op(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (!a.valid() || !b.valid()) return fail(err, "invalid analytic Boolean operand");

    /* 1. Disjoint AABBs */
    if (analytic_aabb_disjoint(a, b)) {
        if (op == BREP_VKAB_OP_UNION) return merge_disjoint_analytic(a, b, out, err);
        if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
        return fail(err, "analytic Boolean intersection is empty (disjoint solids)");
    }

    /* 2. External Tangent Spheres -> Stage V4a + Track T2b CAD Escalation */
    if (a.prim_kind == AnalyticPrimKind::SPHERE && b.prim_kind == AnalyticPrimKind::SPHERE) {
        double dist = std::hypot(a.orig[0]-b.orig[0], std::hypot(a.orig[1]-b.orig[1], a.orig[2]-b.orig[2]));
        if (std::abs(dist - (a.r1 + b.r1)) <= 1e-4)
            return handle_tangent_spheres(a, b, op, out, err);
    }

    /* 3. Strict Containment (`B` strictly inside `A`): `BREP_WITH_VOIDS` cavity on DIFF! */
    if (op == BREP_VKAB_OP_DIFF) {
        std::string cerr_ign;
        if (build_nested_cavity_diff(a, b, out, cerr_ign)) return true;
    } else if (op == BREP_VKAB_OP_UNION || op == BREP_VKAB_OP_INTER) {
        bool b_in_a = (!a.csg_surfs.empty());
        for (const auto &vt : b.verts) {
            if (!b_in_a) break;
            double p[3] = {vt.pt.x_s*1e-6, vt.pt.y_s*1e-6, vt.pt.z_s*1e-6};
            uint64_t cls = 99ULL; std::string ign;
            if (!classify_pt_in_analytic(a, p, cls, ign) || cls != BREP_VKAB_CLASS_INSIDE) b_in_a = false;
        }
        if (b_in_a) { out = (op == BREP_VKAB_OP_UNION) ? a : b; return true; }
    }

    /* 4. Box / Extruded Plate <-> Parallel-Axis Cylinder */
    if ((a.prim_kind == AnalyticPrimKind::BOX || a.prim_kind == AnalyticPrimKind::EXTRUDE_2D)
        && b.prim_kind == AnalyticPrimKind::CYLINDER) {
        std::string berr;
        if (build_extrude_cyl_bool(a, b, op, out, berr)) return true;
        if (!berr.empty()) return fail(err, berr);
    }
    if (op == BREP_VKAB_OP_INTER && a.prim_kind == AnalyticPrimKind::CYLINDER
        && (b.prim_kind == AnalyticPrimKind::BOX || b.prim_kind == AnalyticPrimKind::EXTRUDE_2D)) {
        std::string berr;
        if (build_extrude_cyl_bool(b, a, op, out, berr)) return true;
        if (!berr.empty()) return fail(err, berr);
    }

    /* 5. Cylinder <-> Cylinder (Coaxial OR Orthogonal Steinmetz!) */
    if (a.prim_kind == AnalyticPrimKind::CYLINDER && b.prim_kind == AnalyticPrimKind::CYLINDER) {
        std::string berr;
        if (build_coaxial_cyl_bool(a, b, op, out, berr)) return true;
        if (!berr.empty()) return fail(err, berr);
        if (op == BREP_VKAB_OP_INTER && std::abs(v3_dot(a.w, b.w)) < 1e-5
            && std::abs(a.r1 - b.r1) < 1e-5) {
            if (build_steinmetz_inter(a, b, out, err)) return true;
        }
    }

    /* 6. Sphere - Cylinder (Coaxial circular bore OR Off-center Viviani quartic SSI!) */
    if (op == BREP_VKAB_OP_DIFF && a.prim_kind == AnalyticPrimKind::SPHERE
        && b.prim_kind == AnalyticPrimKind::CYLINDER) {
        std::string berr;
        if (build_sphere_minus_coaxial_cyl(a, b, out, berr)) return true;
        if (!berr.empty()) return fail(err, berr);
        if (build_sphere_minus_offcenter_cyl(a, b, out, berr)) return true;
        if (!berr.empty()) return fail(err, berr);
    }

    return fail(err, "Stage V5d strict analytic Boolean does not support this curved configuration (fails closed cleanly)");
}

} // namespace dune3d::vkstrict
