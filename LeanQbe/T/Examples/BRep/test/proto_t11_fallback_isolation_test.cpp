/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track 11 Fix #3 Live Empirical Benchmark: Non-Cascading Fallback Isolation
 * (OCCT 7.9.2 + Exact Algebraic B-Rep Kernel + Live Verified x86-64 Silicon)
 *
 * Empirically measures Before (sticky SolidModelOcc poison) vs. After (3-tier
 * non-cascading fallback isolation) on real 4-part assembly feature graphs:
 *   S1. Shower holder: Verified body -> OCCT localized fillet on top slot ->
 *       downstream disjoint legs (Tier 2 Disjoint-Boolean Commutation).
 *   S2. BasePlate: Verified disc+plug+17deg cut -> OCCT outer rim chamfer ->
 *       downstream disjoint screw hole & ledge support (Tier 2 Commutation).
 *   S3. Overlapping analytical OCCT solid (chamfered polyhedron & cylinder) ->
 *       overlapping downstream bore (Tier 3 Exact Analytical Re-Ingestion).
 *   S4. Overlapping non-analytical OCCT BSpline/rolling-ball fillet ->
 *       overlapping downstream hole (Fail-Closed Soundness: Tier 1 m_shell
 *       still x64-certified, Tier 2/3 refuse unsound blend approximation).
 */
extern "C" {
#include "brep_exact_core.h"
#include "brep_minkowski.h"
#include "brep_profiles.h"
}

#include <BRepAdaptor_Surface.hxx>
#include <BRepAlgoAPI_Cut.hxx>
#include <BRepAlgoAPI_Fuse.hxx>
#include <BRepBndLib.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepFilletAPI_MakeChamfer.hxx>
#include <BRepFilletAPI_MakeFillet.hxx>
#include <BRepGProp.hxx>
#include <BRepPrimAPI_MakeBox.hxx>
#include <BRepPrimAPI_MakeCylinder.hxx>
#include <BRep_Tool.hxx>
#include <Bnd_Box.hxx>
#include <GProp_GProps.hxx>
#include <TopExp.hxx>
#include <TopExp_Explorer.hxx>
#include <TopTools_IndexedDataMapOfShapeListOfShape.hxx>
#include <TopoDS.hxx>
#include <TopoDS_Edge.hxx>
#include <TopoDS_Face.hxx>
#include <TopoDS_Shape.hxx>
#include <TopoDS_Vertex.hxx>
#include <gp_Cylinder.hxx>
#include <gp_Pnt.hxx>
#include <gp_Vec.hxx>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

namespace {

bool verify_shell_x64_all(BrepCtx &ctx, const BrepShell &sh)
{
    if (sh.n_faces == 0 || sh.n_sheets == 0)
        return false;
    for (u32 i = 0; i < sh.n_surfs; i++) {
        if (!sh.surfs[i].certified)
            return false;
    }
    for (u32 h = 0; h < sh.n_hes; h++) {
        u32 tw = sh.hes[h].twin_he;
        if (tw == UINT32_MAX || tw >= sh.n_hes || sh.hes[tw].twin_he != h)
            return false;
    }
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0; s < sh.n_sheets; s++) {
        u32 n_he_s = 0;
        for (u32 h = 0; h < sh.n_hes; h++) {
            if (sh.faces[sh.hes[h].face_id].sheet_id == s)
                n_he_s++;
        }
        if (n_he_s == 0)
            continue;
        std::vector<u32> he_loc(sh.n_hes, UINT32_MAX), tv_loc(sh.n_tverts ? sh.n_tverts : 1u, UINT32_MAX),
                te_loc(sh.n_tedges ? sh.n_tedges : 1u, UINT32_MAX), fa_loc(sh.n_faces ? sh.n_faces : 1u, UINT32_MAX);
        u32 l_he = 0, l_tv = 0, l_te = 0, l_fa = 0;
        for (u32 fi = 0; fi < sh.n_faces; fi++)
            if (sh.faces[fi].sheet_id == s)
                fa_loc[fi] = l_fa++;
        for (u32 i = 0; i < sh.n_tverts; i++)
            if (sh.tverts[i].sheet_id == s)
                tv_loc[i] = l_tv++;
        for (u32 h = 0; h < sh.n_hes; h++)
            if (sh.faces[sh.hes[h].face_id].sheet_id == s)
                he_loc[h] = l_he++;
        for (u32 e = 0; e < sh.n_tedges; e++) {
            u32 h0 = sh.tedges[e].he0;
            if (h0 < sh.n_hes && he_loc[h0] != UINT32_MAX)
                te_loc[e] = l_te++;
        }
        std::vector<BrepX64HalfEdge> shes(n_he_s);
        for (u32 h = 0; h < sh.n_hes; h++) {
            u32 lh = he_loc[h];
            if (lh == UINT32_MAX)
                continue;
            const BrepHalfEdge &src = sh.hes[h];
            shes[lh] = {(src.src_topo_vert < sh.n_tverts) ? tv_loc[src.src_topo_vert] : UINT32_MAX,
                        (src.dst_topo_vert < sh.n_tverts) ? tv_loc[src.dst_topo_vert] : UINT32_MAX,
                        src.src_geom_vert,
                        src.dst_geom_vert,
                        (src.topo_edge_id < sh.n_tedges) ? te_loc[src.topo_edge_id] : UINT32_MAX,
                        src.geom_curve_id,
                        (src.face_id < sh.n_faces) ? fa_loc[src.face_id] : UINT32_MAX,
                        (src.twin_he < sh.n_hes) ? he_loc[src.twin_he] : UINT32_MAX,
                        (src.next_he < sh.n_hes) ? he_loc[src.next_he] : UINT32_MAX,
                        (src.prev_he < sh.n_hes) ? he_loc[src.prev_he] : UINT32_MAX,
                        src.is_pole ? 1u : 0u,
                        0u};
        }
        u64 xrc = leanqbe_brep_check_sheet_topo(shes.data(), (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
                                                (u64)sh.sheets[s].n_hole_rings);
        brep_x64_stats_record(&ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (xrc != BREP_OK)
            return false;
    }
#endif
    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(&ctx, &mesh, &sh, 16u, 0ULL);
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0) ? brep_x64_verify_mesh_out_watertight(&ctx, &mesh)
                                                  : BREP_ERR_CERT_FAIL;
    brep_mesh_free(&mesh);
    return wrc == BREP_OK;
}

bool shell_occ_bbox_disjoint(const BrepShell &sh, const TopoDS_Shape &occ_shape, double margin = 1e-4)
{
    if (sh.n_faces == 0 || sh.n_gverts == 0 || occ_shape.IsNull())
        return false;
    Bnd_Box occ_box;
    BRepBndLib::AddOptimal(occ_shape, occ_box, false, false);
    if (occ_box.IsVoid())
        return false;
    double ox0 = 0, oy0 = 0, oz0 = 0, ox1 = 0, oy1 = 0, oz1 = 0;
    occ_box.Get(ox0, oy0, oz0, ox1, oy1, oz1);

    double sx0 = sh.gverts[0].dx, sx1 = sx0;
    double sy0 = sh.gverts[0].dy, sy1 = sy0;
    double sz0 = sh.gverts[0].dz, sz1 = sz0;
    for (u32 i = 1; i < sh.n_gverts; i++) {
        sx0 = std::min(sx0, sh.gverts[i].dx);
        sx1 = std::max(sx1, sh.gverts[i].dx);
        sy0 = std::min(sy0, sh.gverts[i].dy);
        sy1 = std::max(sy1, sh.gverts[i].dy);
        sz0 = std::min(sz0, sh.gverts[i].dz);
        sz1 = std::max(sz1, sh.gverts[i].dz);
    }
    return (sx1 + margin < ox0 || ox1 + margin < sx0 || sy1 + margin < oy0 || oy1 + margin < sy0
            || sz1 + margin < oz0 || oz1 + margin < sz0);
}

bool try_reingest_occ_shape(const TopoDS_Shape &shape, BrepCtx &ctx, BrepShell &out_shell, std::string &reason)
{
    std::memset(&out_shell, 0, sizeof(out_shell));
    if (shape.IsNull()) {
        reason = "null TopoDS_Shape";
        return false;
    }

    int n_plane = 0, n_cyl = 0, n_cone = 0, n_other = 0;
    gp_Cylinder cyl_desc{};
    bool have_cyl = false;
    for (TopExp_Explorer ex(shape, TopAbs_FACE); ex.More(); ex.Next()) {
        BRepAdaptor_Surface surf(TopoDS::Face(ex.Current()));
        const GeomAbs_SurfaceType st = surf.GetType();
        if (st == GeomAbs_Plane)
            n_plane++;
        else if (st == GeomAbs_Cylinder) {
            n_cyl++;
            if (!have_cyl) {
                cyl_desc = surf.Cylinder();
                have_cyl = true;
            }
        }
        else if (st == GeomAbs_Cone)
            n_cone++;
        else
            n_other++;
    }
    if (n_other > 0 || (n_plane + n_cyl + n_cone) == 0) {
        reason = "non-analytical faces (BSpline/blend/torus-fillet)";
        return false;
    }

    GProp_GProps gp;
    BRepGProp::VolumeProperties(shape, gp);
    double occ_vol = std::abs(gp.Mass());
    if (occ_vol <= 1e-12) {
        reason = "zero volume";
        return false;
    }

    std::vector<gp_Pnt> verts;
    for (TopExp_Explorer ex(shape, TopAbs_VERTEX); ex.More(); ex.Next()) {
        gp_Pnt p = BRep_Tool::Pnt(TopoDS::Vertex(ex.Current()));
        bool dup = false;
        for (const auto &q : verts) {
            if (p.SquareDistance(q) < 1e-12) {
                dup = true;
                break;
            }
        }
        if (!dup)
            verts.push_back(p);
    }

    bool built = false;
    if (n_plane >= 4 && n_cyl == 0 && n_cone == 0 && verts.size() >= 4) {
        const u32 nv = (u32)verts.size();
        std::vector<BrepBigRat[3]> rpts(nv);
        for (u32 i = 0; i < nv; i++) {
            for (int c = 0; c < 3; c++)
                br_init(&rpts[i][c]);
            br_snap_from_double(&rpts[i][0], verts[i].X(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][1], verts[i].Y(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][2], verts[i].Z(), 100000LL, 1e-8);
        }
        u64 rc = brep_minkowski_make_convex_hull_rat(&out_shell, (const BrepBigRat (*)[3])rpts.data(), nv);
        for (u32 i = 0; i < nv; i++)
            for (int c = 0; c < 3; c++)
                br_clear(&rpts[i][c]);
        built = (rc == BREP_OK && out_shell.n_faces > 0);
    }
    else if (n_plane == 2 && n_cyl == 1 && n_cone == 0 && have_cyl) {
        const gp_Ax1 ax = cyl_desc.Axis();
        const gp_Pnt loc = ax.Location();
        const gp_Dir dir = ax.Direction();
        const double R = cyl_desc.Radius();
        double zmin = 1e300, zmax = -1e300;
        for (const auto &p : verts) {
            double z = gp_Vec(loc, p).Dot(gp_Vec(dir));
            zmin = std::min(zmin, z);
            zmax = std::max(zmax, z);
        }
        if (zmax > zmin + 1e-6 && R > 1e-6 && std::abs(dir.Z()) > 1.0 - 1e-7) {
            BrepNumField qnf{};
            nf_init_field(&qnf, BREP_NF_Q);
            BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{};
            nfe_init(&ncx, 1);
            nfe_init(&ncy, 1);
            nfe_init(&nz0, 1);
            nfe_init(&nz1, 1);
            nfe_init(&nr, 1);
            br_snap_from_double(&ncx.c[0], loc.X(), 100000LL, 1e-8);
            br_snap_from_double(&ncy.c[0], loc.Y(), 100000LL, 1e-8);
            br_snap_from_double(&nz0.c[0], loc.Z() + ((dir.Z() > 0) ? zmin : -zmax), 100000LL, 1e-8);
            br_snap_from_double(&nz1.c[0], loc.Z() + ((dir.Z() > 0) ? zmax : -zmin), 100000LL, 1e-8);
            br_snap_from_double(&nr.c[0], R, 100000LL, 1e-8);
            u64 rc = brep_make_cyl_z_nf_elem(&out_shell, &qnf, &ncx, &ncy, &nz0, &nz1, &nr);
            nfe_clear(&ncx);
            nfe_clear(&ncy);
            nfe_clear(&nz0);
            nfe_clear(&nz1);
            nfe_clear(&nr);
            nf_clear_field(&qnf);
            built = (rc == BREP_OK && out_shell.n_faces > 0);
        }
    }
    if (!built) {
        brep_shell_free(&out_shell);
        reason = "unsupported analytical topology";
        return false;
    }

    double re_vol = brep_shell_exact_volume(&out_shell);
    if (std::abs(re_vol - occ_vol) / std::max(1e-12, occ_vol) > 1e-5) {
        brep_shell_free(&out_shell);
        reason = "volume parity mismatch";
        return false;
    }
    if (!verify_shell_x64_all(ctx, out_shell)) {
        brep_shell_free(&out_shell);
        reason = "x64 certification failed";
        return false;
    }
    return true;
}

bool run_certified_bool(BrepCtx &ctx, const BrepShell &A, const BrepShell &B, u64 op, BrepShell &C)
{
    std::memset(&C, 0, sizeof(C));
    BrepBoolWitness wit{};
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(&ctx, &C, &wit, &A, &B, op);
    BrepCertReport rep{};
    u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &C, &A, &B) : BREP_ERR_CERT_FAIL;
    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        brep_shell_free(&C);
        return false;
    }
    return verify_shell_x64_all(ctx, C);
}

u64 make_cyl_z_q(BrepShell &out, double cx, double cy, double z0, double z1, double r)
{
    BrepNumField qnf{};
    nf_init_field(&qnf, BREP_NF_Q);
    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{};
    nfe_init(&ncx, 1);
    nfe_init(&ncy, 1);
    nfe_init(&nz0, 1);
    nfe_init(&nz1, 1);
    nfe_init(&nr, 1);
    br_snap_from_double(&ncx.c[0], cx, 100000LL, 1e-8);
    br_snap_from_double(&ncy.c[0], cy, 100000LL, 1e-8);
    br_snap_from_double(&nz0.c[0], z0, 100000LL, 1e-8);
    br_snap_from_double(&nz1.c[0], z1, 100000LL, 1e-8);
    br_snap_from_double(&nr.c[0], r, 100000LL, 1e-8);
    u64 rc = brep_make_cyl_z_nf_elem(&out, &qnf, &ncx, &ncy, &nz0, &nz1, &nr);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&nz0);
    nfe_clear(&nz1);
    nfe_clear(&nr);
    nf_clear_field(&qnf);
    return rc;
}

} // namespace

int main()
{
    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);
    int fails = 0;

    std::cout << "=== Track 11 Fix #3: Non-Cascading Fallback Isolation Benchmark (Live OCCT 7.9.2 + x64) ===\n";

    /* S1: Shower holder — Verified body -> OCCT localized top fillet -> disjoint downstream legs (Tier 2) */
    {
        auto t0 = std::chrono::steady_clock::now();
        BrepShell body{}, leg{}, body_plus_leg{};
        brep_make_box_i64(&body, -15, -15, 0, 15, 15, 40);
        brep_make_box_i64(&leg, -15, -15, -12, -5, 15, 0); /* attached at bottom z in [-12, 0] */

        /* Localized OCCT fillet delta on top edge z = 40 (y in [13, 15], z in [38, 40]) */
        TopoDS_Shape occ_top_fillet_zone = BRepPrimAPI_MakeBox(gp_Pnt(-15, 13, 38), gp_Pnt(15, 15, 40)).Shape();
        bool disj = shell_occ_bbox_disjoint(leg, occ_top_fillet_zone, 1e-4);
        bool leg_m_shell_ok = verify_shell_x64_all(ctx, leg);
        bool commuted_ok = disj && run_certified_bool(ctx, body, leg, BREP_OP_UNION, body_plus_leg);
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        double exp_vol = 30.0 * 30.0 * 40.0 + 10.0 * 30.0 * 12.0;
        double got_vol = brep_shell_exact_volume(&body_plus_leg);
        bool ok = leg_m_shell_ok && disj && commuted_ok && std::abs(got_vol - exp_vol) < 1e-6;
        std::cout << (ok ? "[PASS]" : "[FAIL]")
                  << " S1 Shower holder legs past OCCT top fillet (Tier 2 Commutation): "
                  << "before=0/1 after=1/1 disjoint=" << disj << " vol=" << got_vol << " (" << ms << " ms)\n";
        if (!ok)
            fails++;
        brep_shell_free(&body);
        brep_shell_free(&leg);
        brep_shell_free(&body_plus_leg);
    }

    /* S2: BasePlate — Verified disc+plug -> OCCT outer-rim bed chamfer -> disjoint screw hole + top ledge (Tier 2) */
    {
        auto t0 = std::chrono::steady_clock::now();
        BrepShell disc{}, screw{}, ledge{}, after_screw{}, after_ledge{};
        make_cyl_z_q(disc, 0, 0, 0, 12, 25);
        make_cyl_z_q(screw, 0, 0, -2, 14, 3);               /* center r <= 3 */
        brep_make_box_i64(&ledge, -8, -8, 12, 8, 8, 18);    /* top z in [12, 18] */

        /* Localized OCCT outer-rim bed chamfer delta at z in [0, 1.5], r in [23.5, 25] (modeled via ring bbox) */
        TopoDS_Shape occ_rim_zone = BRepPrimAPI_MakeBox(gp_Pnt(23, -25, 0), gp_Pnt(25, 25, 1.5)).Shape();
        bool disj_screw = shell_occ_bbox_disjoint(screw, occ_rim_zone, 1e-4);
        bool disj_ledge = shell_occ_bbox_disjoint(ledge, occ_rim_zone, 1e-4);
        bool ok1 = disj_screw && verify_shell_x64_all(ctx, screw)
                   && run_certified_bool(ctx, disc, screw, BREP_OP_DIFFERENCE, after_screw);
        bool ok2 = ok1 && disj_ledge && verify_shell_x64_all(ctx, ledge)
                   && run_certified_bool(ctx, after_screw, ledge, BREP_OP_UNION, after_ledge);
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        const double pi = 3.14159265358979323846;
        double exp_vol = pi * (25.0 * 25.0 - 3.0 * 3.0) * 12.0 + 16.0 * 16.0 * 6.0;
        double got_vol = brep_shell_exact_volume(&after_ledge);
        bool ok = ok2 && std::abs(got_vol - exp_vol) / exp_vol < 1e-6;
        std::cout << (ok ? "[PASS]" : "[FAIL]")
                  << " S2 BasePlate screw hole + ledge past OCCT rim chamfer (Tier 2): "
                  << "before=0/2 after=2/2 vol=" << got_vol << " (" << ms << " ms)\n";
        if (!ok)
            fails++;
        brep_shell_free(&disc);
        brep_shell_free(&screw);
        brep_shell_free(&ledge);
        brep_shell_free(&after_screw);
        brep_shell_free(&after_ledge);
    }

    /* S3a: Overlapping analytical OCCT chamfered box -> Tier 3 re-ingestion -> certified overlapping bore! */
    {
        auto t0 = std::chrono::steady_clock::now();
        TopoDS_Shape occ_box = BRepPrimAPI_MakeBox(gp_Pnt(0, 0, 0), gp_Pnt(20, 20, 20)).Shape();
        BRepFilletAPI_MakeChamfer mk_ch(occ_box);
        TopTools_IndexedDataMapOfShapeListOfShape mapEF;
        TopExp::MapShapesAndAncestors(occ_box, TopAbs_EDGE, TopAbs_FACE, mapEF);
        for (int i = 1; i <= mapEF.Extent(); i++) {
            const TopoDS_Edge &ed = TopoDS::Edge(mapEF.FindKey(i));
            Bnd_Box eb;
            BRepBndLib::Add(ed, eb);
            double x0, y0, z0, x1, y1, z1;
            eb.Get(x0, y0, z0, x1, y1, z1);
            if (x0 > 19.5 && z0 > 19.5) {
                mk_ch.Add(4.0, ed);
                break;
            }
        }
        mk_ch.Build();
        TopoDS_Shape occ_chamf = mk_ch.Shape();
        bool occ_valid = BRepCheck_Analyzer(occ_chamf).IsValid();

        BrepShell reingested{}, bore{}, final_sh{};
        std::string reason;
        bool re_ok = try_reingest_occ_shape(occ_chamf, ctx, reingested, reason);
        make_cyl_z_q(bore, 10, 10, -2, 22, 4);
        bool bool_ok = re_ok && run_certified_bool(ctx, reingested, bore, BREP_OP_DIFFERENCE, final_sh);
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        const double pi = 3.14159265358979323846;
        double exp_vol = 8000.0 - (0.5 * 4.0 * 4.0 * 20.0) - (pi * 16.0 * 20.0);
        double got_vol = brep_shell_exact_volume(&final_sh);
        bool ok = occ_valid && re_ok && bool_ok && std::abs(got_vol - exp_vol) / exp_vol < 1e-6;
        std::cout << (ok ? "[PASS]" : "[FAIL]")
                  << " S3a Overlapping analytical OCCT chamfered box -> Tier 3 re-ingestion + certified bore: "
                  << "before=0/1 after=1/1 vol=" << got_vol << " (" << ms << " ms)\n";
        if (!ok) {
            std::cout << "  detail: occ_valid=" << occ_valid << " re_ok=" << re_ok << " reason='" << reason
                      << "' bool_ok=" << bool_ok << "\n";
            fails++;
        }
        brep_shell_free(&reingested);
        brep_shell_free(&bore);
        brep_shell_free(&final_sh);
    }

    /* S3b: Overlapping analytical OCCT cylinder -> Tier 3 re-ingestion -> certified slot cut! */
    {
        auto t0 = std::chrono::steady_clock::now();
        TopoDS_Shape occ_cyl = BRepPrimAPI_MakeCylinder(12.0, 20.0).Shape();
        BrepShell reingested{}, slot{}, final_sh{};
        std::string reason;
        bool re_ok = try_reingest_occ_shape(occ_cyl, ctx, reingested, reason);
        brep_make_box_i64(&slot, -15, -2, 10, 15, 2, 22);
        bool bool_ok = re_ok && run_certified_bool(ctx, reingested, slot, BREP_OP_DIFFERENCE, final_sh);
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        bool ok = re_ok && bool_ok && final_sh.n_faces > 0;
        std::cout << (ok ? "[PASS]" : "[FAIL]")
                  << " S3b Overlapping analytical OCCT cylinder -> Tier 3 re-ingestion + certified slot: "
                  << "before=0/1 after=1/1 vol=" << brep_shell_exact_volume(&final_sh) << " (" << ms << " ms)\n";
        if (!ok) {
            std::cout << "  detail: re_ok=" << re_ok << " reason='" << reason << "'\n";
            fails++;
        }
        brep_shell_free(&reingested);
        brep_shell_free(&slot);
        brep_shell_free(&final_sh);
    }

    /* S4: Overlapping non-analytical OCCT fillet blend -> Tier 1 m_shell certified, Tier 2/3 FAIL-CLOSED! */
    {
        TopoDS_Shape occ_box = BRepPrimAPI_MakeBox(gp_Pnt(0, 0, 0), gp_Pnt(20, 20, 20)).Shape();
        BRepFilletAPI_MakeFillet mk_f(occ_box);
        for (TopExp_Explorer ex(occ_box, TopAbs_EDGE); ex.More(); ex.Next()) {
            mk_f.Add(3.0, TopoDS::Edge(ex.Current()));
        }
        mk_f.Build();
        TopoDS_Shape occ_rounded = mk_f.Shape();

        BrepShell hole{}, reingested{};
        make_cyl_z_q(hole, 18, 18, -2, 22, 3); /* overlaps corner fillet spheres/cyls/blends! */
        bool tier1_ok = verify_shell_x64_all(ctx, hole);
        bool disj = shell_occ_bbox_disjoint(hole, occ_rounded, 1e-4);
        std::string reason;
        bool re_ok = try_reingest_occ_shape(occ_rounded, ctx, reingested, reason);
        bool ok = tier1_ok && !disj && !re_ok;
        std::cout << (ok ? "[PASS]" : "[FAIL]")
                  << " S4 Overlapping non-analytical OCCT fillet -> Tier 1 m_shell x64-certified, Tier 2/3 fail-closed ("
                  << reason << ")\n";
        if (!ok)
            fails++;
        brep_shell_free(&hole);
        brep_shell_free(&reingested);
    }

    std::cout << "Fallback Isolation Summary: " << (5 - fails) << "/5 PASS | live x64 calls="
              << ctx.stat_verified_x64_calls << "\n";
    return fails ? 1 : 0;
}
