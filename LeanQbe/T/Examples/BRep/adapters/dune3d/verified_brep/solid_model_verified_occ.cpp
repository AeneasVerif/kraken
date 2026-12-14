/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Lazy exact analytical `BrepShell -> TopoDS_Shape` OpenCASCADE interop bridge
 * for `SolidModelVerified` (supports downstream OCCT `GroupFillet`, `GroupChamfer`,
 * `GroupLoft`, `GroupPipe`, `GroupReplicate`, HLR projection, and multi-body STEP).
 */
#include "solid_model_verified_internal.hpp"

extern "C" {
#include "brep_minkowski.h"
#include "brep_profiles.h"
}

#include <BRepAdaptor_Curve.hxx>
#include <BRepAdaptor_Surface.hxx>
#include <BRepAlgoAPI_Common.hxx>
#include <BRepAlgoAPI_Cut.hxx>
#include <BRepAlgoAPI_Fuse.hxx>
#include <BRepBndLib.hxx>
#include <BRepBuilderAPI_MakeEdge.hxx>
#include <BRepBuilderAPI_MakeFace.hxx>
#include <BRepBuilderAPI_MakeSolid.hxx>
#include <BRepBuilderAPI_MakeVertex.hxx>
#include <BRepBuilderAPI_MakeWire.hxx>
#include <BRepBuilderAPI_Sewing.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepClass_FaceClassifier.hxx>
#include <BRepGProp.hxx>
#include <BRep_Builder.hxx>
#include <BRep_Tool.hxx>
#include <Bnd_Box.hxx>
#include <GC_MakeArcOfCircle.hxx>
#include <GProp_GProps.hxx>
#include <GeomAPI_PointsToBSpline.hxx>
#include <GeomAPI_ProjectPointOnSurf.hxx>
#include <Geom_BSplineCurve.hxx>
#include <Geom_Circle.hxx>
#include <Geom_ConicalSurface.hxx>
#include <Geom_CylindricalSurface.hxx>
#include <Geom_Plane.hxx>
#include <Geom_SphericalSurface.hxx>
#include <Geom_ToroidalSurface.hxx>
#include <Geom_TrimmedCurve.hxx>
#include <ShapeFix_Face.hxx>
#include <ShapeFix_Solid.hxx>
#include <TColgp_Array1OfPnt.hxx>
#include <TopExp_Explorer.hxx>
#include <TopoDS.hxx>
#include <TopoDS_Compound.hxx>
#include <TopoDS_Edge.hxx>
#include <TopoDS_Face.hxx>
#include <TopoDS_Shell.hxx>
#include <TopoDS_Solid.hxx>
#include <TopoDS_Vertex.hxx>
#include <TopoDS_Wire.hxx>
#include <gp_Ax3.hxx>
#include <gp_Cone.hxx>
#include <gp_Cylinder.hxx>
#include <gp_Dir.hxx>
#include <gp_Pln.hxx>
#include <gp_Pnt.hxx>
#include <gp_Vec.hxx>

#include <cmath>
#include <vector>

namespace dune3d {

namespace {

bool pts_are_collinear(const gp_Pnt &a, const gp_Pnt &b, const double *pts_xyz, u32 n_pts)
{
    gp_Vec ab(a, b);
    double len = ab.Magnitude();
    if (len < 1e-12)
        return true;
    gp_Dir dir(ab);
    for (u32 k = 1; k + 1 < n_pts; k++) {
        gp_Pnt pk(pts_xyz[3 * k], pts_xyz[3 * k + 1], pts_xyz[3 * k + 2]);
        gp_Vec ap(a, pk);
        double dist = ap.Crossed(gp_Vec(dir)).Magnitude();
        if (dist > 1e-6)
            return false;
    }
    return true;
}

} // namespace

const TopoDS_Shape &SolidModelVerified::get_occ_shape() const
{
    if (!m_occ_shape_built) {
        if (m_has_shell && m_shell.n_faces > 0)
            m_occ_shape = brep_shell_to_occ(m_shell);
        else if (m_has_acc && m_shell_acc.n_faces > 0)
            m_occ_shape = get_occ_shape_acc();
        m_occ_shape_built = true;
    }
    return m_occ_shape;
}

const TopoDS_Shape &SolidModelVerified::get_occ_shape_acc() const
{
    if (!m_occ_shape_acc_built) {
        if (m_has_acc && m_shell_acc.n_faces > 0) {
            TopoDS_Shape acc = brep_shell_to_occ(m_shell_acc);
            /* Replay any deferred localized OCCT deltas carried past commuted disjoint verified features */
            for (const auto &dop : m_deferred_occ_ops) {
                if (acc.IsNull() || dop.shape.IsNull())
                    continue;
                try {
                    if (dop.op == IGroupSolidModel::Operation::UNION) {
                        BRepAlgoAPI_Fuse op(acc, dop.shape);
                        if (op.IsDone() && !op.Shape().IsNull())
                            acc = op.Shape();
                    }
                    else if (dop.op == IGroupSolidModel::Operation::DIFFERENCE) {
                        BRepAlgoAPI_Cut op(acc, dop.shape);
                        if (op.IsDone() && !op.Shape().IsNull())
                            acc = op.Shape();
                    }
                    else if (dop.op == IGroupSolidModel::Operation::INTERSECTION) {
                        BRepAlgoAPI_Common op(acc, dop.shape);
                        if (op.IsDone() && !op.Shape().IsNull())
                            acc = op.Shape();
                    }
                }
                catch (...) {
                }
            }
            m_occ_shape_acc = acc;
        }
        m_occ_shape_acc_built = true;
    }
    return m_occ_shape_acc;
}

bool SolidModelVerified::shell_occ_bbox_disjoint(const BrepShell &sh, const TopoDS_Shape &occ_shape, double margin)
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

bool SolidModelVerified::try_reingest_occ_shape(const TopoDS_Shape &shape, BrepCtx &ctx, BrepShell &out_shell,
                                                std::string &reason)
{
    std::memset(&out_shell, 0, sizeof(out_shell));
    if (shape.IsNull()) {
        reason = "null TopoDS_Shape";
        return false;
    }

    /* 1. Audit ALL faces in TopoDS_Shape: reject any non-analytical (BSpline/Bezier/Offset/Other) face fail-closed! */
    int n_plane = 0, n_cyl = 0, n_cone = 0, n_other = 0;
    gp_Cylinder cyl_desc{};
    bool have_cyl = false;
    double cyl_zmin = 1e300, cyl_zmax = -1e300;
    std::vector<gp_Pnt> unique_verts;

    for (TopExp_Explorer ex(shape, TopAbs_FACE); ex.More(); ex.Next()) {
        const TopoDS_Face &face = TopoDS::Face(ex.Current());
        BRepAdaptor_Surface surf(face);
        const GeomAbs_SurfaceType st = surf.GetType();
        if (st == GeomAbs_Plane) {
            n_plane++;
        }
        else if (st == GeomAbs_Cylinder) {
            n_cyl++;
            if (!have_cyl) {
                cyl_desc = surf.Cylinder();
                have_cyl = true;
            }
        }
        else if (st == GeomAbs_Cone) {
            n_cone++;
        }
        else {
            n_other++;
        }
    }
    if (n_other > 0 || (n_plane + n_cyl + n_cone) == 0) {
        reason = "TopoDS_Shape contains non-analytical BSpline/blend faces";
        return false;
    }

    GProp_GProps gprops;
    BRepGProp::VolumeProperties(shape, gprops);
    const double occ_vol = std::abs(gprops.Mass());
    if (occ_vol <= 1e-12) {
        reason = "zero-volume TopoDS_Shape";
        return false;
    }

    for (TopExp_Explorer ex(shape, TopAbs_VERTEX); ex.More(); ex.Next()) {
        gp_Pnt p = BRep_Tool::Pnt(TopoDS::Vertex(ex.Current()));
        bool dup = false;
        for (const auto &q : unique_verts) {
            if (p.SquareDistance(q) < 1e-12) {
                dup = true;
                break;
            }
        }
        if (!dup)
            unique_verts.push_back(p);
    }

    bool built = false;
    /* 2a. Pure analytical convex polyhedron (all planar faces, e.g. chamfered box/prism/wedge!) */
    if (n_plane >= 4 && n_cyl == 0 && n_cone == 0 && unique_verts.size() >= 4) {
        const u32 nv = (u32)unique_verts.size();
        std::vector<BrepBigRat[3]> rpts(nv);
        for (u32 i = 0; i < nv; i++) {
            for (int c = 0; c < 3; c++)
                br_init(&rpts[i][c]);
            br_snap_from_double(&rpts[i][0], unique_verts[i].X(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][1], unique_verts[i].Y(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][2], unique_verts[i].Z(), 100000LL, 1e-8);
        }
        u64 rc = brep_minkowski_make_convex_hull_rat(&out_shell, (const BrepBigRat (*)[3])rpts.data(), nv);
        for (u32 i = 0; i < nv; i++)
            for (int c = 0; c < 3; c++)
                br_clear(&rpts[i][c]);
        built = (rc == BREP_OK && out_shell.n_faces > 0);
    }
    /* 2b. Single analytical right circular cylinder (2 planar caps + 1 cylindrical wall) */
    else if (n_plane == 2 && n_cyl == 1 && n_cone == 0 && have_cyl) {
        const gp_Ax1 ax = cyl_desc.Axis();
        const gp_Pnt loc = ax.Location();
        const gp_Dir dir = ax.Direction();
        const double R = cyl_desc.Radius();
        for (const auto &p : unique_verts) {
            double z = gp_Vec(loc, p).Dot(gp_Vec(dir));
            cyl_zmin = std::min(cyl_zmin, z);
            cyl_zmax = std::max(cyl_zmax, z);
        }
        if (cyl_zmax > cyl_zmin + 1e-6 && R > 1e-6 && std::abs(dir.Z()) > 1.0 - 1e-7) {
            BrepNumField qnf{};
            nf_init_field(&qnf, BREP_NF_Q);
            BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{};
            brep_common::init_coord_nfe(&ncx, 1, loc.X());
            brep_common::init_coord_nfe(&ncy, 1, loc.Y());
            double z0w = loc.Z() + ((dir.Z() > 0) ? cyl_zmin : -cyl_zmax);
            double z1w = loc.Z() + ((dir.Z() > 0) ? cyl_zmax : -cyl_zmin);
            brep_common::init_coord_nfe(&nz0, 1, z0w);
            brep_common::init_coord_nfe(&nz1, 1, z1w);
            brep_common::init_coord_nfe(&nr, 1, R);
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
        reason = "analytical TopoDS_Shape topology not yet supported by re-ingestor";
        return false;
    }

    /* 3. Strict soundness gate: live x86-64 topology + watertightness + exact volume parity (< 1e-5)! */
    const double re_vol = brep_shell_exact_volume(&out_shell);
    const double rel_err = std::abs(re_vol - occ_vol) / std::max(1e-12, occ_vol);
    if (rel_err > 1e-5) {
        brep_shell_free(&out_shell);
        reason = "re-ingested shell volume diverged from TopoDS_Shape (non-convex or multi-shell)";
        return false;
    }
    if (!verified_detail::verify_shell_sheets_x64(ctx, out_shell)) {
        brep_shell_free(&out_shell);
        reason = "re-ingested shell failed live x86-64 sheet topology check";
        return false;
    }
    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(&ctx, &mesh, &out_shell, 16u, 0ULL);
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0) ? brep_x64_verify_mesh_out_watertight(&ctx, &mesh)
                                                  : BREP_ERR_CERT_FAIL;
    brep_mesh_free(&mesh);
    if (wrc != BREP_OK) {
        brep_shell_free(&out_shell);
        reason = "re-ingested shell failed live x86-64 watertight check";
        return false;
    }
    return true;
}

TopoDS_Shape SolidModelVerified::brep_shell_to_occ(const BrepShell &sh)
{
    if (sh.n_faces == 0 || sh.n_gverts == 0 || sh.n_hes == 0)
        return TopoDS_Shape();

    /* 1. One unique TopoDS_Vertex per canonical GeomVert (0-epsilon shared vertices) */
    std::vector<TopoDS_Vertex> v_occ(sh.n_gverts);
    for (u32 i = 0; i < sh.n_gverts; i++) {
        v_occ[i] = BRepBuilderAPI_MakeVertex(gp_Pnt(sh.gverts[i].dx, sh.gverts[i].dy, sh.gverts[i].dz)).Vertex();
    }

    /* 2. One unique TopoDS_Edge per non-pole canonical GeomCurve */
    std::vector<TopoDS_Edge> e_occ(sh.n_gcurves);
    std::vector<bool> e_valid(sh.n_gcurves, false);
    for (u32 i = 0; i < sh.n_gcurves; i++) {
        const BrepGeomCurve &gc = sh.gcurves[i];
        if (gc.is_pole || gc.v_start >= sh.n_gverts || gc.v_end >= sh.n_gverts)
            continue;
        gp_Pnt pa(sh.gverts[gc.v_start].dx, sh.gverts[gc.v_start].dy, sh.gverts[gc.v_start].dz);
        gp_Pnt pb(sh.gverts[gc.v_end].dx, sh.gverts[gc.v_end].dy, sh.gverts[gc.v_end].dz);
        const TopoDS_Vertex &va = v_occ[gc.v_start];
        const TopoDS_Vertex &vb = v_occ[gc.v_end];

        try {
            if (!gc.pts_xyz || gc.n_pts <= 2u || pts_are_collinear(pa, pb, gc.pts_xyz, gc.n_pts)) {
                if (pa.Distance(pb) < 1e-9)
                    continue;
                BRepBuilderAPI_MakeEdge me(va, vb);
                if (me.IsDone()) {
                    e_occ[i] = me.Edge();
                    e_valid[i] = true;
                }
            }
            else {
                /* Try exact analytical circular arc via 3 points (p_start, p_mid, p_end) */
                bool built_circle = false;
                u32 mid_idx = gc.n_pts / 2u;
                gp_Pnt pm(gc.pts_xyz[3 * mid_idx], gc.pts_xyz[3 * mid_idx + 1], gc.pts_xyz[3 * mid_idx + 2]);
                if (pa.Distance(pb) > 1e-9 && pa.Distance(pm) > 1e-9 && pb.Distance(pm) > 1e-9) {
                    GC_MakeArcOfCircle mk_arc(pa, pm, pb);
                    if (mk_arc.IsDone()) {
                        Handle(Geom_TrimmedCurve) tc = mk_arc.Value();
                        Handle(Geom_Circle) gc_circ = Handle(Geom_Circle)::DownCast(tc->BasisCurve());
                        if (!gc_circ.IsNull()) {
                            const gp_Circ circ = gc_circ->Circ();
                            const gp_Ax1 ax = circ.Axis();
                            const double R = circ.Radius();
                            bool all_on_circle = true;
                            for (u32 k = 0; k < gc.n_pts; k++) {
                                gp_Pnt pk(gc.pts_xyz[3 * k], gc.pts_xyz[3 * k + 1], gc.pts_xyz[3 * k + 2]);
                                gp_Vec d(circ.Location(), pk);
                                double axial = std::abs(d.Dot(gp_Vec(ax.Direction())));
                                double radial = (d - axial * gp_Vec(ax.Direction())).Magnitude();
                                if (axial > 1e-4 || std::abs(radial - R) > 1e-4) {
                                    all_on_circle = false;
                                    break;
                                }
                            }
                            if (all_on_circle) {
                                BRepBuilderAPI_MakeEdge me(tc, va, vb);
                                if (me.IsDone()) {
                                    e_occ[i] = me.Edge();
                                    e_valid[i] = true;
                                    built_circle = true;
                                }
                            }
                        }
                    }
                }
                if (!built_circle) {
                    /* General smooth intersection curve -> BSpline through exact sampled polyline */
                    TColgp_Array1OfPnt pts(1, (Standard_Integer)gc.n_pts);
                    pts.SetValue(1, pa);
                    for (u32 k = 1; k + 1 < gc.n_pts; k++) {
                        pts.SetValue((Standard_Integer)k + 1,
                                     gp_Pnt(gc.pts_xyz[3 * k], gc.pts_xyz[3 * k + 1], gc.pts_xyz[3 * k + 2]));
                    }
                    pts.SetValue((Standard_Integer)gc.n_pts, pb);
                    GeomAPI_PointsToBSpline approx(pts, 3, 8, GeomAbs_C2, 1e-5);
                    if (approx.IsDone()) {
                        BRepBuilderAPI_MakeEdge me(approx.Curve(), va, vb);
                        if (me.IsDone()) {
                            e_occ[i] = me.Edge();
                            e_valid[i] = true;
                        }
                    }
                }
            }
        }
        catch (...) {
            e_valid[i] = false;
        }
    }

    /* 3. Build analytical TopoDS_Face for each BrepFace, grouped by BrepSheet */
    std::vector<std::vector<TopoDS_Face>> sheet_faces(sh.n_sheets ? sh.n_sheets : 1u);
    std::vector<uint8_t> he_vis(sh.n_hes, 0);

    for (u32 fi = 0; fi < sh.n_faces; fi++) {
        const BrepFace &f = sh.faces[fi];
        if (f.surf_id >= sh.n_surfs)
            continue;
        const BrepSurf &s = sh.surfs[f.surf_id];
        const glm::dvec3 o = verified_detail::nfv3_to_dvec3(sh.nf, s.origin);
        const glm::dvec3 e1 = verified_detail::nfv3_to_dvec3(sh.nf, s.e1);
        const glm::dvec3 e2 = verified_detail::nfv3_to_dvec3(sh.nf, s.e2);
        const glm::dvec3 ax_raw = verified_detail::nfv3_to_dvec3(sh.nf, s.axis);
        const glm::dvec3 wit3 = verified_detail::nfv3_to_dvec3(sh.nf, f.wit_pt3);
        const glm::dvec3 exp_n = verified_detail::expected_outward_normal(sh.nf, s, f.orient, wit3);

        if (glm::length(ax_raw) < 1e-12 || glm::length(e1) < 1e-12)
            continue;
        glm::dvec3 ax = glm::normalize(ax_raw);
        glm::dvec3 u1 = glm::normalize(e1);
        glm::dvec3 u2 = (glm::length(e2) > 1e-12) ? glm::normalize(e2) : glm::normalize(glm::cross(ax, u1));

        Handle(Geom_Surface) gsurf;
        if (s.kind == BREP_SURF_PLANE) {
            glm::dvec3 pn = glm::normalize(exp_n);
            glm::dvec3 px = u1 - glm::dot(u1, pn) * pn;
            if (glm::length(px) < 1e-9) {
                glm::dvec3 ref = (std::abs(pn.x) < 0.9) ? glm::dvec3(1, 0, 0) : glm::dvec3(0, 1, 0);
                px = glm::cross(pn, ref);
            }
            px = glm::normalize(px);
            gp_Ax3 ax3(gp_Pnt(o.x, o.y, o.z), gp_Dir(pn.x, pn.y, pn.z), gp_Dir(px.x, px.y, px.z));
            gsurf = new Geom_Plane(ax3);
        }
        else {
            /* Rotate periodic surface X-ref by -45 deg (u1 - u2) so 90-deg quadrant stays away from U=0/2pi seam */
            glm::dvec3 ax_dir = ax;
            if (glm::dot(glm::cross(u1, u2), ax_dir) < 0.0)
                ax_dir = -ax_dir;
            glm::dvec3 xref = u1 - u2;
            xref -= glm::dot(xref, ax_dir) * ax_dir;
            if (glm::length(xref) < 1e-9)
                xref = u1;
            xref = glm::normalize(xref);
            gp_Ax3 ax3(gp_Pnt(o.x, o.y, o.z), gp_Dir(ax_dir.x, ax_dir.y, ax_dir.z),
                       gp_Dir(xref.x, xref.y, xref.z));
            if (s.kind == BREP_SURF_CYLINDER) {
                gsurf = new Geom_CylindricalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major));
            }
            else if (s.kind == BREP_SURF_SPHERE) {
                gsurf = new Geom_SphericalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major));
            }
            else if (s.kind == BREP_SURF_CONE) {
                double ang = std::atan(nfe_to_double(&sh.nf, &s.r_major));
                gsurf = new Geom_ConicalSurface(ax3, ang, 0.0);
            }
            else if (s.kind == BREP_SURF_TORUS) {
                gsurf = new Geom_ToroidalSurface(ax3, nfe_to_double(&sh.nf, &s.r_major),
                                                 nfe_to_double(&sh.nf, &s.r_minor));
            }
            else {
                continue;
            }
        }

        /* Extract outer wire and hole wires from sh.hes */
        std::vector<TopoDS_Wire> outer_wires;
        std::vector<TopoDS_Wire> hole_wires;
        for (u32 h = 0; h < sh.n_hes; h++) {
            if (he_vis[h] || sh.hes[h].face_id != fi)
                continue;
            bool is_hole = (sh.hes[h].loop_idx > 0u);
            BRepBuilderAPI_MakeWire mw;
            u32 cur = h, guard = 0;
            u32 added = 0;
            while (cur < sh.n_hes && !he_vis[cur] && guard++ <= sh.n_hes) {
                he_vis[cur] = 1;
                u32 gcid = sh.hes[cur].geom_curve_id;
                if (gcid < sh.n_gcurves && e_valid[gcid]) {
                    const BrepGeomCurve &gc = sh.gcurves[gcid];
                    bool fwd = (sh.hes[cur].src_geom_vert == gc.v_start && sh.hes[cur].dst_geom_vert == gc.v_end);
                    TopoDS_Edge ed = e_occ[gcid];
                    ed.Orientation(fwd ? TopAbs_FORWARD : TopAbs_REVERSED);
                    mw.Add(ed);
                    added++;
                }
                cur = sh.hes[cur].next_he;
                if (cur == h)
                    break;
            }
            if (added > 0 && mw.IsDone()) {
                if (is_hole)
                    hole_wires.push_back(mw.Wire());
                else
                    outer_wires.push_back(mw.Wire());
            }
        }
        if (outer_wires.empty())
            continue;

        try {
            TopoDS_Wire ow = outer_wires.front();
            BRepBuilderAPI_MakeFace mf(gsurf, ow, /*Inside=*/true);
            if (!mf.IsDone())
                continue;
            TopoDS_Face face = mf.Face();

            /* Validate outer wire trim domain using the exact interior witness f.wit_pt3 */
            gp_Pnt wp(wit3.x, wit3.y, wit3.z);
            {
                ShapeFix_Face sff(face);
                sff.FixOrientation();
                sff.Perform();
                face = sff.Face();
                BRepClass_FaceClassifier fc(face, wp, 1e-4);
                if (fc.State() == TopAbs_OUT) {
                    BRepBuilderAPI_MakeFace mf2(gsurf, TopoDS::Wire(ow.Reversed()), true);
                    if (mf2.IsDone()) {
                        face = mf2.Face();
                        ShapeFix_Face sff2(face);
                        sff2.Perform();
                        face = sff2.Face();
                    }
                }
            }

            /* Add hole wires and let ShapeFix_Face enforce proper inner orientation */
            if (!hole_wires.empty()) {
                BRepBuilderAPI_MakeFace mf_holes(face);
                for (const auto &hw : hole_wires) {
                    mf_holes.Add(hw);
                }
                if (mf_holes.IsDone()) {
                    face = mf_holes.Face();
                    ShapeFix_Face sff(face);
                    sff.FixOrientation();
                    sff.Perform();
                    face = sff.Face();
                }
            }

            /* Ensure face outward normal matches BrepFace outward normal at f.wit_pt3 */
            {
                GeomAPI_ProjectPointOnSurf proj(wp, gsurf);
                if (proj.NbPoints() > 0) {
                    Standard_Real u = 0.0, v = 0.0;
                    proj.LowerDistanceParameters(u, v);
                    gp_Pnt sp;
                    gp_Vec du, dv;
                    gsurf->D1(u, v, sp, du, dv);
                    gp_Vec n_occt = du.Crossed(dv);
                    if (face.Orientation() == TopAbs_REVERSED)
                        n_occt.Reverse();
                    if (n_occt.Magnitude() > 1e-12) {
                        double dot = n_occt.X() * exp_n.x + n_occt.Y() * exp_n.y + n_occt.Z() * exp_n.z;
                        if (dot < 0.0)
                            face.Reverse();
                    }
                }
            }

            u32 sid = (f.sheet_id < sheet_faces.size()) ? f.sheet_id : 0u;
            sheet_faces[sid].push_back(face);
        }
        catch (...) {
        }
    }

    /* 4. Sew each sheet into a watertight TopoDS_Shell -> TopoDS_Solid */
    std::vector<TopoDS_Shell> outer_shells;
    std::vector<TopoDS_Shell> cavity_shells;
    for (u32 s = 0; s < sheet_faces.size(); s++) {
        if (sheet_faces[s].empty())
            continue;
        try {
            BRepBuilderAPI_Sewing sew(1e-4);
            for (const auto &fc : sheet_faces[s])
                sew.Add(fc);
            sew.Perform();
            TopoDS_Shape sewed = sew.SewedShape();
            TopExp_Explorer ex(sewed, TopAbs_SHELL);
            while (ex.More()) {
                TopoDS_Shell sh_occ = TopoDS::Shell(ex.Current());
                if (s < sh.n_sheets && sh.sheets[s].is_cavity)
                    cavity_shells.push_back(sh_occ);
                else
                    outer_shells.push_back(sh_occ);
                ex.Next();
            }
        }
        catch (...) {
        }
    }

    if (outer_shells.empty())
        return TopoDS_Shape();

    if (outer_shells.size() == 1) {
        try {
            BRepBuilderAPI_MakeSolid ms(outer_shells[0]);
            for (const auto &cav : cavity_shells)
                ms.Add(cav);
            if (ms.IsDone()) {
                TopoDS_Solid solid = ms.Solid();
                ShapeFix_Solid sfs(solid);
                sfs.Perform();
                TopoDS_Shape res = sfs.Solid();
                GProp_GProps props;
                BRepGProp::VolumeProperties(res, props);
                if (props.Mass() < 0.0)
                    res.Reverse();
                return res;
            }
        }
        catch (...) {
        }
        return outer_shells[0];
    }

    BRep_Builder builder;
    TopoDS_Compound comp;
    builder.MakeCompound(comp);
    for (const auto &os : outer_shells) {
        try {
            BRepBuilderAPI_MakeSolid ms(os);
            if (ms.IsDone()) {
                TopoDS_Solid solid = ms.Solid();
                ShapeFix_Solid sfs(solid);
                sfs.Perform();
                TopoDS_Shape res = sfs.Solid();
                GProp_GProps props;
                BRepGProp::VolumeProperties(res, props);
                if (props.Mass() < 0.0)
                    res.Reverse();
                builder.Add(comp, res);
            }
            else {
                builder.Add(comp, os);
            }
        }
        catch (...) {
            builder.Add(comp, os);
        }
    }
    return comp;
}

} // namespace dune3d
