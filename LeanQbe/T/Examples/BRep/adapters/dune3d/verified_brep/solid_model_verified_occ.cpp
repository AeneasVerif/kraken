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

#include <BRepAdaptor_Surface.hxx>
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
#include <gp_Dir.hxx>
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
        if (m_has_acc && m_shell_acc.n_faces > 0)
            m_occ_shape_acc = brep_shell_to_occ(m_shell_acc);
        m_occ_shape_acc_built = true;
    }
    return m_occ_shape_acc;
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
