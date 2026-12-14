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
#include <BRepMesh_IncrementalMesh.hxx>
#include <BRep_Builder.hxx>
#include <BRep_Tool.hxx>
#include <Bnd_Box.hxx>
#include <GCPnts_TangentialDeflection.hxx>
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
#include <Poly.hxx>
#include <Poly_Triangulation.hxx>
#include <Precision.hxx>
#include <ShapeFix_Face.hxx>
#include <ShapeFix_Solid.hxx>
#include <TColgp_Array1OfPnt.hxx>
#include <TopExp_Explorer.hxx>
#include <TopLoc_Location.hxx>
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
#include <gp_Trsf.hxx>
#include <gp_Vec.hxx>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstring>
#include <list>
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

inline double key_to_f64_safe(u64 k)
{
    u64 bits = brep_key_to_f64_bits(k);
    double d = 0.0;
    std::memcpy(&d, &bits, sizeof(double));
    return d;
}

inline bool ivbox3_is_valid(const BrepIvBox3 &b)
{
    return b.xmin_k <= b.xmax_k && b.ymin_k <= b.ymax_k && b.zmin_k <= b.zmax_k;
}

inline bool expand_aabb_pt(bool &have, double &x0, double &y0, double &z0, double &x1, double &y1, double &z1, double x,
                           double y, double z)
{
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(z))
        return false;
    if (!have) {
        x0 = x1 = x;
        y0 = y1 = y;
        z0 = z1 = z;
        have = true;
    }
    else {
        x0 = std::min(x0, x);
        x1 = std::max(x1, x);
        y0 = std::min(y0, y);
        y1 = std::max(y1, y);
        z0 = std::min(z0, z);
        z1 = std::max(z1, z);
    }
    return true;
}

inline bool expand_aabb_ivbox(bool &have, double &x0, double &y0, double &z0, double &x1, double &y1, double &z1,
                              const BrepIvBox3 &b)
{
    if (!ivbox3_is_valid(b))
        return false;
    double bx0 = key_to_f64_safe(b.xmin_k), bx1 = key_to_f64_safe(b.xmax_k);
    double by0 = key_to_f64_safe(b.ymin_k), by1 = key_to_f64_safe(b.ymax_k);
    double bz0 = key_to_f64_safe(b.zmin_k), bz1 = key_to_f64_safe(b.zmax_k);
    return expand_aabb_pt(have, x0, y0, z0, x1, y1, z1, bx0, by0, bz0)
           && expand_aabb_pt(have, x0, y0, z0, x1, y1, z1, bx1, by1, bz1);
}

/* Compute conservative analytical 3D AABB of a BrepShell enclosing ALL curved surfaces
 * (Cayley arcs, tilted cylinders, cones, spheres, tori, hyperboloids via rational Bezier
 * control-net `s.bbox` / `f.bbox` / BVH root `sh.bbox`, plus all vertices & sampled curves). */
bool compute_shell_conservative_aabb(const BrepShell &sh, double &sx0, double &sy0, double &sz0, double &sx1,
                                     double &sy1, double &sz1)
{
    if (sh.n_faces == 0 || sh.n_surfs == 0)
        return false;
    bool have = false;
    if (ivbox3_is_valid(sh.bbox)) {
        if (!expand_aabb_ivbox(have, sx0, sy0, sz0, sx1, sy1, sz1, sh.bbox))
            return false;
    }
    if (sh.n_bvh_nodes > 0 && sh.bvh_nodes && ivbox3_is_valid(sh.bvh_nodes[0].bbox)) {
        if (!expand_aabb_ivbox(have, sx0, sy0, sz0, sx1, sy1, sz1, sh.bvh_nodes[0].bbox))
            return false;
    }
    for (u32 fi = 0; fi < sh.n_faces; fi++) {
        const BrepFace &f = sh.faces[fi];
        if (f.surf_id >= sh.n_surfs)
            return false;
        const BrepSurf &s = sh.surfs[f.surf_id];
        if (ivbox3_is_valid(f.bbox)) {
            if (!expand_aabb_ivbox(have, sx0, sy0, sz0, sx1, sy1, sz1, f.bbox))
                return false;
        }
        if (s.kind != BREP_SURF_PLANE) {
            /* Curved surface MUST carry a valid conservative control-net AABB (fail closed otherwise!) */
            if (!ivbox3_is_valid(s.bbox))
                return false;
            if (!expand_aabb_ivbox(have, sx0, sy0, sz0, sx1, sy1, sz1, s.bbox))
                return false;
        }
        else if (!ivbox3_is_valid(f.bbox) && ivbox3_is_valid(s.bbox)) {
            if (!expand_aabb_ivbox(have, sx0, sy0, sz0, sx1, sy1, sz1, s.bbox))
                return false;
        }
    }
    for (u32 i = 0; i < sh.n_gverts; i++) {
        if (!expand_aabb_pt(have, sx0, sy0, sz0, sx1, sy1, sz1, sh.gverts[i].dx, sh.gverts[i].dy, sh.gverts[i].dz))
            return false;
    }
    for (u32 i = 0; i < sh.n_gcurves; i++) {
        const BrepGeomCurve &gc = sh.gcurves[i];
        if (!gc.pts_xyz)
            continue;
        for (u32 k = 0; k < gc.n_pts; k++) {
            if (!expand_aabb_pt(have, sx0, sy0, sz0, sx1, sy1, sz1, gc.pts_xyz[3 * k], gc.pts_xyz[3 * k + 1],
                                gc.pts_xyz[3 * k + 2]))
                return false;
        }
    }
    return have && sx0 <= sx1 && sy0 <= sy1 && sz0 <= sz1;
}

} // namespace

namespace verified_detail {

bool populate_faces_and_edges_from_occ(const TopoDS_Shape &shape, const Color &color, face::Faces &out_faces,
                                       std::map<unsigned int, std::vector<glm::dvec3>> &out_edges, double &out_volume)
{
    out_faces.clear();
    out_edges.clear();
    out_volume = 0.0;
    if (shape.IsNull())
        return false;

    try {
        GProp_GProps gprops;
        BRepGProp::VolumeProperties(shape, gprops);
        out_volume = gprops.Mass();
        if (!std::isfinite(out_volume) || out_volume <= 1e-12)
            return false;

        BRepMesh_IncrementalMesh mesher(shape, 0.14, false, 0.52359878);
        const face::Color fc(color.r, color.g, color.b);

        for (TopExp_Explorer ex(shape, TopAbs_FACE); ex.More(); ex.Next()) {
            const TopoDS_Face &face = TopoDS::Face(ex.Current());
            TopLoc_Location loc;
            Handle(Poly_Triangulation) tri = BRep_Tool::Triangulation(face, loc);
            if (tri.IsNull() || tri->NbNodes() == 0 || tri->NbTriangles() == 0)
                continue;
            Poly::ComputeNormals(tri);
            const gp_Trsf trsf = loc.Transformation();
            const bool rev = (face.Orientation() == TopAbs_REVERSED);

            out_faces.emplace_back();
            auto &df = out_faces.back();
            df.color = fc;
            df.vertices.reserve((size_t)tri->NbNodes());
            df.normals.reserve((size_t)tri->NbNodes());
            df.triangle_indices.reserve((size_t)tri->NbTriangles());

            for (int i = 1; i <= tri->NbNodes(); i++) {
                gp_Pnt p = tri->Node(i).Transformed(trsf);
                df.vertices.emplace_back((float)p.X(), (float)p.Y(), (float)p.Z());
                const auto n = tri->Normal(i);
                gp_Vec nv(n.X(), n.Y(), n.Z());
                nv.Transform(trsf);
                if (rev)
                    nv.Reverse();
                double mag = nv.Magnitude();
                if (mag > 1e-12)
                    nv /= mag;
                else
                    nv = gp_Vec(0.0, 0.0, 1.0);
                df.normals.emplace_back((float)nv.X(), (float)nv.Y(), (float)nv.Z());
            }
            for (int i = 1; i <= tri->NbTriangles(); i++) {
                int a = 0, b = 0, c = 0;
                tri->Triangle(i).Get(a, b, c);
                if (rev)
                    df.triangle_indices.emplace_back((size_t)(a - 1), (size_t)(c - 1), (size_t)(b - 1));
                else
                    df.triangle_indices.emplace_back((size_t)(a - 1), (size_t)(b - 1), (size_t)(c - 1));
            }
        }

        if (out_faces.empty())
            return false;

        std::list<TopoDS_Shape> seen_edges;
        unsigned int edge_idx = 0;
        for (TopExp_Explorer ex(shape, TopAbs_EDGE); ex.More(); ex.Next(), edge_idx++) {
            TopoDS_Edge edge = TopoDS::Edge(ex.Current());
            bool dup = false;
            for (const auto &prev : seen_edges) {
                if (prev.IsSame(edge)) {
                    dup = true;
                    break;
                }
            }
            if (dup)
                continue;
            seen_edges.push_back(edge);
            BRepAdaptor_Curve curve(edge);
            GCPnts_TangentialDeflection disc(curve, M_PI / 16.0, 1e3);
            if (disc.NbPoints() > 0) {
                auto &poly = out_edges[edge_idx];
                poly.reserve((size_t)disc.NbPoints());
                for (int i = 1; i <= disc.NbPoints(); i++) {
                    const gp_Pnt p = disc.Value(i);
                    poly.emplace_back(p.X(), p.Y(), p.Z());
                }
            }
        }
        return true;
    }
    catch (...) {
        out_faces.clear();
        out_edges.clear();
        out_volume = 0.0;
        return false;
    }
}

} // namespace verified_detail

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
            if (!m_deferred_occ_ops.empty()) {
                /* Fail-closed replay of deferred localized {UNION, DIFFERENCE} OCCT deltas:
                 * NEVER silently drop a deferred op or allow non-commutable INTERSECTION! */
                bool replay_ok = !acc.IsNull();
                for (const auto &dop : m_deferred_occ_ops) {
                    if (!replay_ok || dop.shape.IsNull() || !verified_detail::is_commutable_op(dop.op)) {
                        replay_ok = false;
                        break;
                    }
                    try {
                        if (dop.op == IGroupSolidModel::Operation::UNION) {
                            BRepAlgoAPI_Fuse op(acc, dop.shape);
                            if (!op.IsDone() || op.Shape().IsNull()) {
                                replay_ok = false;
                                break;
                            }
                            acc = op.Shape();
                        }
                        else {
                            BRepAlgoAPI_Cut op(acc, dop.shape);
                            if (!op.IsDone() || op.Shape().IsNull()) {
                                replay_ok = false;
                                break;
                            }
                            acc = op.Shape();
                        }
                    }
                    catch (...) {
                        replay_ok = false;
                        break;
                    }
                }
                if (!replay_ok || acc.IsNull() || !BRepCheck_Analyzer(acc).IsValid())
                    acc = TopoDS_Shape();
            }
            m_occ_shape_acc = acc;
        }
        m_occ_shape_acc_built = true;
    }
    return m_occ_shape_acc;
}

bool SolidModelVerified::shell_occ_bbox_disjoint(const BrepShell &sh, const TopoDS_Shape &occ_shape, double margin)
{
    if (occ_shape.IsNull())
        return false;
    double sx0 = 0, sy0 = 0, sz0 = 0, sx1 = 0, sy1 = 0, sz1 = 0;
    if (!compute_shell_conservative_aabb(sh, sx0, sy0, sz0, sx1, sy1, sz1))
        return false;

    Bnd_Box occ_box;
    BRepBndLib::AddOptimal(occ_shape, occ_box, false, false);
    if (occ_box.IsVoid() || occ_box.IsOpen())
        return false;
    double ox0 = 0, oy0 = 0, oz0 = 0, ox1 = 0, oy1 = 0, oz1 = 0;
    occ_box.Get(ox0, oy0, oz0, ox1, oy1, oz1);
    if (!std::isfinite(ox0) || !std::isfinite(oy0) || !std::isfinite(oz0) || !std::isfinite(ox1)
        || !std::isfinite(oy1) || !std::isfinite(oz1))
        return false;

    const double diag = std::hypot(sx1 - sx0, std::hypot(sy1 - sy0, sz1 - sz0));
    const double eff_margin = std::max(0.0, margin) + 1e-6 * std::max(1.0, diag);
    return (sx1 + eff_margin < ox0 || ox1 + eff_margin < sx0 || sy1 + eff_margin < oy0 || oy1 + eff_margin < sy0
            || sz1 + eff_margin < oz0 || oz1 + eff_margin < sz0);
}

bool SolidModelVerified::occ_shapes_bbox_disjoint(const TopoDS_Shape &a, const TopoDS_Shape &b, double margin)
{
    if (a.IsNull() || b.IsNull())
        return false;
    Bnd_Box ba, bb;
    BRepBndLib::AddOptimal(a, ba, false, false);
    BRepBndLib::AddOptimal(b, bb, false, false);
    if (ba.IsVoid() || ba.IsOpen() || bb.IsVoid() || bb.IsOpen())
        return false;
    double ax0 = 0, ay0 = 0, az0 = 0, ax1 = 0, ay1 = 0, az1 = 0;
    double bx0 = 0, by0 = 0, bz0 = 0, bx1 = 0, by1 = 0, bz1 = 0;
    ba.Get(ax0, ay0, az0, ax1, ay1, az1);
    bb.Get(bx0, by0, bz0, bx1, by1, bz1);
    if (!std::isfinite(ax0) || !std::isfinite(ay0) || !std::isfinite(az0) || !std::isfinite(ax1)
        || !std::isfinite(ay1) || !std::isfinite(az1) || !std::isfinite(bx0) || !std::isfinite(by0)
        || !std::isfinite(bz0) || !std::isfinite(bx1) || !std::isfinite(by1) || !std::isfinite(bz1))
        return false;
    const double diag = std::max(std::hypot(ax1 - ax0, std::hypot(ay1 - ay0, az1 - az0)),
                                 std::hypot(bx1 - bx0, std::hypot(by1 - by0, bz1 - bz0)));
    const double eff_margin = std::max(0.0, margin) + 1e-6 * std::max(1.0, diag);
    return (ax1 + eff_margin < bx0 || bx1 + eff_margin < ax0 || ay1 + eff_margin < by0 || by1 + eff_margin < ay0
            || az1 + eff_margin < bz0 || bz1 + eff_margin < az0);
}

bool SolidModelVerified::try_reingest_occ_shape(const TopoDS_Shape &shape, BrepCtx &ctx, BrepShell &out_shell,
                                                std::string &reason)
{
    std::memset(&out_shell, 0, sizeof(out_shell));
    if (shape.IsNull()) {
        reason = "null TopoDS_Shape";
        return false;
    }

    /* 0. Require a single valid TopAbs_SOLID with a single outer shell (fail closed on compounds/invalid shapes) */
    int n_solids = 0, n_shells = 0;
    for (TopExp_Explorer ex(shape, TopAbs_SOLID); ex.More(); ex.Next())
        n_solids++;
    for (TopExp_Explorer ex(shape, TopAbs_SHELL); ex.More(); ex.Next())
        n_shells++;
    if (n_solids != 1 || n_shells != 1) {
        reason = "TopoDS_Shape must contain exactly one TopAbs_SOLID and one TopAbs_SHELL";
        return false;
    }
    if (!BRepCheck_Analyzer(shape).IsValid()) {
        reason = "TopoDS_Shape failed OCCT BRepCheck_Analyzer";
        return false;
    }

    GProp_GProps gprops;
    BRepGProp::VolumeProperties(shape, gprops);
    const double occ_vol = gprops.Mass();
    if (!std::isfinite(occ_vol) || occ_vol <= 1e-12) {
        reason = "zero or negative-volume TopoDS_Shape";
        return false;
    }

    /* 1. Audit ALL faces in TopoDS_Shape: reject any non-analytical (BSpline/Bezier/Offset/Other) face fail-closed! */
    struct PlaneInfo {
        gp_Pnt loc;
        gp_Dir out_n;
    };
    int n_plane = 0, n_cyl = 0, n_cone = 0, n_other = 0;
    std::vector<PlaneInfo> planes;
    gp_Cylinder cyl_desc{};
    double cyl_u_span = 0.0;
    bool have_cyl = false;
    double cyl_zmin = 1e300, cyl_zmax = -1e300;
    std::vector<gp_Pnt> unique_verts;

    for (TopExp_Explorer ex(shape, TopAbs_FACE); ex.More(); ex.Next()) {
        const TopoDS_Face &face = TopoDS::Face(ex.Current());
        BRepAdaptor_Surface surf(face);
        const GeomAbs_SurfaceType st = surf.GetType();
        if (st == GeomAbs_Plane) {
            n_plane++;
            const gp_Pln pln = surf.Plane();
            gp_Dir pn = pln.Axis().Direction();
            if (face.Orientation() == TopAbs_REVERSED)
                pn.Reverse();
            planes.push_back({pln.Location(), pn});
        }
        else if (st == GeomAbs_Cylinder) {
            n_cyl++;
            if (!have_cyl) {
                cyl_desc = surf.Cylinder();
                cyl_u_span = std::abs(surf.LastUParameter() - surf.FirstUParameter());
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
        /* Explicit supporting-hyperplane convexity audit: for EVERY planar face, ALL vertices must
         * lie on ONE side of its plane (independent of OCCT face/shell normal sign convention!).
         * Blocks small non-convex notches (even < 1e-6 vol) from ever being silently convex-hulled. */
        double scale = 1.0;
        for (const auto &p : unique_verts) {
            scale = std::max({scale, std::abs(p.X()), std::abs(p.Y()), std::abs(p.Z())});
        }
        const double plane_eps = 1e-6 * scale;
        bool is_convex = true;
        for (const auto &pl : planes) {
            bool has_pos = false;
            bool has_neg = false;
            for (const auto &v : unique_verts) {
                const double sd = gp_Vec(pl.loc, v).Dot(gp_Vec(pl.out_n));
                if (sd > plane_eps)
                    has_pos = true;
                else if (sd < -plane_eps)
                    has_neg = true;
                if (has_pos && has_neg) {
                    is_convex = false;
                    break;
                }
            }
            if (!is_convex)
                break;
        }
        if (!is_convex) {
            reason = "planar TopoDS_Shape is non-convex (reflex face/notch rejected fail-closed)";
            return false;
        }

        const u32 nv = (u32)unique_verts.size();
        static_assert(sizeof(std::array<BrepBigRat, 3>) == sizeof(BrepBigRat[3]),
                      "std::array<BrepBigRat, 3> must match BrepBigRat[3] layout");
        std::vector<std::array<BrepBigRat, 3>> rpts(nv);
        for (u32 i = 0; i < nv; i++) {
            for (int c = 0; c < 3; c++)
                br_init(&rpts[i][c]);
            br_snap_from_double(&rpts[i][0], unique_verts[i].X(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][1], unique_verts[i].Y(), 100000LL, 1e-8);
            br_snap_from_double(&rpts[i][2], unique_verts[i].Z(), 100000LL, 1e-8);
        }
        u64 rc = brep_minkowski_make_convex_hull_rat(&out_shell, reinterpret_cast<const BrepBigRat (*)[3]>(rpts.data()),
                                                     nv);
        for (u32 i = 0; i < nv; i++)
            for (int c = 0; c < 3; c++)
                br_clear(&rpts[i][c]);
        /* Require exact face-count bijection (out_shell.n_faces == n_plane) in addition to half-space convexity! */
        if (rc == BREP_OK && out_shell.n_faces == (u32)n_plane) {
            built = true;
        }
        else {
            brep_shell_free(&out_shell);
            reason = "convex hull face count did not match planar TopoDS_Shape face count";
            return false;
        }
    }
    /* 2b. Single analytical right circular cylinder (2 perpendicular planar caps + 1 full cylindrical wall) */
    else if (n_plane == 2 && n_cyl == 1 && n_cone == 0 && have_cyl && planes.size() == 2) {
        const gp_Ax1 ax = cyl_desc.Axis();
        const gp_Pnt loc = ax.Location();
        const gp_Dir dir = ax.Direction();
        const double R = cyl_desc.Radius();
        const bool caps_perp_axis = (std::abs(planes[0].out_n.Dot(dir)) > 1.0 - 1e-7)
                                    && (std::abs(planes[1].out_n.Dot(dir)) > 1.0 - 1e-7);
        const bool full_360 = (std::abs(cyl_u_span - 2.0 * M_PI) < 1e-5);
        for (const auto &p : unique_verts) {
            double z = gp_Vec(loc, p).Dot(gp_Vec(dir));
            cyl_zmin = std::min(cyl_zmin, z);
            cyl_zmax = std::max(cyl_zmax, z);
        }
        if (caps_perp_axis && full_360 && cyl_zmax > cyl_zmin + 1e-6 && R > 1e-6 && std::abs(dir.Z()) > 1.0 - 1e-7) {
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
