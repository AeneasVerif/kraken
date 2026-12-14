/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * occt_hlr_verify.cpp — Portable OCCT 7.9.2 / 8.1.0+ HLR Regression Verifier
 * for T60-T62 (ElCLib::AdjustPeriodic < 1e-7 periodic-sliver -> +2*pi bug).
 *
 * For each case in manifest.json (produced by occt_hlr_regressions_test),
 * tests BOTH:
 *   (A) The LeanQbe exact algebraic B-Rep analytic AP214 STEP solid loaded via
 *       STEPControl_Reader (with BRepCheck_Analyzer + exact 3D volume check),
 *   (B) The canonical single-seam OCCT primitive solid (BRepPrimAPI_Make* with
 *       ref_direction=(1,0,0), seam at u=0 on +X).
 *
 * For each shape and exact rational view direction (vx, vy, vz), runs:
 *   HLRBRep_Algo -> HLRBRep_HLRToShape (VCompound, OutLineVCompound,
 *   HCompound, OutLineHCompound)
 * and checks:
 *   1. Periodic 2D curve parameter spans (zero spans > 2*pi + Precision::PConfusion()
 *      and zero BRepCheck_Analyzer-invalid / spurious wrapped full-period arcs).
 *   2. Downstream 2D planar face building via BOPAlgo_Splitter over VCompound +
 *      OutLineVCompound (handling T-junctions on cylinders, cones, frustums, and
 *      4-quadrant analytic STEP hemispheres), asserting every split face passes
 *      BRepCheck_Analyzer and the summed interior 2D silhouette area matches the
 *      exact analytical projection area within 1e-4 relative error.
 *   3. Direct single-loop wire joining (ShapeAnalysis_FreeBounds::ConnectEdgesToWires
 *      at Precision::Confusion()) + BRepBuilderAPI_MakeFace on top-viewed canonical
 *      hemispheres (T62a, T62c).
 *
 * Modes:
 *   --mode=strict            (default) All checks must pass cleanly (0 spurious
 *                            wrapped edges, 0 invalid edges, valid 2D silhouette
 *                            faces matching exact analytical area on all 14/14).
 *   --mode=detect-stock-bug  Asserts that stock OCCT 7.9.2 / unpatched 8.1.0
 *                            reproduces the exact AdjustPeriodic +2*pi wrap bug
 *                            on T60-T62.
 */

#include <Standard_Version.hxx>
#include <BOPAlgo_Splitter.hxx>
#include <BRepAdaptor_Curve.hxx>
#include <BRepBndLib.hxx>
#include <BRepBuilderAPI_MakeFace.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepGProp.hxx>
#include <BRepLib.hxx>
#include <BRepPrimAPI_MakeCone.hxx>
#include <BRepPrimAPI_MakeCylinder.hxx>
#include <BRepPrimAPI_MakeSphere.hxx>
#include <BRep_Tool.hxx>
#include <Bnd_Box.hxx>
#include <GProp_GProps.hxx>
#include <Geom2d_BSplineCurve.hxx>
#include <Geom2d_Circle.hxx>
#include <Geom2d_Curve.hxx>
#include <Geom2d_Ellipse.hxx>
#include <Geom_Plane.hxx>
#include <HLRAlgo_Projector.hxx>
#include <HLRBRep_Algo.hxx>
#include <HLRBRep_HLRToShape.hxx>
#include <IFSelect_ReturnStatus.hxx>
#include <Precision.hxx>
#include <STEPControl_Reader.hxx>
#include <ShapeAnalysis_FreeBounds.hxx>
#include <TopAbs_ShapeEnum.hxx>
#include <TopExp_Explorer.hxx>
#include <TopoDS.hxx>
#include <TopoDS_Compound.hxx>
#include <TopoDS_Edge.hxx>
#include <TopoDS_Face.hxx>
#include <TopoDS_Shape.hxx>
#include <TopoDS_Wire.hxx>
#include <gp_Ax2.hxx>
#include <gp_Dir.hxx>
#include <gp_Pln.hxx>
#include <gp_Pnt.hxx>

#if OCC_VERSION_HEX >= 0x080000
#include <NCollection_HSequence.hxx>
using ShapeHSeq = NCollection_HSequence<TopoDS_Shape>;
#else
#include <TopTools_HSequenceOfShape.hxx>
using ShapeHSeq = TopTools_HSequenceOfShape;
#endif

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr double kTwoPi = 2.0 * M_PI;

struct HlrCase {
    std::string id;
    std::string kind;
    std::string step_path;
    double r1 = 0.0;
    double r2 = 0.0;
    double h = 0.0;
    double vx = 0.0, vy = 0.0, vz = 1.0;
    double expected_vol = 0.0;
    double expected_area_2d = 0.0;
    int expected_stock_v_spurious = 0;
    int expected_stock_o_spurious = 0;
};

struct CompoundAudit {
    int n_edges = 0;
    int n_periodic_edges = 0;
    int n_wrapped_over_2pi = 0;   /* span > 2*pi + Precision::PConfusion() */
    int n_invalid_edges = 0;      /* !BRepCheck_Analyzer(edge).IsValid() */
    int n_tiny_preserved = 0;     /* 0 < span < 1e-6 && valid (fixed OCCT!) */
    double max_periodic_span = 0.0;
    double min_periodic_span = 1e9;
};

bool extract_json_string(const std::string &obj, const std::string &key, std::string &out) {
    std::string pat = "\"" + key + "\"";
    size_t pos = obj.find(pat);
    if (pos == std::string::npos) return false;
    pos = obj.find(':', pos + pat.size());
    if (pos == std::string::npos) return false;
    pos = obj.find('"', pos + 1);
    if (pos == std::string::npos) return false;
    std::string val;
    for (size_t i = pos + 1; i < obj.size(); i++) {
        if (obj[i] == '\\' && i + 1 < obj.size()) {
            val.push_back(obj[++i]);
        } else if (obj[i] == '"') {
            out = val;
            return true;
        } else {
            val.push_back(obj[i]);
        }
    }
    return false;
}

bool extract_json_number(const std::string &obj, const std::string &key, double &out) {
    std::string pat = "\"" + key + "\"";
    size_t pos = obj.find(pat);
    if (pos == std::string::npos) return false;
    pos = obj.find(':', pos + pat.size());
    if (pos == std::string::npos) return false;
    const char *start = obj.c_str() + pos + 1;
    char *endp = nullptr;
    out = std::strtod(start, &endp);
    return endp != start;
}

bool parse_manifest(const std::string &path, std::vector<HlrCase> &out) {
    std::ifstream ifs(path);
    if (!ifs) {
        std::cerr << "ERROR: cannot open manifest: " << path << "\n";
        return false;
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string text = ss.str();

    size_t arr_pos = text.find("\"cases\"");
    if (arr_pos == std::string::npos) return false;
    size_t cur = text.find('[', arr_pos);
    if (cur == std::string::npos) return false;

    while (true) {
        size_t ob = text.find('{', cur);
        if (ob == std::string::npos) break;
        size_t cb = text.find('}', ob);
        if (cb == std::string::npos) break;
        std::string obj = text.substr(ob, cb - ob + 1);
        HlrCase c;
        double sv = 0.0, so = 0.0;
        if (extract_json_string(obj, "id", c.id) &&
            extract_json_string(obj, "kind", c.kind) &&
            extract_json_string(obj, "step_path", c.step_path) &&
            extract_json_number(obj, "r1", c.r1) &&
            extract_json_number(obj, "r2", c.r2) &&
            extract_json_number(obj, "h", c.h) &&
            extract_json_number(obj, "vx", c.vx) &&
            extract_json_number(obj, "vy", c.vy) &&
            extract_json_number(obj, "vz", c.vz) &&
            extract_json_number(obj, "expected_vol", c.expected_vol) &&
            extract_json_number(obj, "expected_area_2d", c.expected_area_2d) &&
            extract_json_number(obj, "expected_stock_v_spurious", sv) &&
            extract_json_number(obj, "expected_stock_o_spurious", so)) {
            c.expected_stock_v_spurious = static_cast<int>(std::llround(sv));
            c.expected_stock_o_spurious = static_cast<int>(std::llround(so));
            out.push_back(c);
        }
        cur = cb + 1;
    }
    return !out.empty();
}

TopoDS_Shape make_canonical_occt_primitive(const HlrCase &c) {
    gp_Ax2 ax2(gp_Pnt(0.0, 0.0, 0.0), gp_Dir(0.0, 0.0, 1.0), gp_Dir(1.0, 0.0, 0.0));
    if (c.kind == "cylinder") {
        return BRepPrimAPI_MakeCylinder(ax2, c.r1, c.h).Shape();
    } else if (c.kind == "cone") {
        return BRepPrimAPI_MakeCone(ax2, c.r1, 0.0, c.h).Shape();
    } else if (c.kind == "frustum") {
        return BRepPrimAPI_MakeCone(ax2, c.r1, c.r2, c.h).Shape();
    } else if (c.kind == "hemisphere") {
        return BRepPrimAPI_MakeSphere(ax2, c.r1, 0.0, M_PI / 2.0).Shape();
    }
    return TopoDS_Shape();
}

CompoundAudit audit_hlr_compound(const TopoDS_Shape &comp,
                                 const Handle(Geom_Plane) &xy_plane,
                                 const char *label,
                                 bool verbose) {
    CompoundAudit res;
    if (comp.IsNull()) return res;

    for (TopExp_Explorer ex(comp, TopAbs_EDGE); ex.More(); ex.Next()) {
        TopoDS_Edge e = TopoDS::Edge(ex.Current());
        BRepLib::BuildCurve3d(e);
        res.n_edges++;

        bool e_valid = BRepCheck_Analyzer(e).IsValid();
        if (!e_valid) res.n_invalid_edges++;

        double f2d = 0.0, l2d = 0.0;
        Handle(Geom2d_Curve) c2d = BRep_Tool::CurveOnSurface(e, xy_plane, TopLoc_Location(), f2d, l2d);
        double span = 0.0;
        bool is_periodic = false;
        const char *ctype = "other";

        if (!c2d.IsNull()) {
            span = l2d - f2d;
            if (!Handle(Geom2d_Circle)::DownCast(c2d).IsNull()) {
                is_periodic = true; ctype = "Circle2d";
            } else if (!Handle(Geom2d_Ellipse)::DownCast(c2d).IsNull()) {
                is_periodic = true; ctype = "Ellipse2d";
            } else {
                Handle(Geom2d_BSplineCurve) bs = Handle(Geom2d_BSplineCurve)::DownCast(c2d);
                if (!bs.IsNull() && bs->IsPeriodic()) {
                    is_periodic = true; ctype = "PeriodicBSpline2d";
                }
            }
        } else {
            BRepAdaptor_Curve ac(e);
            span = ac.LastParameter() - ac.FirstParameter();
            if (ac.IsPeriodic()) {
                is_periodic = true; ctype = "Periodic3d";
            }
        }

        if (is_periodic) {
            res.n_periodic_edges++;
            if (span > res.max_periodic_span) res.max_periodic_span = span;
            if (span < res.min_periodic_span) res.min_periodic_span = span;
            if (span > kTwoPi + Precision::PConfusion()) {
                res.n_wrapped_over_2pi++;
                if (verbose) {
                    std::printf("    [BUG-WRAP] %s edge #%d (%s): span=%.12f (2*pi + %.3e) valid=%d\n",
                                label, res.n_edges, ctype, span, span - kTwoPi, e_valid ? 1 : 0);
                }
            } else if (span > 0.0 && span < 1e-6 && e_valid) {
                res.n_tiny_preserved++;
            }
        }
    }
    return res;
}

/* Direct single-loop wire joining + MakeFace at Precision::Confusion(). */
double join_direct_wire_face(const TopoDS_Shape &vcomp,
                             const TopoDS_Shape &outcomp,
                             const Handle(Geom_Plane) &xy_plane,
                             int &n_wires_out,
                             int &n_valid_faces_out) {
    Handle(ShapeHSeq) edges = new ShapeHSeq();
    auto collect = [&](const TopoDS_Shape &s) {
        if (s.IsNull()) return;
        for (TopExp_Explorer ex(s, TopAbs_EDGE); ex.More(); ex.Next()) {
            TopoDS_Edge e = TopoDS::Edge(ex.Current());
            BRepLib::BuildCurve3d(e);
            edges->Append(e);
        }
    };
    collect(vcomp);
    collect(outcomp);

    n_wires_out = 0;
    n_valid_faces_out = 0;
    if (edges->IsEmpty()) return -1.0;

    Handle(ShapeHSeq) wires;
#if OCC_VERSION_HEX >= 0x080000
    wires = ShapeAnalysis_FreeBounds::ConnectEdgesToWires(edges, Precision::Confusion(), false);
#else
    ShapeAnalysis_FreeBounds::ConnectEdgesToWires(edges, Precision::Confusion(), false, wires);
#endif
    if (wires.IsNull()) return -1.0;
    n_wires_out = wires->Length();

    double max_area = -1.0;
    gp_Pln pln = xy_plane->Pln();
    for (int i = 1; i <= wires->Length(); i++) {
        TopoDS_Wire w = TopoDS::Wire(wires->Value(i));
        if (!w.Closed()) continue;
        BRepBuilderAPI_MakeFace mf(pln, w, true);
        if (!mf.IsDone()) continue;
        TopoDS_Face f = mf.Face();
        if (!BRepCheck_Analyzer(f).IsValid()) continue;
        GProp_GProps props;
        BRepGProp::SurfaceProperties(f, props);
        double area = std::fabs(props.Mass());
        if (area > 1e-6) {
            n_valid_faces_out++;
            if (area > max_area) max_area = area;
        }
    }
    return max_area;
}

/* Planar face splitting over all visible edges (VCompound + OutLineVCompound),
 * cleanly handling T-junctions on cylinders, cones, frustums, and 4-quadrant STEP shapes.
 * Returns summed area of all valid interior bounded sub-faces (or < 0 on failure). */
double split_visible_silhouette_area(const TopoDS_Shape &vcomp,
                                     const TopoDS_Shape &outcomp,
                                     int &n_inner_faces_out,
                                     int &n_invalid_faces_out) {
    n_inner_faces_out = 0;
    n_invalid_faces_out = 0;

    Bnd_Box bb;
    if (!vcomp.IsNull()) BRepBndLib::Add(vcomp, bb);
    if (!outcomp.IsNull()) BRepBndLib::Add(outcomp, bb);
    if (bb.IsVoid()) return -1.0;

    double x0, y0, z0, x1, y1, z1;
    bb.Get(x0, y0, z0, x1, y1, z1);
    double pad = 0.25 * std::fmax(1.0, std::fmax(x1 - x0, y1 - y0));
    gp_Pln pln(gp_Pnt(0.0, 0.0, 0.0), gp_Dir(0.0, 0.0, 1.0));
    TopoDS_Face frame = BRepBuilderAPI_MakeFace(pln, x0 - pad, x1 + pad, y0 - pad, y1 + pad).Face();

    BOPAlgo_Splitter splitter;
    splitter.SetFuzzyValue(1e-5);
    splitter.AddArgument(frame);
    auto add_edges = [&](const TopoDS_Shape &s) {
        if (s.IsNull()) return;
        for (TopExp_Explorer ex(s, TopAbs_EDGE); ex.More(); ex.Next()) {
            TopoDS_Edge e = TopoDS::Edge(ex.Current());
            BRepLib::BuildCurve3d(e);
            splitter.AddTool(e);
        }
    };
    add_edges(vcomp);
    add_edges(outcomp);
    splitter.Perform();
    if (splitter.HasErrors()) return -2.0;

    TopoDS_Shape res = splitter.Shape();
    double max_f_area = 0.0;
    double total_area = 0.0;
    int nf = 0;
    for (TopExp_Explorer ex(res, TopAbs_FACE); ex.More(); ex.Next()) {
        TopoDS_Face f = TopoDS::Face(ex.Current());
        if (!BRepCheck_Analyzer(f).IsValid()) {
            n_invalid_faces_out++;
            continue;
        }
        GProp_GProps gp;
        BRepGProp::SurfaceProperties(f, gp);
        double a = std::fabs(gp.Mass());
        total_area += a;
        if (a > max_f_area) max_f_area = a;
        nf++;
    }
    n_inner_faces_out = (nf >= 1) ? (nf - 1) : 0;
    return (nf >= 2) ? (total_area - max_f_area) : -1.0;
}

bool check_shape_hlr(const HlrCase &c,
                     const char *source_tag,
                     const TopoDS_Shape &shape,
                     bool strict_mode,
                     bool is_canonical_prim,
                     bool verbose) {
    if (shape.IsNull() || !BRepCheck_Analyzer(shape).IsValid()) {
        std::printf("[FAIL] %s [%s]: 3D input shape invalid!\n", c.id.c_str(), source_tag);
        return false;
    }

    GProp_GProps vprops;
    BRepGProp::VolumeProperties(shape, vprops);
    double vol = std::fabs(vprops.Mass());
    double vol_rel = std::fabs(vol - c.expected_vol) / std::fmax(1.0, std::fabs(c.expected_vol));
    if (vol_rel > 2e-3) {
        std::printf("[FAIL] %s [%s]: 3D volume mismatch %.6f vs exp %.6f (rel=%.2e)\n",
                    c.id.c_str(), source_tag, vol, c.expected_vol, vol_rel);
        return false;
    }

    gp_Ax2 proj_ax2(gp_Pnt(0.0, 0.0, 0.0), gp_Dir(c.vx, c.vy, c.vz));
    HLRAlgo_Projector projector(proj_ax2);

    Handle(HLRBRep_Algo) hlr = new HLRBRep_Algo();
    hlr->Add(shape);
    hlr->Projector(projector);
    hlr->Update();
    hlr->Hide();

    HLRBRep_HLRToShape hlr_shapes(hlr);
    TopoDS_Shape vcomp = hlr_shapes.VCompound();
    TopoDS_Shape outv  = hlr_shapes.OutLineVCompound();
    TopoDS_Shape hcomp = hlr_shapes.HCompound();
    TopoDS_Shape outh  = hlr_shapes.OutLineHCompound();

    Handle(Geom_Plane) xy_plane = new Geom_Plane(gp_Pln(gp_Pnt(0, 0, 0), gp_Dir(0, 0, 1)));

    CompoundAudit av = audit_hlr_compound(vcomp, xy_plane, "VCompound", verbose);
    CompoundAudit ao = audit_hlr_compound(outv,  xy_plane, "OutLineVCompound", verbose);
    CompoundAudit ah = audit_hlr_compound(hcomp, xy_plane, "HCompound", verbose);
    CompoundAudit aoh = audit_hlr_compound(outh, xy_plane, "OutLineHCompound", verbose);

    int total_wrapped = av.n_wrapped_over_2pi + ao.n_wrapped_over_2pi
                      + ah.n_wrapped_over_2pi + aoh.n_wrapped_over_2pi;
    int total_invalid = av.n_invalid_edges + ao.n_invalid_edges
                      + ah.n_invalid_edges + aoh.n_invalid_edges;

    if (strict_mode) {
        int n_inner = 0, n_inv_faces = 0;
        double split_area = split_visible_silhouette_area(vcomp, outv, n_inner, n_inv_faces);
        double area_rel = (split_area > 0.0)
            ? std::fabs(split_area - c.expected_area_2d) / std::fmax(1.0, c.expected_area_2d)
            : 1.0;

        bool ok = (total_wrapped == 0) && (total_invalid == 0)
                  && (av.n_edges + ao.n_edges > 0)
                  && (n_inner >= 1) && (n_inv_faces == 0)
                  && (area_rel < 1e-4);

        /* Also verify direct wire joining (ConnectEdgesToWires + MakeFace at 1e-7) on
         * single-loop canonical top-viewed hemispheres (T62a, T62c). */
        int n_wires = 0, n_dir_faces = 0;
        double dir_area = -1.0;
        if (is_canonical_prim && c.kind == "hemisphere" && c.vz > 0.0) {
            dir_area = join_direct_wire_face(vcomp, outv, xy_plane, n_wires, n_dir_faces);
            double dir_rel = (dir_area > 0.0)
                ? std::fabs(dir_area - c.expected_area_2d) / std::fmax(1.0, c.expected_area_2d)
                : 1.0;
            if (n_dir_faces < 1 || dir_rel >= 1e-4) ok = false;
        }

        std::printf("[%s] %s [%s] (strict): V(e=%d,wrap=%d,inv=%d,tiny=%d) "
                    "OutV(e=%d,wrap=%d,inv=%d,tiny=%d) H(wrap=%d) OutH(wrap=%d) "
                    "splitFaces=%d(inv=%d) area=%.4f(exp=%.4f rel=%.2e)\n",
                    ok ? "PASS" : "FAIL", c.id.c_str(), source_tag,
                    av.n_edges, av.n_wrapped_over_2pi, av.n_invalid_edges, av.n_tiny_preserved,
                    ao.n_edges, ao.n_wrapped_over_2pi, ao.n_invalid_edges, ao.n_tiny_preserved,
                    ah.n_wrapped_over_2pi, aoh.n_wrapped_over_2pi,
                    n_inner, n_inv_faces, split_area, c.expected_area_2d, area_rel);
        return ok;
    } else {
        /* detect-stock-bug mode: verify stock OCCT reproduces the AdjustPeriodic +2*pi wrap bug
         * on BOTH canonical OCCT primitives (exact counts) AND LeanQbe analytic AP214 STEP! */
        bool bug_hit = false;
        if (is_canonical_prim) {
            bug_hit = (av.n_wrapped_over_2pi == c.expected_stock_v_spurious) &&
                      (ao.n_wrapped_over_2pi == c.expected_stock_o_spurious) &&
                      (total_wrapped > 0);
        } else {
            bug_hit = (av.n_wrapped_over_2pi >= c.expected_stock_v_spurious) &&
                      (ao.n_wrapped_over_2pi >= c.expected_stock_o_spurious) &&
                      (total_wrapped > 0);
        }
        std::printf("[%s] %s [%s] (detect-stock-bug): V(e=%d,wrap=%d[exp=%d],inv=%d) "
                    "OutV(e=%d,wrap=%d[exp=%d],inv=%d) H(wrap=%d) OutH(wrap=%d)\n",
                    bug_hit ? "PASS" : "FAIL", c.id.c_str(), source_tag,
                    av.n_edges, av.n_wrapped_over_2pi, c.expected_stock_v_spurious, av.n_invalid_edges,
                    ao.n_edges, ao.n_wrapped_over_2pi, c.expected_stock_o_spurious, ao.n_invalid_edges,
                    ah.n_wrapped_over_2pi, aoh.n_wrapped_over_2pi);
        return bug_hit;
    }
}

}  // namespace

int main(int argc, char **argv) {
    std::string manifest_path = "/tmp/occt_hlr_step/manifest.json";
    bool strict_mode = true;
    bool verbose = false;

    for (int i = 1; i < argc; i++) {
        std::string arg = argv[i];
        if (arg == "--manifest" && i + 1 < argc) {
            manifest_path = argv[++i];
        } else if (arg == "--mode=strict") {
            strict_mode = true;
        } else if (arg == "--mode=detect-stock-bug") {
            strict_mode = false;
        } else if (arg == "--verbose") {
            verbose = true;
        } else {
            std::cerr << "Usage: " << argv[0]
                      << " --manifest <manifest.json> [--mode=strict|--mode=detect-stock-bug] [--verbose]\n";
            return 2;
        }
    }

    std::vector<HlrCase> cases;
    if (!parse_manifest(manifest_path, cases)) {
        std::cerr << "ERROR: no valid HLR cases parsed from " << manifest_path << "\n";
        return 2;
    }

    std::printf("== OCCT HLR Periodic-Sliver Verifier (OCCT %s, mode=%s, %zu cases) ==\n",
                OCC_VERSION_COMPLETE,
                strict_mode ? "strict" : "detect-stock-bug",
                cases.size());

    int n_pass = 0, n_fail = 0;
    for (const auto &c : cases) {
        /* (A) Load LeanQbe exact algebraic B-Rep analytic AP214 STEP solid */
        STEPControl_Reader reader;
        IFSelect_ReturnStatus rstat = reader.ReadFile(c.step_path.c_str());
        if (rstat != IFSelect_RetDone) {
            std::printf("[FAIL] %s [LeanQbe-STEP]: STEPControl_Reader failed on %s\n",
                        c.id.c_str(), c.step_path.c_str());
            n_fail++;
        } else {
            reader.TransferRoots();
            TopoDS_Shape step_shape = reader.OneShape();
            if (check_shape_hlr(c, "LeanQbe-STEP", step_shape, strict_mode, false, verbose)) {
                n_pass++;
            } else {
                n_fail++;
            }
        }

        /* (B) Canonical single-seam analytic OCCT primitive solid */
        TopoDS_Shape prim_shape = make_canonical_occt_primitive(c);
        if (check_shape_hlr(c, "OCCT-Prim", prim_shape, strict_mode, true, verbose)) {
            n_pass++;
        } else {
            n_fail++;
        }
    }

    std::printf("== occt_hlr_verify (%s, OCCT %s): %d passed, %d failed ==\n",
                strict_mode ? "strict" : "detect-stock-bug",
                OCC_VERSION_COMPLETE, n_pass, n_fail);
    return (n_fail == 0) ? 0 : 1;
}
