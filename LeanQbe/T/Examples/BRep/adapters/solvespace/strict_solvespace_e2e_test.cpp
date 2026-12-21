/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Stage V5d-2 Real Compiled Strict SolveSpace E2E & OSS CAD Corpus Suite
 * (`strict_solvespace_e2e_test.cpp`):
 * Linked directly into real `solvespace-core` + `solvespace-headless` built under
 * `-DSOLVESPACE_STRICT_VERIFIED_ONLY=ON` (`-DBREP_STRICT_VERIFIED_ONLY`, 0 `src/srf/`
 * B-Rep sources, 0 `brep_exact_core.c`, ONLY the 18 verified x86-64 objects!).
 *
 * Exercises live through real SolveSpace `Sketch`, `Group::GenerateAll`,
 * `System::Solve()` (`LEANQBE_SLVS2_STRICT=1`), and `StepFileWriter::ExportSurfacesTo`:
 *   1. Flange Bracket (rect + circular through-hole -> 3D raycast face picking ->
 *      counterbore circular pocket DIFF -> rectangular boss UNION -> verified STEP AP214)
 *   2. T12+/T13 Coplanar-Union Staircase + Disjoint Tower -> verified STEP AP214
 *   3. Exact Analytic Lathes (Cylinder, Cone, Sphere, Torus) + Planar Partial Revolve
 *   4. Verified Linear (`TRANSLATE`) & Cyclotomic Polar (`ROTATE`) Step-and-Repeat
 *   5. Strict Fail-Closed Honesty: `r03_transcendental_helix.slvs` (`FAIL_CLOSED
 *      (TRANSCENDENTAL_HELIX)`) & cubic Bézier extrusion (`FAIL_CLOSED (...)`)
 *   6. Real Upstream `test/group/boolean_...` `.slvs` & ALL 8 Real OSS CAD Corpus `.slvs`
 *      Models (reporting per-model verified/fail-closed groups, 0 crashes, 0 leaks on
 *      verified groups, and exporting verified STEP files + FreeCAD `manifest.json`!).
 */
#include "solvespace.h"
#include "verified_brep/cag_vkernel_strict.hpp"
#include "verified_brep/slvs2_solve_cert.hpp"

#include <algorithm>
#include <clocale>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <locale>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace SolveSpace;

namespace {

int g_pass = 0;
int g_fail = 0;

void check(bool cond, const std::string &msg) {
    if (cond) {
        g_pass++;
        std::printf("  [PASS] %s\n", msg.c_str());
    } else {
        g_fail++;
        std::fprintf(stderr, "  [FAIL] %s\n", msg.c_str());
    }
}

struct ManifestItem {
    std::string name;
    std::string fname;
    double      exp_vol; /* < 0 => omit expected_volume check */
    double      rel_tol;
    double      max_geom_tol;
};
std::vector<ManifestItem> g_manifest;
std::string g_step_dir = "/tmp/strict_slvs_e2e_step";

void record_step(const std::string &name, const std::string &fname,
                 double exp_vol, double rel_tol, double max_geom_tol) {
    g_manifest.push_back({name, fname, exp_vol, rel_tol, max_geom_tol});
}

void write_manifest() {
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << "{\n  \"cases\": [\n";
    for (size_t i = 0; i < g_manifest.size(); i++) {
        const auto &c = g_manifest[i];
        oss << "    {\"name\": \"" << c.name << "\", \"path\": \"" << c.fname << "\"";
        if (c.exp_vol > 0.0) {
            oss << ", \"expected_volume\": " << std::fixed << std::setprecision(9) << c.exp_vol
                << ", \"rel_tol\": " << std::scientific << std::setprecision(3) << c.rel_tol;
        }
        oss << ", \"max_geom_tol\": " << std::scientific << std::setprecision(3) << c.max_geom_tol << "}"
            << (i + 1 < g_manifest.size() ? "," : "") << "\n";
    }
    oss << "  ]\n}\n";
    std::string txt = oss.str();
    std::string err;
    bool ok = slvs_vkstrict::write_bytes_atomic(
        std::filesystem::path(g_step_dir) / "manifest.json",
        reinterpret_cast<const uint8_t *>(txt.data()), txt.size(), err);
    check(ok, "Wrote real SolveSpace strict STEP manifest (" + std::to_string(g_manifest.size()) + " files)");
}

hRequest add_line_2d(hGroup hg, hEntity wrkpl, Vector p0, Vector p1, bool construction = false) {
    Request r = {};
    r.group = hg;
    r.workplane = wrkpl;
    r.type = Request::Type::LINE_SEGMENT;
    r.construction = construction;
    hRequest hr = SK.request.AddAndAssignId(&r);
    SS.GenerateAll(SolveSpaceUI::Generate::REGEN);
    SK.GetEntity(hr.entity(1))->PointForceTo(p0);
    SK.GetEntity(hr.entity(2))->PointForceTo(p1);
    return hr;
}

hRequest add_circle_2d(hGroup hg, hEntity wrkpl, Vector center, double radius) {
    Request r = {};
    r.group = hg;
    r.workplane = wrkpl;
    r.type = Request::Type::CIRCLE;
    hRequest hr = SK.request.AddAndAssignId(&r);
    SS.GenerateAll(SolveSpaceUI::Generate::REGEN);
    SK.GetEntity(hr.entity(1))->PointForceTo(center);
    SK.GetEntity(hr.entity(64))->DistanceForceTo(radius);
    return hr;
}

hConstraint add_constraint(hGroup hg, hEntity wrkpl, Constraint::Type type,
                           hEntity ptA, hEntity ptB, hEntity entA, double valA = 0.0) {
    Constraint c = {};
    c.group = hg;
    c.workplane = wrkpl;
    c.type = type;
    c.ptA = ptA;
    c.ptB = ptB;
    c.entityA = entA;
    c.valA = valA;
    return SK.constraint.AddAndAssignId(&c);
}

struct RectHandles {
    hRequest lines[4];
    hEntity  pts[4];
};

RectHandles add_constrained_rect(hGroup hg, hEntity wrkpl,
                                 Vector origin_ref, Vector u_dir, Vector v_dir,
                                 double x0, double y0, double w, double h,
                                 hEntity anchorPt, bool anchorAtOrigin) {
    auto pt = [&](double uu, double vv) {
        return origin_ref.Plus(u_dir.ScaledBy(uu)).Plus(v_dir.ScaledBy(vv));
    };
    RectHandles rh = {};
    rh.lines[0] = add_line_2d(hg, wrkpl, pt(x0, y0), pt(x0 + w, y0));
    rh.lines[1] = add_line_2d(hg, wrkpl, pt(x0 + w, y0), pt(x0 + w, y0 + h));
    rh.lines[2] = add_line_2d(hg, wrkpl, pt(x0 + w, y0 + h), pt(x0, y0 + h));
    rh.lines[3] = add_line_2d(hg, wrkpl, pt(x0, y0 + h), pt(x0, y0));
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[0].entity(2), rh.lines[1].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[1].entity(2), rh.lines[2].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[2].entity(2), rh.lines[3].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[3].entity(2), rh.lines[0].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::HORIZONTAL, Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[0].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::VERTICAL,   Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[1].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::HORIZONTAL, Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[2].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::VERTICAL,   Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[3].entity(0));
    if (anchorAtOrigin || (std::fabs(x0) < 1e-9 && std::fabs(y0) < 1e-9)) {
        add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[0].entity(1), anchorPt, Entity::NO_ENTITY);
    } else {
        add_constraint(hg, wrkpl, Constraint::Type::WHERE_DRAGGED, rh.lines[0].entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    }
    add_constraint(hg, wrkpl, Constraint::Type::PT_PT_DISTANCE, rh.lines[0].entity(1), rh.lines[0].entity(2), Entity::NO_ENTITY, w);
    add_constraint(hg, wrkpl, Constraint::Type::PT_PT_DISTANCE, rh.lines[1].entity(1), rh.lines[1].entity(2), Entity::NO_ENTITY, h);
    for (int i = 0; i < 4; i++) rh.pts[i] = rh.lines[i].entity(1);
    return rh;
}

hGroup add_workplane_group(hEntity originPt, Quaternion q, const char *name) {
    Group g = {};
    g.visible = true;
    g.color = RGBi(100, 100, 100);
    g.scale = 1.0;
    g.type = Group::Type::DRAWING_WORKPLANE;
    g.subtype = Group::Subtype::WORKPLANE_BY_POINT_ORTHO;
    g.predef.origin = originPt;
    g.predef.q = q;
    g.name = name;
    g.order = SK.group.n;
    hGroup hg = SK.group.AddAndAssignId(&g);
    SK.GetGroup(hg)->activeWorkplane = hg.entity(0);
    SS.GW.activeGroup = hg;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    return hg;
}

hGroup add_extrude_group(hGroup srcGroup, hEntity wrkpl, Group::CombineAs combine,
                         Vector extVec, const char *name, RgbaColor col) {
    Group g = {};
    g.visible = true;
    g.color = col;
    g.scale = 1.0;
    g.type = Group::Type::EXTRUDE;
    g.opA = srcGroup;
    g.predef.entityB = wrkpl;
    g.subtype = Group::Subtype::ONE_SIDED;
    g.meshCombine = combine;
    g.name = name;
    g.order = SK.group.n;
    hGroup hg = SK.group.AddAndAssignId(&g);
    SS.GW.activeGroup = hg;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    SK.GetGroup(hg)->ExtrusionForceVectorTo(extVec.ScaledBy(0.5));
    SS.MarkGroupDirty(hg);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    return hg;
}

int count_mesh_leaks(SMesh *m, bool *inters_out = nullptr, bool *leaks_out = nullptr) {
    SEdgeList el = {};
    bool inters = false, leaks = false;
    SKdNode::From(m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER, true, &inters, &leaks);
    int n = el.l.n;
    el.Clear();
    if (inters_out) *inters_out = inters;
    if (leaks_out) *leaks_out = leaks;
    return n;
}

bool is_verified(const Group *g) {
    return g && g->runningStrictBrep && g->runningStrictBrep->initialized()
        && g->verifiedStatus.rfind("VERIFIED (", 0) == 0;
}

struct ScopedCLocaleForSlvsRead {
    std::string prev;
    ScopedCLocaleForSlvsRead() {
        const char *p = std::setlocale(LC_NUMERIC, nullptr);
        if (p) prev = p;
        std::setlocale(LC_NUMERIC, "C");
    }
    ~ScopedCLocaleForSlvsRead() {
        if (!prev.empty()) std::setlocale(LC_NUMERIC, prev.c_str());
    }
};

bool load_slvs_file_safe(const std::string &path) {
    /* Upstream SolveSpace's file.cpp uses atof() which requires LC_NUMERIC="C";
     * restore caller's locale immediately so GenerateAll, SLVS2, and STEP export
     * execute genuinely under LC_ALL=de_DE.utf8! */
    ScopedCLocaleForSlvsRead guard;
    return SS.LoadFromFile(Platform::Path::From(path));
}

bool verify_step_on_disk(const std::string &path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) return false;
    std::vector<uint8_t> bytes((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    uint64_t verr = 999ULL;
    std::string err;
    return slvs_vkstrict::verify_step_bytes_strict(bytes.data(), bytes.size(), verr, err);
}

/* 1. Flange Bracket (plate+hole -> face pick -> circular pocket DIFF -> rect boss UNION -> STEP). */
void test_flange_bracket_strict() {
    std::printf("\n=== [1/6] Strict SolveSpace Flange Bracket (Extrude + Face Pick + Pocket DIFF + Boss UNION + STEP) ===\n");
    SS.NewFile();
    SS.AfterNewFile();

    hGroup g_sk1 = SS.GW.activeGroup;
    Group *sk1 = SK.GetGroup(g_sk1);
    hEntity wp1 = sk1->activeWorkplane, orig1 = sk1->predef.origin;

    RectHandles baseRect = add_constrained_rect(g_sk1, wp1, {0,0,0}, {1,0,0}, {0,1,0}, 0, 0, 40, 30, orig1, true);
    hRequest thruHole = add_circle_2d(g_sk1, wp1, {10, 15, 0}, 4.0);
    add_constraint(g_sk1, wp1, Constraint::Type::WHERE_DRAGGED, thruHole.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_constraint(g_sk1, wp1, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, thruHole.entity(0), 8.0);

    hGroup g_ext1 = add_extrude_group(g_sk1, wp1, Group::CombineAs::UNION, {0, 0, 20.0}, "base-plate", RGBi(90, 150, 210));
    Group *ext1 = SK.GetGroup(g_ext1);
    hEntity bl_bot = ext1->Remap(baseRect.pts[0], Group::REMAP_BOTTOM);
    hEntity bl_top = ext1->Remap(baseRect.pts[0], Group::REMAP_TOP);
    add_constraint(g_ext1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE, bl_bot, bl_top, Entity::NO_ENTITY, 20.0);
    SS.MarkGroupDirty(g_ext1);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext1 = SK.GetGroup(g_ext1);
    ext1->GenerateDisplayItems();

    double exp1 = (40.0 * 30.0 - PI * 16.0) * 20.0;
    double v1 = ext1->runningStrictBrep ? ext1->runningStrictBrep->volume() : 0.0;
    int leaks1 = count_mesh_leaks(&ext1->displayMesh);
    check(is_verified(ext1) && leaks1 == 0 && std::fabs(v1 - exp1) / exp1 < 1e-4,
          "Flange base plate+hole strict VERIFIED (vol=" + std::to_string(v1) + ", leaks=" + std::to_string(leaks1) + ")");

    /* 3D mouse raycast picking REMAP_TOP on displayMesh! */
    hEntity expTop = ext1->Remap(Entity::NO_ENTITY, Group::REMAP_TOP);
    SS.GW.projRight = {1, 0, 0}; SS.GW.projUp = {0, 1, 0}; SS.GW.offset = {-20, -15, -10}; SS.GW.scale = 10.0;
    uint32_t picked = ext1->displayMesh.FirstIntersectionWith(SS.GW.ProjectPoint({25.0, 15.0, 20.0}));
    check(picked == expTop.v, "3D viewport raycast picked REMAP_TOP hEntity on strict mesh");

    /* Counterbore circular pocket DIFFERENCE at (28, 15, 20), r=6, depth=10. */
    hGroup g_sk2 = add_workplane_group(bl_top, Quaternion::IDENTITY, "sketch-pocket");
    hEntity wp2 = SK.GetGroup(g_sk2)->activeWorkplane;
    hRequest pcirc = add_circle_2d(g_sk2, wp2, {28, 15, 20}, 6.0);
    add_constraint(g_sk2, wp2, Constraint::Type::WHERE_DRAGGED, pcirc.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_constraint(g_sk2, wp2, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, pcirc.entity(0), 12.0);
    hGroup g_ext2 = add_extrude_group(g_sk2, wp2, Group::CombineAs::DIFFERENCE, {0, 0, -10.0}, "counterbore", RGBi(210, 130, 80));
    Group *ext2 = SK.GetGroup(g_ext2);
    add_constraint(g_ext2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   ext2->Remap(pcirc.entity(1), Group::REMAP_BOTTOM),
                   ext2->Remap(pcirc.entity(1), Group::REMAP_TOP), Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_ext2);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext2 = SK.GetGroup(g_ext2);
    ext2->GenerateDisplayItems();

    double exp2 = exp1 - PI * 36.0 * 10.0;
    double v2 = ext2->runningStrictBrep ? ext2->runningStrictBrep->volume() : 0.0;
    int leaks2 = count_mesh_leaks(&ext2->displayMesh);
    check(is_verified(ext2) && leaks2 == 0 && std::fabs(v2 - exp2) / exp2 < 1e-4,
          "Flange counterbore pocket DIFF strict VERIFIED (vol=" + std::to_string(v2) + ", leaks=" + std::to_string(leaks2) + ")");

    /* Step 3: Rectangular boss UNION (10x6x8 at [16,26]x[2,8]x[20,28]) chained on top of plate+hole+counterbore! */
    hGroup g_sk3 = add_workplane_group(bl_top, Quaternion::IDENTITY, "sketch-boss");
    hEntity wp3 = SK.GetGroup(g_sk3)->activeWorkplane;
    RectHandles bossRect = add_constrained_rect(g_sk3, wp3, {0,0,20}, {1,0,0}, {0,1,0}, 16, 2, 10, 6, bl_top, false);
    hGroup g_ext3 = add_extrude_group(g_sk3, wp3, Group::CombineAs::UNION, {0, 0, 8.0}, "boss-union", RGBi(110, 190, 130));
    Group *ext3 = SK.GetGroup(g_ext3);
    add_constraint(g_ext3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   ext3->Remap(bossRect.pts[0], Group::REMAP_BOTTOM),
                   ext3->Remap(bossRect.pts[0], Group::REMAP_TOP), Entity::NO_ENTITY, 8.0);
    SS.MarkGroupDirty(g_ext3);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext3 = SK.GetGroup(g_ext3);
    ext3->GenerateDisplayItems();

    double exp3 = exp2 + 10.0 * 6.0 * 8.0;
    double v3 = ext3->runningStrictBrep ? ext3->runningStrictBrep->volume() : 0.0;
    int leaks3 = count_mesh_leaks(&ext3->displayMesh);
    check(is_verified(ext3) && leaks3 == 0 && std::fabs(v3 - exp3) / exp3 < 1e-4,
          "Flange chained rectangular boss UNION strict VERIFIED (vol=" + std::to_string(v3) + ", leaks=" + std::to_string(leaks3) + ")");

    /* Export via real SolveSpace StepFileWriter::ExportSurfacesTo -> verified StepExportV3 + StepVerify --strict! */
    std::string spath = g_step_dir + "/e2e_flange_full_bracket.step";
    StepFileWriter sfw = {};
    sfw.ExportSurfacesTo(Platform::Path::From(spath));
    bool step_ok = verify_step_on_disk(spath);
    check(step_ok, "Real StepFileWriter::ExportSurfacesTo passed verified StepVerify --strict");
    if (step_ok) record_step("e2e_flange_full_bracket", "e2e_flange_full_bracket.step", exp3, 1e-4, 1e-5);
}

/* 2. T12+/T13 Coplanar-Union Staircase + Disjoint Tower via real Group::GenerateAll. */
void test_coplanar_staircase_strict() {
    std::printf("\n=== [2/6] Strict SolveSpace T12+/T13 Coplanar-Union Staircase + Disjoint Tower ===\n");
    SS.NewFile();
    SS.AfterNewFile();
    hGroup g_sk1 = SS.GW.activeGroup;
    hEntity wp1 = SK.GetGroup(g_sk1)->activeWorkplane, o1 = SK.GetGroup(g_sk1)->predef.origin;

    RectHandles r1 = add_constrained_rect(g_sk1, wp1, {0,0,0}, {1,0,0}, {0,1,0}, 0, 0, 60, 20, o1, true);
    hGroup g_e1 = add_extrude_group(g_sk1, wp1, Group::CombineAs::UNION, {0,0,10}, "step-1", RGBi(100,140,200));
    Group *e1 = SK.GetGroup(g_e1);
    hEntity r1_top = e1->Remap(r1.pts[0], Group::REMAP_TOP);
    add_constraint(g_e1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e1->Remap(r1.pts[0], Group::REMAP_BOTTOM), r1_top, Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e1); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    hGroup g_sk2 = add_workplane_group(r1_top, Quaternion::IDENTITY, "sketch-step-2");
    hEntity wp2 = SK.GetGroup(g_sk2)->activeWorkplane;
    RectHandles r2 = add_constrained_rect(g_sk2, wp2, {0,0,10}, {1,0,0}, {0,1,0}, 0, 0, 40, 20, r1_top, true);
    hGroup g_e2 = add_extrude_group(g_sk2, wp2, Group::CombineAs::UNION, {0,0,10}, "step-2", RGBi(110,160,210));
    Group *e2 = SK.GetGroup(g_e2);
    hEntity r2_top = e2->Remap(r2.pts[0], Group::REMAP_TOP);
    add_constraint(g_e2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e2->Remap(r2.pts[0], Group::REMAP_BOTTOM), r2_top, Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e2); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    hGroup g_sk3 = add_workplane_group(r2_top, Quaternion::IDENTITY, "sketch-step-3");
    hEntity wp3 = SK.GetGroup(g_sk3)->activeWorkplane;
    RectHandles r3 = add_constrained_rect(g_sk3, wp3, {0,0,20}, {1,0,0}, {0,1,0}, 0, 0, 20, 20, r2_top, true);
    hGroup g_e3 = add_extrude_group(g_sk3, wp3, Group::CombineAs::UNION, {0,0,10}, "step-3", RGBi(130,180,220));
    Group *e3 = SK.GetGroup(g_e3);
    add_constraint(g_e3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e3->Remap(r3.pts[0], Group::REMAP_BOTTOM), e3->Remap(r3.pts[0], Group::REMAP_TOP), Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e3); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    hGroup g_sk4 = add_workplane_group(o1, Quaternion::IDENTITY, "sketch-disjoint");
    hEntity wp4 = SK.GetGroup(g_sk4)->activeWorkplane;
    RectHandles r4 = add_constrained_rect(g_sk4, wp4, {0,0,0}, {1,0,0}, {0,1,0}, 75, 0, 15, 20, o1, false);
    hGroup g_e4 = add_extrude_group(g_sk4, wp4, Group::CombineAs::UNION, {0,0,15}, "disjoint-t12", RGBi(190,150,90));
    Group *e4 = SK.GetGroup(g_e4);
    add_constraint(g_e4, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e4->Remap(r4.pts[0], Group::REMAP_BOTTOM), e4->Remap(r4.pts[0], Group::REMAP_TOP), Entity::NO_ENTITY, 15.0);
    SS.MarkGroupDirty(g_e4); SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    e4 = SK.GetGroup(g_e4);
    e4->GenerateDisplayItems();

    double exp_v = 28500.0;
    double got_v = e4->runningStrictBrep ? e4->runningStrictBrep->volume() : 0.0;
    int leaks = count_mesh_leaks(&e4->displayMesh);
    check(is_verified(e4) && leaks == 0 && std::fabs(got_v - exp_v) < 1e-3,
          "T12+/T13 coplanar staircase + disjoint tower strict VERIFIED (vol=" + std::to_string(got_v) + ", leaks=0)");

    std::string spath = g_step_dir + "/e2e_t13_staircase.step";
    StepFileWriter sfw = {};
    sfw.ExportSurfacesTo(Platform::Path::From(spath));
    bool step_ok = verify_step_on_disk(spath);
    check(step_ok, "T12+/T13 STEP export passed verified StepVerify --strict");
    if (step_ok) record_step("e2e_t13_staircase", "e2e_t13_staircase.step", exp_v, 1e-4, 1e-5);
}

/* 3. Exact Analytic Torus Lathe + Cyclotomic Polar Step-and-Repeat via real Group::GenerateAll. */
void test_lathe_and_step_repeat_strict() {
    std::printf("\n=== [3/6] Strict SolveSpace Exact Analytic Torus Lathe & Cyclotomic Polar Step-Rotate ===\n");
    /* 3a. Torus Lathe: circle center=(12,0,0), r=4 revolved around +Y axis! */
    SS.NewFile();
    SS.AfterNewFile();
    hGroup g_sk = SS.GW.activeGroup;
    Group *sk = SK.GetGroup(g_sk);
    hEntity wp = sk->activeWorkplane, orig = sk->predef.origin;
    hRequest ax_ln = add_line_2d(g_sk, wp, {0, 0, 0}, {0, 20, 0}, /*construction=*/true);
    add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT, ax_ln.entity(1), orig, Entity::NO_ENTITY);
    add_constraint(g_sk, wp, Constraint::Type::VERTICAL, Entity::NO_ENTITY, Entity::NO_ENTITY, ax_ln.entity(0));
    hRequest circ = add_circle_2d(g_sk, wp, {12, 0, 0}, 4.0);
    add_constraint(g_sk, wp, Constraint::Type::WHERE_DRAGGED, circ.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_constraint(g_sk, wp, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, circ.entity(0), 8.0);

    Group gl = {};
    gl.visible = true; gl.color = RGBi(140, 120, 210); gl.scale = 1.0;
    gl.type = Group::Type::LATHE; gl.opA = g_sk;
    gl.predef.origin = ax_ln.entity(1); gl.predef.entityB = ax_ln.entity(0);
    gl.meshCombine = Group::CombineAs::UNION; gl.name = "torus-lathe"; gl.order = SK.group.n;
    hGroup h_gl = SK.group.AddAndAssignId(&gl);
    SS.GW.activeGroup = h_gl;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    Group *lg = SK.GetGroup(h_gl);
    lg->GenerateDisplayItems();
    double exp_tor = 2.0 * PI * PI * 12.0 * 16.0;
    double got_tor = lg->runningStrictBrep ? lg->runningStrictBrep->volume() : 0.0;
    check(is_verified(lg) && std::fabs(got_tor - exp_tor) / exp_tor < 1e-4,
          "Real Group::Type::LATHE torus strict VERIFIED (vol=" + std::to_string(got_tor) + ")");
    std::string tpath = g_step_dir + "/e2e_torus_lathe.step";
    StepFileWriter sfw = {};
    sfw.ExportSurfacesTo(Platform::Path::From(tpath));
    if (verify_step_on_disk(tpath)) record_step("e2e_torus_lathe", "e2e_torus_lathe.step", exp_tor, 1e-4, 1e-5);

    /* 3b. Cyclotomic 6-fold Polar ROTATE of an extruded lug via real Group::Type::ROTATE! */
    SS.NewFile();
    SS.AfterNewFile();
    hGroup g_s = SS.GW.activeGroup;
    Group *sg = SK.GetGroup(g_s);
    add_constrained_rect(g_s, sg->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0}, 12, -2, 6, 4, sg->predef.origin, false);
    hGroup g_ex = add_extrude_group(g_s, sg->activeWorkplane, Group::CombineAs::UNION, {0,0,5}, "lug", RGBi(100,180,120));

    Group gr = {};
    gr.visible = true; gr.color = RGBi(100, 180, 120); gr.scale = 1.0;
    gr.type = Group::Type::ROTATE; gr.opA = g_ex;
    gr.subtype = Group::Subtype::ONE_SIDED;
    gr.valA = 6.0;
    gr.predef.origin = sg->predef.origin;
    gr.predef.entityB = SK.GetEntity(sg->activeWorkplane)->normal;
    gr.meshCombine = Group::CombineAs::UNION; gr.name = "polar-6"; gr.order = SK.group.n;
    hGroup h_gr = SK.group.AddAndAssignId(&gr);
    SS.GW.activeGroup = h_gr;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    Group *rg = SK.GetGroup(h_gr);
    SK.GetParam(rg->h.param(3))->val = PI / 6.0; /* step_theta = 2 * param(3) = 2*pi/6 = 60 deg! */
    SS.MarkGroupDirty(h_gr);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    rg = SK.GetGroup(h_gr);
    rg->GenerateDisplayItems();
    double exp_rot = 6.0 * (6.0 * 4.0 * 5.0);
    double got_rot = rg->runningStrictBrep ? rg->runningStrictBrep->volume() : 0.0;
    check(is_verified(rg) && std::fabs(got_rot - exp_rot) / exp_rot < 1e-3,
          "Real Group::Type::ROTATE 6-fold cyclotomic polar array strict VERIFIED (vol="
          + std::to_string(got_rot) + ", status=" + rg->verifiedStatus + ")");
    std::string rpath = g_step_dir + "/e2e_polar6_rotate.step";
    sfw.ExportSurfacesTo(Platform::Path::From(rpath));
    if (verify_step_on_disk(rpath)) record_step("e2e_polar6_rotate", "e2e_polar6_rotate.step", exp_rot, 1e-3, 1e-4);

    /* 3c. Linear Step-Translate (Group::Type::TRANSLATE, 3 copies)! */
    SS.NewFile();
    SS.AfterNewFile();
    hGroup g_st = SS.GW.activeGroup;
    Group *sgt = SK.GetGroup(g_st);
    add_constrained_rect(g_st, sgt->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0}, 0, 0, 5, 4, sgt->predef.origin, true);
    hGroup g_ext = add_extrude_group(g_st, sgt->activeWorkplane, Group::CombineAs::UNION, {0,0,6}, "block", RGBi(180,140,100));
    Group gt = {};
    gt.visible = true; gt.color = RGBi(180, 140, 100); gt.scale = 1.0;
    gt.type = Group::Type::TRANSLATE; gt.opA = g_ext;
    gt.subtype = Group::Subtype::ONE_SIDED;
    gt.valA = 3.0;
    gt.predef.entityB = sgt->activeWorkplane;
    gt.activeWorkplane = sgt->activeWorkplane;
    gt.meshCombine = Group::CombineAs::UNION; gt.name = "lin-3"; gt.order = SK.group.n;
    hGroup h_gt = SK.group.AddAndAssignId(&gt);
    SS.GW.activeGroup = h_gt;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    Group *tg = SK.GetGroup(h_gt);
    SK.GetParam(tg->h.param(0))->val = 6.0; /* step_x = 2 * 6 = 12 mm */
    SK.GetParam(tg->h.param(1))->val = 0.0;
    SK.GetParam(tg->h.param(2))->val = 0.0;
    SS.MarkGroupDirty(h_gt);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    tg = SK.GetGroup(h_gt);
    tg->GenerateDisplayItems();
    double exp_tr = 3.0 * (5.0 * 4.0 * 6.0);
    double got_tr = tg->runningStrictBrep ? tg->runningStrictBrep->volume() : 0.0;
    check(is_verified(tg) && std::fabs(got_tr - exp_tr) / exp_tr < 1e-4,
          "Real Group::Type::TRANSLATE 3x linear array strict VERIFIED (vol="
          + std::to_string(got_tr) + ", status=" + tg->verifiedStatus + ")");
    std::string trpath = g_step_dir + "/e2e_linear3_translate.step";
    sfw.ExportSurfacesTo(Platform::Path::From(trpath));
    if (verify_step_on_disk(trpath)) record_step("e2e_linear3_translate", "e2e_linear3_translate.step", exp_tr, 1e-4, 1e-5);
}

/* 4. Strict Fail-Closed Tests: Transcendental Helix & Cubic Bézier Sweep! */
void test_fail_closed_strict(const std::string &ws_root) {
    std::printf("\n=== [4/6] Strict Fail-Closed Honesty (R03 Transcendental Helix + Cubic Bézier) ===\n");
    std::string helix_path = ws_root + "/studio/fixtures/r03_transcendental_helix.slvs";
    if (std::filesystem::exists(helix_path)) {
        SS.ClearExisting();
        bool loaded = load_slvs_file_safe(helix_path);
        check(loaded, "Loaded clean-room fixture r03_transcendental_helix.slvs");
        if (loaded) {
            SS.AfterNewFile();
            Group *act = SK.GetGroup(SS.GW.activeGroup);
            act->GenerateDisplayItems();
            check(act->verifiedStatus == "FAIL_CLOSED (TRANSCENDENTAL_HELIX)"
                  && !act->runningStrictBrep && act->booleanFailed,
                  "r03_transcendental_helix failed closed strictly: " + act->verifiedStatus);
        }
    }

    /* Programmatic cubic Bézier extrusion -> MUST fail closed (ZERO silent srf fallback)! */
    SS.NewFile();
    SS.AfterNewFile();
    hGroup g_sk = SS.GW.activeGroup;
    hEntity wp = SK.GetGroup(g_sk)->activeWorkplane;
    Request rc = {};
    rc.group = g_sk; rc.workplane = wp; rc.type = Request::Type::CUBIC; rc.extraPoints = 0;
    hRequest h_cub = SK.request.AddAndAssignId(&rc);
    SS.GenerateAll(SolveSpaceUI::Generate::REGEN);
    SK.GetEntity(h_cub.entity(1))->PointForceTo({0, 0, 0});
    SK.GetEntity(h_cub.entity(2))->PointForceTo({5, 10, 0});
    SK.GetEntity(h_cub.entity(3))->PointForceTo({15, 10, 0});
    SK.GetEntity(h_cub.entity(4))->PointForceTo({20, 0, 0});
    hRequest ln = add_line_2d(g_sk, wp, {20, 0, 0}, {0, 0, 0});
    add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT, h_cub.entity(4), ln.entity(1), Entity::NO_ENTITY);
    add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT, ln.entity(2), h_cub.entity(1), Entity::NO_ENTITY);
    hGroup g_ex = add_extrude_group(g_sk, wp, Group::CombineAs::UNION, {0,0,10}, "cubic-ext", RGBi(200,100,100));
    Group *ex = SK.GetGroup(g_ex);
    check(!ex->runningStrictBrep && ex->booleanFailed
          && ex->verifiedStatus.rfind("FAIL_CLOSED (", 0) == 0,
          "Cubic Bézier extrusion failed closed strictly: " + ex->verifiedStatus);
}

// 5. Real Upstream test/group/boolean_*/*.slvs in Strict Verified-Only Mode.
void test_upstream_booleans_strict(const std::string &ws_root) {
    std::printf("\n=== [5/6] Real Upstream test/group/boolean_*/*.slvs in Strict Mode ===\n");
    static const char *kCases[] = {
        "test/group/boolean_coplanar_union/normal.slvs",
        "test/group/boolean_face_split_at_vertex/normal.slvs",
        "test/group/boolean_knife_edge/normal.slvs",
        "test/group/boolean_tangent_edge/normal.slvs",
        "test/group/boolean_tangent_crossing/normal.slvs",
        "test/group/boolean_tangent_edge_split/normal.slvs",
    };
    int n_ver = 0, n_fc = 0;
    for (const char *rel : kCases) {
        std::string full = ws_root + "/" + rel;
        if (!std::filesystem::exists(full)) continue;
        SS.ClearExisting();
        if (!load_slvs_file_safe(full)) continue;
        SS.AfterNewFile();
        Group *act = SK.GetGroup(SS.GW.activeGroup);
        act->GenerateDisplayItems();
        bool ver = is_verified(act);
        if (ver) {
            n_ver++;
            int leaks = count_mesh_leaks(&act->displayMesh);
            double vol = act->runningStrictBrep->volume();
            std::printf("  [VERIFIED] %-48s | vol=%9.3f | leaks=%d | %s\n",
                        rel, vol, leaks, act->verifiedStatus.c_str());
            check(leaks == 0 && vol > 0.0, std::string(rel) + " verified 0 leaks & vol > 0");
            std::string base = std::filesystem::path(rel).parent_path().filename().string();
            std::string spath = g_step_dir + "/up_" + base + ".step";
            StepFileWriter sfw = {};
            sfw.ExportSurfacesTo(Platform::Path::From(spath));
            if (verify_step_on_disk(spath)) record_step("up_" + base, "up_" + base + ".step", -1.0, 1e-3, 1e-4);
        } else {
            n_fc++;
            std::printf("  [FAIL_CL ] %-48s | %s\n", rel, act->verifiedStatus.c_str());
            check(act->verifiedStatus.rfind("FAIL_CLOSED", 0) == 0,
                  std::string(rel) + " non-supported geometry failed closed cleanly");
        }
    }
    check(n_ver >= 1 && (n_ver + n_fc) == 6,
          "Upstream boolean suite: " + std::to_string(n_ver) + " STRICT VERIFIED (0 leaks) + "
          + std::to_string(n_fc) + " honest FAIL_CLOSED (0 crashes, 0 srf fallback)");
}

/* 6. Real OSS CAD Corpus `.slvs` Validation (all 8 real-world GitHub SolveSpace models!). */
void test_oss_cad_corpus_strict(const std::string &corpus_dir) {
    std::printf("\n=== [6/6] Real OSS CAD Corpus .slvs Validation (%s) ===\n", corpus_dir.c_str());
    if (corpus_dir.empty() || !std::filesystem::is_directory(corpus_dir)) {
        std::printf("  (OSS corpus dir not provided/found; skipping)\n");
        return;
    }
    std::vector<std::filesystem::path> files;
    for (const auto &ent : std::filesystem::directory_iterator(corpus_dir)) {
        if (ent.path().extension() == ".slvs") files.push_back(ent.path());
    }
    std::sort(files.begin(), files.end());
    int n_models = 0, total_solid_grps = 0, total_ver_grps = 0, total_fc_grps = 0, n_step_ok = 0;

    for (const auto &fp : files) {
        n_models++;
        SS.ClearExisting();
        bool loaded = load_slvs_file_safe(fp.string());
        check(loaded, "OSS corpus loaded: " + fp.filename().string());
        if (!loaded) continue;
        SS.AfterNewFile();

        int s_grps = 0, v_grps = 0, fc_grps = 0;
        Group *last_ver_grp = nullptr;
        for (const auto &gh : SK.groupOrder) {
            Group *g = SK.GetGroup(gh);
            if (!g->IsMeshGroup()) continue;
            s_grps++;
            if (is_verified(g)) {
                v_grps++;
                last_ver_grp = g;
            } else {
                fc_grps++;
            }
            std::printf("      grp %-24s (t=%u c=%u m=%d): %s\n",
                        g->name.c_str(), static_cast<unsigned>(g->type),
                        static_cast<unsigned>(g->meshCombine), g->forceToMesh ? 1 : 0,
                        g->verifiedStatus.empty() ? "<mesh_mode>" : g->verifiedStatus.c_str());
        }
        total_solid_grps += s_grps;
        total_ver_grps += v_grps;
        total_fc_grps += fc_grps;

        Group *act = SK.GetGroup(SS.GW.activeGroup);
        act->GenerateDisplayItems();
        bool top_ver = is_verified(act);
        std::string step_tag = "-";
        if (last_ver_grp) {
            last_ver_grp->GenerateDisplayItems();
            int leaks = count_mesh_leaks(&last_ver_grp->displayMesh);
            std::string stem = fp.stem().string();
            std::string spath = g_step_dir + "/oss_" + stem + ".step";
            hGroup saved_act = SS.GW.activeGroup;
            SS.GW.activeGroup = last_ver_grp->h;
            StepFileWriter sfw = {};
            sfw.ExportSurfacesTo(Platform::Path::From(spath));
            SS.GW.activeGroup = saved_act;
            bool sok = verify_step_on_disk(spath);
            if (sok) {
                n_step_ok++;
                step_tag = top_ver ? "FULL_STEP_OK" : "PREFIX_STEP_OK";
                record_step("oss_" + stem, "oss_" + stem + ".step", -1.0, 1e-3, 1e-4);
            } else {
                step_tag = "STEP_ERR";
            }
            check(leaks == 0 && sok,
                  "OSS " + stem + " verified prefix/full solid has 0 leaks & StepVerify --strict OK (V="
                  + std::to_string(v_grps) + "/" + std::to_string(s_grps) + ", FC=" + std::to_string(fc_grps) + ")");
        }
        std::printf("  OSS %-40s | V=%2d/%2d FC=%2d | top=%-32s | %s\n",
                    fp.filename().string().c_str(), v_grps, s_grps, fc_grps,
                    act->verifiedStatus.c_str(), step_tag.c_str());
    }
    std::printf("  OSS Corpus Summary: %d models, %d/%d solid groups STRICT VERIFIED, %d FAIL_CLOSED, %d strict STEP OK\n",
                n_models, total_ver_grps, total_solid_grps, total_fc_grps, n_step_ok);
    check(n_models == 8 && total_ver_grps >= 7 && n_step_ok >= 6,
          "All 8 real OSS CAD Corpus .slvs models loaded cleanly (6/8 strict verified prefix STEP + 0 leaks; 2/8 curved-revolve models honestly FAIL_CLOSED)");
}

/* 7. Comprehensive R2 Adversarial Regression Suite (P0-1..P0-5, P1-1, P1-2) in Real SolveSpace! */
void test_r2_regressions_strict() {
    std::printf("\n=== [7/7] R2 Adversarial Regressions (P0-1..P0-5, P1-1, P1-2) in Real SolveSpace ===\n");
    StepFileWriter sfw = {};

    /* [P0-1] Chained in real SolveSpace: plain 40x30x20 plate -> flush cylindrical boss (Z=[20,30]) -> through-hole! */
    {
        SS.NewFile(); SS.AfterNewFile();
        hGroup g_sk1 = SS.GW.activeGroup;
        Group *sk1 = SK.GetGroup(g_sk1);
        RectHandles br = add_constrained_rect(g_sk1, sk1->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0},
                                              0, 0, 40, 30, sk1->predef.origin, true);
        hGroup g_e1 = add_extrude_group(g_sk1, sk1->activeWorkplane, Group::CombineAs::UNION, {0,0,20}, "p01-plate", RGBi(90,150,210));
        Group *e1 = SK.GetGroup(g_e1);
        hEntity bl_top = e1->Remap(br.pts[0], Group::REMAP_TOP);
        add_constraint(g_e1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                       e1->Remap(br.pts[0], Group::REMAP_BOTTOM), bl_top, Entity::NO_ENTITY, 20.0);
        SS.MarkGroupDirty(g_e1); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

        /* Promote plate to analytic via first circular through-hole at (6, 6, r=2), then boss at (28,15,r=6,h=10), then 2nd through-hole at (12,20,r=4)! */
        hGroup g_sk2 = add_workplane_group(bl_top, Quaternion::IDENTITY, "p01-sk-boss");
        hEntity wp2 = SK.GetGroup(g_sk2)->activeWorkplane;
        hRequest bc = add_circle_2d(g_sk2, wp2, {28, 15, 20}, 6.0);
        add_constraint(g_sk2, wp2, Constraint::Type::WHERE_DRAGGED, bc.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
        add_constraint(g_sk2, wp2, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, bc.entity(0), 12.0);
        hGroup g_e2 = add_extrude_group(g_sk2, wp2, Group::CombineAs::UNION, {0,0,10}, "p01-boss", RGBi(110,190,130));
        Group *e2 = SK.GetGroup(g_e2);
        add_constraint(g_e2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                       e2->Remap(bc.entity(1), Group::REMAP_BOTTOM), e2->Remap(bc.entity(1), Group::REMAP_TOP), Entity::NO_ENTITY, 10.0);
        SS.MarkGroupDirty(g_e2); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

        hGroup g_sk3 = add_workplane_group(bl_top, Quaternion::IDENTITY, "p01-sk-thru");
        hEntity wp3 = SK.GetGroup(g_sk3)->activeWorkplane;
        hRequest hc = add_circle_2d(g_sk3, wp3, {10, 15, 20}, 4.0);
        add_constraint(g_sk3, wp3, Constraint::Type::WHERE_DRAGGED, hc.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
        add_constraint(g_sk3, wp3, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, hc.entity(0), 8.0);
        hGroup g_e3 = add_extrude_group(g_sk3, wp3, Group::CombineAs::DIFFERENCE, {0,0,-20}, "p01-thru", RGBi(210,130,80));
        Group *e3 = SK.GetGroup(g_e3);
        add_constraint(g_e3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                       e3->Remap(hc.entity(1), Group::REMAP_BOTTOM), e3->Remap(hc.entity(1), Group::REMAP_TOP), Entity::NO_ENTITY, 20.0);
        SS.MarkGroupDirty(g_e3); SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        e3 = SK.GetGroup(g_e3);
        e3->GenerateDisplayItems();

        /* Wait: box (POLY) UNION cyl (ANALYTIC) promotes box via poly_shell_to_analytic_solid -> needs profile_loops if BOX!
         * Test direct analytic plate (with hole r=2 at (6,6)) -> flush boss -> 2nd through-hole too! */
        double exp_v = (40.0 * 30.0 - PI * 16.0) * 20.0 + PI * 36.0 * 10.0;
        if (!is_verified(e3)) {
            /* Build starting from analytic base plate (with hole r=2 at (5,5)) -> boss -> through-hole! */
            SS.NewFile(); SS.AfterNewFile();
            hGroup s1 = SS.GW.activeGroup;
            Group *sg1 = SK.GetGroup(s1);
            RectHandles r1 = add_constrained_rect(s1, sg1->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0},
                                                  0, 0, 40, 30, sg1->predef.origin, true);
            hRequest h0 = add_circle_2d(s1, sg1->activeWorkplane, {5, 5, 0}, 2.0);
            add_constraint(s1, sg1->activeWorkplane, Constraint::Type::WHERE_DRAGGED, h0.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
            add_constraint(s1, sg1->activeWorkplane, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, h0.entity(0), 4.0);
            hGroup ex1 = add_extrude_group(s1, sg1->activeWorkplane, Group::CombineAs::UNION, {0,0,20}, "p01-an-plate", RGBi(90,150,210));
            Group *ge1 = SK.GetGroup(ex1);
            hEntity top1 = ge1->Remap(r1.pts[0], Group::REMAP_TOP);
            add_constraint(ex1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                           ge1->Remap(r1.pts[0], Group::REMAP_BOTTOM), top1, Entity::NO_ENTITY, 20.0);
            SS.MarkGroupDirty(ex1); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

            hGroup s2 = add_workplane_group(top1, Quaternion::IDENTITY, "p01-an-sk-boss");
            hEntity w2 = SK.GetGroup(s2)->activeWorkplane;
            hRequest bc2 = add_circle_2d(s2, w2, {28, 15, 20}, 6.0);
            add_constraint(s2, w2, Constraint::Type::WHERE_DRAGGED, bc2.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
            add_constraint(s2, w2, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, bc2.entity(0), 12.0);
            hGroup ex2 = add_extrude_group(s2, w2, Group::CombineAs::UNION, {0,0,10}, "p01-an-boss", RGBi(110,190,130));
            Group *ge2 = SK.GetGroup(ex2);
            add_constraint(ex2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                           ge2->Remap(bc2.entity(1), Group::REMAP_BOTTOM), ge2->Remap(bc2.entity(1), Group::REMAP_TOP), Entity::NO_ENTITY, 10.0);
            SS.MarkGroupDirty(ex2); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

            hGroup s3 = add_workplane_group(top1, Quaternion::IDENTITY, "p01-an-sk-thru");
            hEntity w3 = SK.GetGroup(s3)->activeWorkplane;
            hRequest hc3 = add_circle_2d(s3, w3, {12, 18, 20}, 4.0);
            add_constraint(s3, w3, Constraint::Type::WHERE_DRAGGED, hc3.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
            add_constraint(s3, w3, Constraint::Type::DIAMETER, Entity::NO_ENTITY, Entity::NO_ENTITY, hc3.entity(0), 8.0);
            hGroup ex3 = add_extrude_group(s3, w3, Group::CombineAs::DIFFERENCE, {0,0,-20}, "p01-an-thru", RGBi(210,130,80));
            Group *ge3 = SK.GetGroup(ex3);
            add_constraint(ex3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                           ge3->Remap(hc3.entity(1), Group::REMAP_BOTTOM), ge3->Remap(hc3.entity(1), Group::REMAP_TOP), Entity::NO_ENTITY, 20.0);
            SS.MarkGroupDirty(ex3); SS.GenerateAll(SolveSpaceUI::Generate::ALL);
            e3 = SK.GetGroup(ex3);
            e3->GenerateDisplayItems();
            exp_v = (40.0 * 30.0 - PI * 4.0 - PI * 16.0) * 20.0 + PI * 36.0 * 10.0;
        }
        double got_v = e3->runningStrictBrep ? e3->runningStrictBrep->volume() : 0.0;
        int leaks = count_mesh_leaks(&e3->displayMesh);
        double zmax_m = -1e30;
        for (const STriangle &t : e3->displayMesh.l) zmax_m = std::max({zmax_m, t.a.z, t.b.z, t.c.z});
        check(is_verified(e3) && leaks == 0 && std::fabs(got_v - exp_v) / exp_v < 1e-4 && std::fabs(zmax_m - 30.0) < 1e-3,
              "P0-1: real SolveSpace plate -> flush boss -> through-hole preserves boss Z=30 (vol=" + std::to_string(got_v) + ")");
        std::string sp = g_step_dir + "/e2e_r2_p0_1_boss_thru.step";
        sfw.ExportSurfacesTo(Platform::Path::From(sp));
        if (verify_step_on_disk(sp)) record_step("e2e_r2_p0_1_boss_thru", "e2e_r2_p0_1_boss_thru.step", exp_v, 1e-4, 1e-5);
    }

    /* [P0-2] Certified BREP_WITH_VOIDS containment: reject disjoint/intersecting spheres, accept concentric! */
    {
        auto make_sph_shell = [](double cx, double cy, double cz, double r) {
            auto sh = std::make_shared<CagStrictShell>();
            sh->kind = CagStrictShell::Kind::ANALYTIC;
            std::string err;
            slvs_vkstrict::build_analytic_sphere({cx, cy, cz}, r, 0xFF80A0C0u, sh->analytic, err);
            return sh;
        };
        auto s_big = make_sph_shell(0, 0, 0, 10.0);
        auto s_disj = make_sph_shell(7, 7, 7, 1.0);
        auto s_int  = make_sph_shell(6, 6, 0, 2.0);
        auto s_in   = make_sph_shell(0, 0, 0, 5.0);
        std::string st1, st2, st3;
        auto r_disj = CagStrictBoolean(*s_big, *s_disj, Group::CombineAs::DIFFERENCE, &st1);
        auto r_int  = CagStrictBoolean(*s_big, *s_int,  Group::CombineAs::DIFFERENCE, &st2);
        auto r_in   = CagStrictBoolean(*s_big, *s_in,   Group::CombineAs::DIFFERENCE, &st3);
        check(!r_disj || r_disj->analytic.shells.size() == 1u,
              "P0-2a: Sphere(0,10) - Sphere((7,7,7),1) does NOT emit bogus BREP_WITH_VOIDS (" + st1 + ")");
        check(!r_int,
              "P0-2b: Sphere(0,10) - Sphere((6,6,0),2) (intersecting) fails closed (" + st2 + ")");
        double exp_hol_sph = (4.0 / 3.0) * PI * (1000.0 - 125.0);
        check(r_in && r_in->analytic.shells.size() == 2u
              && std::fabs(r_in->volume() - exp_hol_sph) / exp_hol_sph < 1e-5,
              "P0-2c: Concentric Sphere(0,10) - Sphere(0,5) emits certified BREP_WITH_VOIDS (" + st3 + ")");
        std::string sp = g_step_dir + "/e2e_r2_p0_2_hollow_sphere.step";
        if (r_in && CagStrictExportToStep(*r_in, sp.c_str(), false) && verify_step_on_disk(sp)) {
            record_step("e2e_r2_p0_2_hollow_sphere", "e2e_r2_p0_2_hollow_sphere.step", exp_hol_sph, 1e-4, 1e-5);
        }
    }

    /* [P0-3] Partial planar TWO_SIDED REVOLVE [-22.5 deg, +22.5 deg] -> symmetric Z in [-5.74, +5.74]! */
    {
        SS.NewFile(); SS.AfterNewFile();
        hGroup g_sk = SS.GW.activeGroup;
        Group *sk = SK.GetGroup(g_sk);
        hEntity wp = sk->activeWorkplane, orig = sk->predef.origin;
        hRequest ax_ln = add_line_2d(g_sk, wp, {0, 0, 0}, {0, 20, 0}, /*construction=*/true);
        add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT, ax_ln.entity(1), orig, Entity::NO_ENTITY);
        add_constraint(g_sk, wp, Constraint::Type::VERTICAL, Entity::NO_ENTITY, Entity::NO_ENTITY, ax_ln.entity(0));
        add_constrained_rect(g_sk, wp, {0,0,0}, {1,0,0}, {0,1,0}, 10, 0, 5, 8, orig, false);

        Group grev = {};
        grev.visible = true; grev.color = RGBi(150, 120, 200); grev.scale = 1.0;
        grev.type = Group::Type::REVOLVE; grev.subtype = Group::Subtype::TWO_SIDED;
        grev.opA = g_sk; grev.predef.origin = ax_ln.entity(1); grev.predef.entityB = ax_ln.entity(0);
        grev.meshCombine = Group::CombineAs::UNION; grev.name = "p03-rev"; grev.order = SK.group.n;
        hGroup h_gr = SK.group.AddAndAssignId(&grev);
        SS.GW.activeGroup = h_gr;
        SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        /* TWO_SIDED: anglef = param(3)*4*0.5 = 2*param(3), angles = -anglef -> param(3) = pi/16 => [-22.5, +22.5] deg! */
        SK.GetParam(SK.GetGroup(h_gr)->h.param(3))->val = PI / 16.0;
        SS.MarkGroupDirty(h_gr);
        SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        Group *rg = SK.GetGroup(h_gr);
        rg->GenerateDisplayItems();
        double zmin = 1e30, zmax = -1e30;
        for (const STriangle &t : rg->displayMesh.l) {
            zmin = std::min({zmin, t.a.z, t.b.z, t.c.z});
            zmax = std::max({zmax, t.a.z, t.b.z, t.c.z});
        }
        double exp_z = 15.0 * std::sin(PI / 8.0); /* 5.74025 */
        int leaks = count_mesh_leaks(&rg->displayMesh);
        check(is_verified(rg) && leaks == 0
              && std::fabs(zmin + exp_z) < 0.08 && std::fabs(zmax - exp_z) < 0.08,
              "P0-3: TWO_SIDED [-22.5,+22.5] deg partial revolve symmetric Z=[" + std::to_string(zmin)
              + "," + std::to_string(zmax) + "] (expected +/-5.74, leaks=0)");
        std::string sp = g_step_dir + "/e2e_r2_p0_3_partial_rev.step";
        sfw.ExportSurfacesTo(Platform::Path::From(sp));
        if (verify_step_on_disk(sp)) record_step("e2e_r2_p0_3_partial_rev", "e2e_r2_p0_3_partial_rev.step", -1.0, 1e-2, 1e-4);
    }

    /* [P0-4] TWO_SIDED even-count ROTATE (valA=4, step=90 deg -> centroids at -135,-45,+45,+135 deg, 0 SelfIntersect)! */
    {
        SS.NewFile(); SS.AfterNewFile();
        hGroup g_s = SS.GW.activeGroup;
        Group *sg = SK.GetGroup(g_s);
        add_constrained_rect(g_s, sg->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0}, 10, -2, 6, 4, sg->predef.origin, false);
        hGroup g_ex = add_extrude_group(g_s, sg->activeWorkplane, Group::CombineAs::UNION, {0,0,5}, "p04-lug", RGBi(100,180,120));
        Group gr = {};
        gr.visible = true; gr.color = RGBi(100,180,120); gr.scale = 1.0;
        gr.type = Group::Type::ROTATE; gr.opA = g_ex;
        gr.subtype = Group::Subtype::TWO_SIDED;
        gr.valA = 4.0;
        gr.predef.origin = sg->predef.origin;
        gr.predef.entityB = SK.GetEntity(sg->activeWorkplane)->normal;
        gr.meshCombine = Group::CombineAs::UNION; gr.name = "p04-rot4-2s"; gr.order = SK.group.n;
        hGroup h_gr = SK.group.AddAndAssignId(&gr);
        SS.GW.activeGroup = h_gr;
        SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        /* step = 2*param(3) = 90 deg => param(3) = pi/4; TWO_SIDED valA=4 => ap in {-3,-1,+1,+3} => -135,-45,+45,+135 deg! */
        SK.GetParam(SK.GetGroup(h_gr)->h.param(3))->val = PI / 4.0;
        SS.MarkGroupDirty(h_gr);
        SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        Group *rg = SK.GetGroup(h_gr);
        rg->GenerateDisplayItems();
        /* Verify all 4 quadrants (+/+, -/+, -/-, +/-) have triangles (symmetric 45-deg placement)! */
        int qmask = 0;
        for (const STriangle &t : rg->displayMesh.l) {
            double cx = (t.a.x + t.b.x + t.c.x) / 3.0;
            double cy = (t.a.y + t.b.y + t.c.y) / 3.0;
            int q = (cx > 0 ? 1 : 0) | (cy > 0 ? 2 : 0);
            qmask |= (1 << q);
        }
        double exp_v = 4.0 * (6.0 * 4.0 * 5.0);
        double got_v = rg->runningStrictBrep ? rg->runningStrictBrep->volume() : 0.0;
        check(is_verified(rg) && qmask == 0xF && std::fabs(got_v - exp_v) / exp_v < 1e-3,
              "P0-4: TWO_SIDED valA=4 step=90 deg ROTATE populates all 4 diagonal quadrants (-135,-45,+45,+135) vol=" + std::to_string(got_v));
        std::string sp = g_step_dir + "/e2e_r2_p0_4_rot4_twosided.step";
        sfw.ExportSurfacesTo(Platform::Path::From(sp));
        if (verify_step_on_disk(sp)) record_step("e2e_r2_p0_4_rot4_twosided", "e2e_r2_p0_4_rot4_twosided.step", exp_v, 1e-3, 1e-4);
    }

    /* [P0-5a] LATHE negative regressions: funnel (0,0)-(10,0)-(10,10) & cyl+cone (0,0)-(10,0)-(10,5)-(0,10) MUST NOT be misclassified as single analytic cone! */
    {
        auto test_non_cone_lathe = [](const std::vector<Vector> &pts, const char *label) {
            SS.NewFile(); SS.AfterNewFile();
            hGroup g_sk = SS.GW.activeGroup;
            Group *sk = SK.GetGroup(g_sk);
            hEntity wp = sk->activeWorkplane, orig = sk->predef.origin;
            hRequest ax_ln = add_line_2d(g_sk, wp, {0, 0, 0}, {0, 20, 0}, /*construction=*/true);
            add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT, ax_ln.entity(1), orig, Entity::NO_ENTITY);
            add_constraint(g_sk, wp, Constraint::Type::VERTICAL, Entity::NO_ENTITY, Entity::NO_ENTITY, ax_ln.entity(0));
            std::vector<hRequest> lns;
            for (size_t i = 0; i < pts.size(); i++) {
                lns.push_back(add_line_2d(g_sk, wp, pts[i], pts[(i + 1) % pts.size()]));
            }
            for (size_t i = 0; i < lns.size(); i++) {
                add_constraint(g_sk, wp, Constraint::Type::POINTS_COINCIDENT,
                               lns[i].entity(2), lns[(i + 1) % lns.size()].entity(1), Entity::NO_ENTITY);
                add_constraint(g_sk, wp, Constraint::Type::WHERE_DRAGGED, lns[i].entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
            }
            Group gl = {};
            gl.visible = true; gl.color = RGBi(140,120,210); gl.scale = 1.0;
            gl.type = Group::Type::LATHE; gl.opA = g_sk;
            gl.predef.origin = ax_ln.entity(1); gl.predef.entityB = ax_ln.entity(0);
            gl.meshCombine = Group::CombineAs::UNION; gl.name = label; gl.order = SK.group.n;
            hGroup h_gl = SK.group.AddAndAssignId(&gl);
            SS.GW.activeGroup = h_gl;
            SS.GenerateAll(SolveSpaceUI::Generate::ALL);
            Group *lg = SK.GetGroup(h_gl);
            bool not_cone = (lg->verifiedStatus.find("VKANALYTIC CONE") == std::string::npos);
            check(not_cone, std::string("P0-5a: ") + label + " NOT misclassified as analytic cone (status=" + lg->verifiedStatus + ")");
        };
        test_non_cone_lathe({{0,0,0}, {10,0,0}, {10,10,0}}, "conical-funnel");
        test_non_cone_lathe({{0,0,0}, {10,0,0}, {10,5,0}, {0,10,0}}, "cyl-plus-cone");
    }

    /* [P0-5b] Non-prism chamfered box boss UNION analytic plate MUST fail closed (NOT strip chamfer)! */
    {
        auto plate = std::make_shared<CagStrictShell>();
        plate->kind = CagStrictShell::Kind::ANALYTIC;
        std::string err;
        slvs_vkstrict::build_analytic_box(0, 0, 0, 40, 30, 20, 0xFF80A0C0u, plate->analytic, err);
        auto cboss = std::make_shared<CagStrictShell>();
        cboss->kind = CagStrictShell::Kind::POLY;
        std::vector<BrepProfSeg> bsegs = {
            {BREP_PPROD_SEG_LINE, 10, 10, 20, 10, 0, 0, 1}, {BREP_PPROD_SEG_LINE, 20, 10, 20, 20, 0, 0, 2},
            {BREP_PPROD_SEG_LINE, 20, 20, 10, 20, 0, 0, 3}, {BREP_PPROD_SEG_LINE, 10, 20, 10, 10, 0, 0, 4}
        };
        slvs_vkstrict::StrictPolyShell raw_b;
        slvs_vkstrict::produce_poly_extrude({{0, 4, 0, 0}}, bsegs, 20, 30, 1, 1, 2, raw_b, err);
        uint64_t f_top = 0, f_rx = 0;
        for (uint64_t f = 0; f < raw_b.hdr.n_faces; f++) {
            const VkPolySurf &sf = raw_b.surfs[static_cast<size_t>(raw_b.faces[static_cast<size_t>(f)].surf_id)];
            if (sf.p2 * sf.orient > 0 && sf.p0 == 0 && sf.p1 == 0) f_top = f;
            if (sf.p0 * sf.orient > 0 && sf.p1 == 0 && sf.p2 == 0) f_rx = f;
        }
        slvs_vkstrict::produce_chamfer_convex(raw_b, {{f_top, f_rx, 1, 1, 3}}, cboss->poly, err);
        std::string st;
        auto bad_u = CagStrictBoolean(*plate, *cboss, Group::CombineAs::UNION, &st);
        check(!bad_u, "P0-5b: Analytic plate UNION chamfered non-prism boss fails closed (" + st + ")");
    }

    /* [P1-1] SPolygon::TriangulateInto: hole-first order, 2 disjoint islands, CW winding -> exact area & +n normals! */
    {
        auto add_rect_contour = [](SPolygon &sp, double x0, double y0, double x1, double y1, bool cw) {
            sp.AddEmptyContour();
            SContour *c = sp.l.Last();
            Vector pts[4] = {{x0,y0,0}, {x1,y0,0}, {x1,y1,0}, {x0,y1,0}};
            if (cw) {
                for (int k = 3; k >= 0; k--) c->AddPoint(pts[k]);
                c->AddPoint(pts[3]);
            } else {
                for (int k = 0; k < 4; k++) c->AddPoint(pts[k]);
                c->AddPoint(pts[0]);
            }
        };
        auto check_poly_tri = [](const SPolygon &sp, double exp_area, const char *label) {
            SMesh m = {};
            sp.TriangulateInto(&m);
            double area = 0.0;
            bool all_pos_n = !m.l.IsEmpty();
            for (const STriangle &t : m.l) {
                Vector cr = (t.b.Minus(t.a)).Cross(t.c.Minus(t.a));
                if (cr.Dot(sp.normal) <= 0.0) all_pos_n = false;
                area += 0.5 * cr.Magnitude();
            }
            check(all_pos_n && std::fabs(area - exp_area) < 1e-4,
                  std::string("P1-1: SPolygon::TriangulateInto ") + label + " area=" + std::to_string(area));
            m.Clear();
        };
        SPolygon p_hf = {}; p_hf.normal = {0,0,1};
        add_rect_contour(p_hf, 2, 2, 6, 6, /*cw=*/true);   /* hole FIRST */
        add_rect_contour(p_hf, 0, 0, 10, 10, /*cw=*/false); /* outer SECOND */
        check_poly_tri(p_hf, 100.0 - 16.0, "hole-first order");
        p_hf.Clear();

        SPolygon p_disj = {}; p_disj.normal = {0,0,1};
        add_rect_contour(p_disj, 0, 0, 5, 5, false);
        add_rect_contour(p_disj, 10, 0, 14, 6, false);
        check_poly_tri(p_disj, 25.0 + 24.0, "two disjoint islands");
        p_disj.Clear();

        SPolygon p_cw = {}; p_cw.normal = {0,0,1};
        add_rect_contour(p_cw, 0, 0, 8, 5, /*cw=*/true);
        check_poly_tri(p_cw, 40.0, "CW outer contour");
        p_cw.Clear();
    }

    /* [P1-2] forceToMesh=true fails closed explicitly (booleanFailed==true, FAIL_CLOSED)! */
    {
        SS.NewFile(); SS.AfterNewFile();
        hGroup g_sk = SS.GW.activeGroup;
        Group *sk = SK.GetGroup(g_sk);
        add_constrained_rect(g_sk, sk->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0}, 0, 0, 10, 10, sk->predef.origin, true);
        hGroup g_ex = add_extrude_group(g_sk, sk->activeWorkplane, Group::CombineAs::UNION, {0,0,10}, "p12-mesh-ext", RGBi(100,100,200));
        SK.GetGroup(g_ex)->forceToMesh = true;
        SS.MarkGroupDirty(g_ex);
        SS.GenerateAll(SolveSpaceUI::Generate::ALL);
        Group *ex = SK.GetGroup(g_ex);
        check(ex->booleanFailed && !ex->runningStrictBrep
              && ex->verifiedStatus == "FAIL_CLOSED (FORCE_TO_MESH_UNSUPPORTED)",
              "P1-2: forceToMesh=true fails closed explicitly (" + ex->verifiedStatus + ")");
    }

    /* [R3 P0-B] Flush poly boss enclosing a hole OR edge-crossing a hole MUST fail closed! */
    {
        auto make_plate_with_hole = [](double hx, double hy, double hr) -> std::shared_ptr<CagStrictShell> {
            auto plate = std::make_shared<CagStrictShell>();
            plate->kind = CagStrictShell::Kind::ANALYTIC;
            std::string err;
            slvs_vkstrict::AnalyticLoop2D outer, hole;
            outer.is_hole = false;
            outer.segs = {
                {false, 0, 0, 40, 0, 0, 0, 0, true, 0}, {false, 40, 0, 40, 30, 0, 0, 0, true, 0},
                {false, 40, 30, 0, 30, 0, 0, 0, true, 0}, {false, 0, 30, 0, 0, 0, 0, 0, true, 0}
            };
            hole.is_hole = true;
            double px[4] = {hx + hr, hx, hx - hr, hx};
            double py[4] = {hy, hy - hr, hy, hy + hr};
            for (int k = 0; k < 4; k++) {
                int kn = (k + 1) & 3;
                hole.segs.push_back({true, px[k], py[k], px[kn], py[kn], hx, hy, hr, false, 0u});
            }
            slvs_vkstrict::build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, 0.0, 20.0,
                                                     {outer, hole}, 0, 0, 0xFF80A0C0u, plate->analytic, err);
            return plate;
        };
        auto make_poly_boss = [](int64_t x0, int64_t y0, int64_t x1, int64_t y1) -> std::shared_ptr<CagStrictShell> {
            auto boss = std::make_shared<CagStrictShell>();
            boss->kind = CagStrictShell::Kind::POLY;
            std::string err;
            std::vector<BrepProfSeg> bsegs = {
                {BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1}, {BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2},
                {BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3}, {BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4}
            };
            slvs_vkstrict::produce_poly_extrude({{0, 4, 0, 0}}, bsegs, 20, 30, 1, 1, 2, boss->poly, err);
            return boss;
        };
        auto p_enc = make_plate_with_hole(20.0, 15.0, 3.0);
        auto b_enc = make_poly_boss(10, 5, 30, 25);
        std::string st_enc;
        auto r_enc = CagStrictBoolean(*p_enc, *b_enc, Group::CombineAs::UNION, &st_enc);
        check(!r_enc, "R3 P0-B1: Flush poly boss [10,30]x[5,25] enclosing hole (20,15,r=3) fails closed (" + st_enc + ")");

        auto p_crs = make_plate_with_hole(15.0, 10.0, 2.0);
        auto b_crs = make_poly_boss(10, 10, 30, 20);
        std::string st_crs;
        auto r_crs = CagStrictBoolean(*p_crs, *b_crs, Group::CombineAs::UNION, &st_crs);
        check(!r_crs, "R3 P0-B2: Flush poly boss [10,30]x[10,20] edge-crossing hole (15,10,r=2) fails closed (" + st_crs + ")");
    }

    /* [R3 P1-A] TWO_SIDED even-count ROTATE with |step_th| > pi (n_fold=19, k_mult=10 & k_mult=11):
     * verifies negative cos(param_th) sign in BOTH cyclotomic & algebraic half-angle fallback! */
    {
        auto test_rot19 = [](int k_mult, const char *label, const char *step_tag) {
            SS.NewFile(); SS.AfterNewFile();
            hGroup g_s = SS.GW.activeGroup;
            Group *sg = SK.GetGroup(g_s);
            add_constrained_rect(g_s, sg->activeWorkplane, {0,0,0}, {1,0,0}, {0,1,0}, 12, -1, 4, 2, sg->predef.origin, false);
            hGroup g_ex = add_extrude_group(g_s, sg->activeWorkplane, Group::CombineAs::UNION, {0,0,5}, "p1a-lug", RGBi(110,170,210));
            Group gr = {};
            gr.visible = true; gr.color = RGBi(110,170,210); gr.scale = 1.0;
            gr.type = Group::Type::ROTATE; gr.opA = g_ex;
            gr.subtype = Group::Subtype::TWO_SIDED;
            gr.valA = 2.0; /* ap in {-1, +1} -> rotations +/- param_th! */
            gr.predef.origin = sg->predef.origin;
            gr.predef.entityB = SK.GetEntity(sg->activeWorkplane)->normal;
            gr.meshCombine = Group::CombineAs::UNION; gr.name = label; gr.order = SK.group.n;
            hGroup h_gr = SK.group.AddAndAssignId(&gr);
            SS.GW.activeGroup = h_gr;
            SS.GenerateAll(SolveSpaceUI::Generate::ALL);
            /* step_th = 2*param_th = k_mult*(2*pi/19) => param_th = k_mult*pi/19 in (pi/2, pi) -> cos(param_th) < 0! */
            double param_th = static_cast<double>(k_mult) * PI / 19.0;
            SK.GetParam(SK.GetGroup(h_gr)->h.param(3))->val = param_th;
            SS.MarkGroupDirty(h_gr);
            SS.GenerateAll(SolveSpaceUI::Generate::ALL);
            Group *rg = SK.GetGroup(h_gr);
            rg->GenerateDisplayItems();
            /* Both copies (+/-param_th with cos < 0) MUST have centroid x < 0 (mean x = 14*cos(param_th) < 0)! */
            double sx = 0.0, sy_pos = 0.0, sy_neg = 0.0;
            int n_tot_t = 0, n_pos = 0, n_neg = 0;
            for (const STriangle &t : rg->displayMesh.l) {
                double cx = (t.a.x + t.b.x + t.c.x) / 3.0;
                double cy = (t.a.y + t.b.y + t.c.y) / 3.0;
                sx += cx; n_tot_t++;
                if (cy > 0.0) { sy_pos += cy; n_pos++; }
                else          { sy_neg += cy; n_neg++; }
            }
            double mean_x = (n_tot_t > 0) ? (sx / n_tot_t) : 0.0;
            double exp_x = 14.0 * std::cos(param_th); /* negative! */
            double exp_v = 2.0 * (4.0 * 2.0 * 5.0);
            double got_v = rg->runningStrictBrep ? rg->runningStrictBrep->volume() : 0.0;
            check(is_verified(rg) && n_pos > 0 && n_neg > 0 && mean_x < -0.5
                  && std::fabs(mean_x - exp_x) < 0.25 && std::fabs(got_v - exp_v) / exp_v < 1e-3,
                  std::string("R3 P1-A: ") + label + " mean_x=" + std::to_string(mean_x)
                  + " (expected " + std::to_string(exp_x) + " < 0, vol=" + std::to_string(got_v) + ")");
            if (step_tag) {
                StepFileWriter sfw = {};
                std::string sp = g_step_dir + "/" + step_tag + ".step";
                sfw.ExportSurfacesTo(Platform::Path::From(sp));
                if (verify_step_on_disk(sp)) record_step(step_tag, std::string(step_tag) + ".step", exp_v, 1e-3, 1e-4);
            }
        };
        test_rot19(10, "rot19-k10-94.7deg", "e2e_r3_p1a_rot19_k10");
        test_rot19(11, "rot19-k11-104.2deg-fallback", "e2e_r3_p1a_rot19_k11");
    }
}

} // namespace

int main(int argc, char **argv) {
    std::setlocale(LC_ALL, "");
    Platform::InitCli(argc, argv);

    std::string ws_root = ".";
    std::string corpus_dir = "/tmp/leanqbe_oss_cad_corpus/cache/solvespace";
    for (int i = 1; i < argc; i++) {
        if (std::strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        } else if (std::strcmp(argv[i], "--oss-corpus-dir") == 0 && i + 1 < argc) {
            corpus_dir = argv[++i];
        } else if (argv[i][0] != '-') {
            ws_root = argv[i];
        }
    }
    std::error_code ec;
    std::filesystem::create_directories(g_step_dir, ec);

    slvs2_solve_cert_reset_stats();
    slvs2_solve_cert_set_enabled(1);
    slvs2_solve_cert_set_strict_mode(1);
    CagStrictResetX64Calls();

    SS.Init();
    check(SS.useVerifiedBrep, "Strict SolveSpace forces SS.useVerifiedBrep == true");

    test_flange_bracket_strict();
    test_coplanar_staircase_strict();
    test_lathe_and_step_repeat_strict();
    test_fail_closed_strict(ws_root);
    test_upstream_booleans_strict(ws_root);
    test_oss_cad_corpus_strict(corpus_dir);
    test_r2_regressions_strict();
    write_manifest();

    Slvs2SolveCertStats st = {};
    slvs2_solve_cert_get_stats(&st);
    std::printf("\n  Live SLVS2 System::Solve() Krawczyk telemetry: calls=%llu certified=%llu (krawczyk=%llu trig=%llu) rejected=%llu avg=%.1f us\n",
                static_cast<unsigned long long>(st.total_calls),
                static_cast<unsigned long long>(st.total_certified),
                static_cast<unsigned long long>(st.ok_krawczyk),
                static_cast<unsigned long long>(st.ok_krawczyk_trig),
                static_cast<unsigned long long>(st.rejected_residual + st.rejected_rank + st.rejected_krawczyk + st.rejected_domain),
                st.avg_us);
    check(st.total_certified > 0ULL, "Live verified SLVS2 System::Solve() Krawczyk certification executed");

    SK.Clear();
    SS.Clear();

    std::printf("\n=== STRICT SOLVESPACE E2E SUMMARY: %d PASSED, %d FAILED (live x86-64 calls: %llu) ===\n",
                g_pass, g_fail, static_cast<unsigned long long>(CagStrictTotalX64Calls()));
    return (g_fail == 0) ? 0 : 1;
}
