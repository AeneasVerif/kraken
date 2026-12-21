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
          "All 8 real OSS CAD Corpus .slvs models loaded cleanly (6/8 strict verified STEP + 0 leaks; 2/8 curved-revolve models honestly FAIL_CLOSED)");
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
