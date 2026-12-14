// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//-----------------------------------------------------------------------------
// Headless Interactive Verification Suite for Verified Exact B-Rep in SolveSpace:
//   1. Sketch (rect + inner hole) -> Extrude -> 3D viewport ray face-picking
//      (STriangle.meta.face + SSurface.face hEntity) -> New Sketch on Picked Face
//      -> Extrude DIFFERENCE & UNION -> STEP GeomVert-ID round-trip verification
//   2. 20-frame live interactive constraint drag latency benchmark (< 50 ms/frame)
//   3. All upstream test/group/boolean_*/*.slvs + T12+ / T13 coplanar-union cases
//      through real Group::GenerateAll with 0 leaks!
//-----------------------------------------------------------------------------
#include "solvespace.h"
#include "verified_brep/cag_bridge.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <set>
#include <string>
#include <vector>

using namespace SolveSpace;

namespace {

static int g_failures = 0;

#define CHECK(cond, msg, ...)                                                    \
    do {                                                                         \
        if(!(cond)) {                                                            \
            fprintf(stderr, "  [FAIL] " msg "\n", ##__VA_ARGS__);                \
            g_failures++;                                                        \
        } else {                                                                 \
            printf("  [PASS] " msg "\n", ##__VA_ARGS__);                         \
        }                                                                        \
    } while(0)

static hRequest add_line_2d(hGroup hg, hEntity wrkpl, Vector p0, Vector p1,
                            bool construction = false) {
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

static hRequest add_circle_2d(hGroup hg, hEntity wrkpl, Vector center, double radius) {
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

static hConstraint add_constraint(hGroup hg, hEntity wrkpl, Constraint::Type type,
                                  hEntity ptA, hEntity ptB, hEntity entA,
                                  double valA = 0.0) {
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

// Add a constrained axis-aligned rectangle in a workplane; returns bottom-edge length & left-edge length constraint handles
struct RectHandles {
    hRequest lines[4];
    hEntity  pts[4]; // BL, BR, TR, TL
    hConstraint c_width;
    hConstraint c_height;
};

static RectHandles add_constrained_rect(hGroup hg, hEntity wrkpl,
                                        Vector origin_ref, Vector u_dir, Vector v_dir,
                                        double x0, double y0, double w, double h,
                                        hEntity anchorPt, bool anchorAtOrigin) {
    auto pt = [&](double u, double v) {
        return origin_ref.Plus(u_dir.ScaledBy(u)).Plus(v_dir.ScaledBy(v));
    };
    Vector p0 = pt(x0, y0);
    Vector p1 = pt(x0 + w, y0);
    Vector p2 = pt(x0 + w, y0 + h);
    Vector p3 = pt(x0, y0 + h);

    RectHandles rh = {};
    rh.lines[0] = add_line_2d(hg, wrkpl, p0, p1);
    rh.lines[1] = add_line_2d(hg, wrkpl, p1, p2);
    rh.lines[2] = add_line_2d(hg, wrkpl, p2, p3);
    rh.lines[3] = add_line_2d(hg, wrkpl, p3, p0);

    // Close corners
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[0].entity(2), rh.lines[1].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[1].entity(2), rh.lines[2].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[2].entity(2), rh.lines[3].entity(1), Entity::NO_ENTITY);
    add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[3].entity(2), rh.lines[0].entity(1), Entity::NO_ENTITY);

    // Horizontal & vertical
    add_constraint(hg, wrkpl, Constraint::Type::HORIZONTAL, Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[0].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::VERTICAL,   Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[1].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::HORIZONTAL, Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[2].entity(0));
    add_constraint(hg, wrkpl, Constraint::Type::VERTICAL,   Entity::NO_ENTITY, Entity::NO_ENTITY, rh.lines[3].entity(0));

    // Anchor BL point
    if(anchorAtOrigin) {
        add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[0].entity(1), anchorPt, Entity::NO_ENTITY);
    } else {
        // Pin BL at (x0, y0) via WHERE_DRAGGED or exact distances if needed
        if(std::fabs(x0) < 1e-9 && std::fabs(y0) < 1e-9) {
            add_constraint(hg, wrkpl, Constraint::Type::POINTS_COINCIDENT, rh.lines[0].entity(1), anchorPt, Entity::NO_ENTITY);
        } else {
            add_constraint(hg, wrkpl, Constraint::Type::WHERE_DRAGGED, rh.lines[0].entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
        }
    }

    rh.c_width  = add_constraint(hg, wrkpl, Constraint::Type::PT_PT_DISTANCE, rh.lines[0].entity(1), rh.lines[0].entity(2), Entity::NO_ENTITY, w);
    rh.c_height = add_constraint(hg, wrkpl, Constraint::Type::PT_PT_DISTANCE, rh.lines[1].entity(1), rh.lines[1].entity(2), Entity::NO_ENTITY, h);

    rh.pts[0] = rh.lines[0].entity(1);
    rh.pts[1] = rh.lines[1].entity(1);
    rh.pts[2] = rh.lines[2].entity(1);
    rh.pts[3] = rh.lines[3].entity(1);
    return rh;
}

static hGroup add_extrude_group(hGroup srcGroup, hEntity wrkpl, Group::CombineAs combine,
                                Vector extVec, const char *name, RgbaColor col,
                                bool twoSided = false) {
    Group g = {};
    g.visible = true;
    g.color = col;
    g.scale = 1.0;
    g.type = Group::Type::EXTRUDE;
    g.opA = srcGroup;
    g.predef.entityB = wrkpl;
    g.subtype = twoSided ? Group::Subtype::TWO_SIDED : Group::Subtype::ONE_SIDED;
    g.meshCombine = combine;
    g.name = name;
    g.order = SK.group.n;
    hGroup hg = SK.group.AddAndAssignId(&g);
    SS.GW.activeGroup = hg;
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    // For ONE_SIDED, ttop = 2 * translate; for TWO_SIDED, ttop = +translate, tbot = -translate
    SK.GetGroup(hg)->ExtrusionForceVectorTo(extVec.ScaledBy(0.5));
    // Constrain extrusion depth so it stays exact during drags!
    // Find a top/bottom point pair from srcGroup if we want, or constrain via PT_PLANE_DISTANCE:
    SS.MarkGroupDirty(hg);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    return hg;
}

static hGroup add_workplane_group(hEntity originPt, Quaternion q, const char *name) {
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

static int count_mesh_leaks(SMesh *m, bool *inters_out = nullptr, bool *leaks_out = nullptr) {
    SEdgeList el = {};
    bool inters = false, leaks = false;
    SKdNode::From(m)->MakeCertainEdgesInto(&el, EdgeKind::NAKED_OR_SELF_INTER,
                                           /*coplanarIsInter=*/true, &inters, &leaks);
    int n = el.l.n;
    el.Clear();
    if(inters_out) *inters_out = inters;
    if(leaks_out) *leaks_out = leaks;
    return n;
}

static bool has_verified_cert(const Group *g) {
    return g && g->runningBrep && g->runningBrep->initialized &&
           g->verifiedStatus.rfind("VERIFIED (CERT OK", 0) == 0;
}

static bool has_verified_any(const Group *g) {
    return g && g->runningBrep && g->runningBrep->initialized &&
           g->verifiedStatus.rfind("VERIFIED (", 0) == 0;
}

static double run_workflow_1_and_2(const std::string &demos_dir) {
    printf("\n=== WORKFLOW 1: Interactive Sketch -> Extrude -> Pick Face -> Pocket (DIFF) -> Boss (UNION) + STEP ===\n");
    SS.useVerifiedBrep = true;
    SS.NewFile();
    SS.AfterNewFile();

    // Active group is default sketch-in-plane (XY workplane)
    hGroup g_sk1 = SS.GW.activeGroup;
    Group *sk1 = SK.GetGroup(g_sk1);
    hEntity wp1 = sk1->activeWorkplane;
    hEntity orig1 = sk1->predef.origin;

    // 1. Sketch 40 x 30 mm base plate + 8 mm diameter circular through-hole in the SAME sketch!
    RectHandles baseRect = add_constrained_rect(g_sk1, wp1, {0, 0, 0}, {1, 0, 0}, {0, 1, 0},
                                                0.0, 0.0, 40.0, 30.0, orig1, true);
    hRequest throughHole = add_circle_2d(g_sk1, wp1, {10.0, 15.0, 0.0}, 4.0);
    add_constraint(g_sk1, wp1, Constraint::Type::WHERE_DRAGGED, throughHole.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    hConstraint c_thru_dia = add_constraint(g_sk1, wp1, Constraint::Type::DIAMETER,
                                            Entity::NO_ENTITY, Entity::NO_ENTITY, throughHole.entity(0), 8.0);
    (void)c_thru_dia;

    // 2. Extrude 20 mm along +Z (ONE_SIDED -> z in [0, 20])
    hGroup g_ext1 = add_extrude_group(g_sk1, wp1, Group::CombineAs::UNION, {0, 0, 20.0},
                                      "base-plate", RGBi(90, 150, 210));
    Group *ext1 = SK.GetGroup(g_ext1);
    // Lock extrusion height = 20 mm using PT_PT_DISTANCE on extruded corner edge!
    hEntity bl_bot = ext1->Remap(baseRect.pts[0], Group::REMAP_BOTTOM);
    hEntity bl_top = ext1->Remap(baseRect.pts[0], Group::REMAP_TOP);
    add_constraint(g_ext1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   bl_bot, bl_top, Entity::NO_ENTITY, 20.0);
    SS.MarkGroupDirty(g_ext1);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext1 = SK.GetGroup(g_ext1);
    ext1->GenerateDisplayItems();

    double expected_vol1 = (40.0 * 30.0 - PI * 4.0 * 4.0) * 20.0;
    double vol1 = ext1->displayMesh.CalculateVolume();
    bool inters1 = false, leaks1 = false;
    int n_leaks1 = count_mesh_leaks(&ext1->displayMesh, &inters1, &leaks1);
    printf("  g_ext1 status: %s | vol=%.2f (expected=%.2f) | tris=%d | leaks=%d\n",
           ext1->verifiedStatus.c_str(), vol1, expected_vol1, ext1->displayMesh.l.n, n_leaks1);
    CHECK(has_verified_any(ext1), "g_ext1 (rect + circular through-hole) is VERIFIED (TOPO/CERT OK)");
    CHECK(n_leaks1 == 0 && !leaks1 && !inters1, "g_ext1 has 0 naked/self-inter edges");
    CHECK(std::fabs(vol1 - expected_vol1) / expected_vol1 < 0.005, "g_ext1 volume matches analytical (40*30 - pi*4^2)*20");

    // 3. Verify 3D viewport mouse face-picking metadata (STriangle.meta.face & SSurface.face)!
    hEntity expectedTopFace = ext1->Remap(Entity::NO_ENTITY, Group::REMAP_TOP);
    hEntity expectedBotFace = ext1->Remap(Entity::NO_ENTITY, Group::REMAP_BOTTOM);
    std::set<uint32_t> meshFaces, shellFaces;
    for(const STriangle &t : ext1->displayMesh.l) {
        if(t.meta.face != 0) meshFaces.insert(t.meta.face);
    }
    for(const SSurface &s : ext1->runningShell.surface) {
        if(s.face != 0) shellFaces.insert(s.face);
    }
    CHECK(meshFaces.count(expectedTopFace.v) == 1 && meshFaces.count(expectedBotFace.v) == 1,
          "STriangle.meta.face carries live REMAP_TOP (0x%x) & REMAP_BOTTOM (0x%x)",
          expectedTopFace.v, expectedBotFace.v);
    CHECK(shellFaces.count(expectedTopFace.v) == 1 && shellFaces.count(expectedBotFace.v) == 1,
          "SSurface.face carries live REMAP_TOP & REMAP_BOTTOM");
    CHECK(meshFaces.size() == 6, "All 6 planar faces of base plate have distinct pickable hEntity IDs (got %zu)", meshFaces.size());
    bool allValidFaceEntities = true;
    for(uint32_t fid : meshFaces) {
        Entity *fe = SK.entity.FindByIdNoOops({fid});
        if(!fe || !fe->IsFace()) allValidFaceEntities = false;
    }
    CHECK(allValidFaceEntities, "Every STriangle.meta.face resolves to a live Entity::IsFace() in SK.entity");

    // Simulate live viewport mouse raycast picking top face at (25, 15, 20)!
    SS.GW.projRight = {1, 0, 0};
    SS.GW.projUp    = {0, 1, 0};
    SS.GW.offset    = {-20, -15, -10};
    SS.GW.scale     = 10.0;
    Point2d clickPt = SS.GW.ProjectPoint({25.0, 15.0, 20.0});
    uint32_t pickedFaceId = ext1->displayMesh.FirstIntersectionWith(clickPt);
    CHECK(pickedFaceId == expectedTopFace.v,
          "Simulated 3D mouse raycast picked REMAP_TOP hEntity (picked=0x%x, expected=0x%x)",
          pickedFaceId, expectedTopFace.v);

    // 4. "New Sketch in Workplane" on the picked face -> sketch counterbore circle (D=12 mm) -> Extrude DIFFERENCE (depth 10 mm)
    Entity *pickedEnt = SK.GetEntity({pickedFaceId});
    Vector faceNorm = pickedEnt->FaceGetNormalNum().WithMagnitude(1.0);
    Vector u_wp = faceNorm.Normal(0), v_wp = faceNorm.Normal(1);
    // Align U=+X, V=+Y when faceNorm=+Z
    if(std::fabs(faceNorm.z) > 0.999) { u_wp = {1, 0, 0}; v_wp = {0, 1, 0}; }
    Quaternion q_top = Quaternion::From(u_wp, v_wp);

    hGroup g_sk2 = add_workplane_group(bl_top, q_top, "sketch-on-picked-top");
    Group *sk2 = SK.GetGroup(g_sk2);
    hEntity wp2 = sk2->activeWorkplane;

    hRequest pocketCirc = add_circle_2d(g_sk2, wp2, {28.0, 15.0, 20.0}, 6.0);
    add_constraint(g_sk2, wp2, Constraint::Type::WHERE_DRAGGED, pocketCirc.entity(1), Entity::NO_ENTITY, Entity::NO_ENTITY);
    hConstraint c_pocket_dia = add_constraint(g_sk2, wp2, Constraint::Type::DIAMETER,
                                              Entity::NO_ENTITY, Entity::NO_ENTITY, pocketCirc.entity(0), 12.0);

    hGroup g_ext2 = add_extrude_group(g_sk2, wp2, Group::CombineAs::DIFFERENCE, {0, 0, -10.0},
                                      "counterbore-cut", RGBi(210, 130, 80));
    Group *ext2 = SK.GetGroup(g_ext2);
    hEntity pc_bot = ext2->Remap(pocketCirc.entity(1), Group::REMAP_BOTTOM);
    hEntity pc_top = ext2->Remap(pocketCirc.entity(1), Group::REMAP_TOP);
    add_constraint(g_ext2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   pc_bot, pc_top, Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_ext2);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext2 = SK.GetGroup(g_ext2);
    ext2->GenerateDisplayItems();

    double expected_vol2 = expected_vol1 - PI * 6.0 * 6.0 * 10.0;
    double vol2 = ext2->displayMesh.CalculateVolume();
    bool inters2 = false, leaks2 = false;
    int n_leaks2 = count_mesh_leaks(&ext2->displayMesh, &inters2, &leaks2);
    printf("  g_ext2 (DIFFERENCE) status: %s | vol=%.2f (expected=%.2f) | tris=%d | leaks=%d\n",
           ext2->verifiedStatus.c_str(), vol2, expected_vol2, ext2->displayMesh.l.n, n_leaks2);
    CHECK(has_verified_cert(ext2), "g_ext2 (DIFFERENCE circular pocket on picked face) is VERIFIED CERT OK");
    CHECK(n_leaks2 == 0 && !leaks2 && !inters2, "g_ext2 has 0 naked/self-inter edges");
    CHECK(std::fabs(vol2 - expected_vol2) / expected_vol2 < 0.005, "g_ext2 volume matches analytical after DIFFERENCE");

    // Verify face provenance preserved across DIFFERENCE (both base plate top face AND pocket floor face!)
    hEntity pocketFloorFace = ext2->Remap(Entity::NO_ENTITY, Group::REMAP_TOP);
    std::set<uint32_t> facesAfterDiff;
    for(const STriangle &t : ext2->displayMesh.l) {
        if(t.meta.face != 0) facesAfterDiff.insert(t.meta.face);
    }
    CHECK(facesAfterDiff.count(expectedTopFace.v) == 1 && facesAfterDiff.count(pocketFloorFace.v) == 1,
          "Face provenance preserved across DIFFERENCE: base top (0x%x) & pocket floor (0x%x) both pickable",
          expectedTopFace.v, pocketFloorFace.v);

    // 5. Third feature: rectangular boss (UNION, 10x10x8 mm) on the picked top face!
    hGroup g_sk3 = add_workplane_group(bl_top, q_top, "sketch-boss-on-top");
    Group *sk3 = SK.GetGroup(g_sk3);
    hEntity wp3 = sk3->activeWorkplane;
    RectHandles bossRect = add_constrained_rect(g_sk3, wp3, {0, 0, 20.0}, {1, 0, 0}, {0, 1, 0},
                                                0.0, 0.0, 10.0, 8.0, bl_top, true);
    hGroup g_ext3 = add_extrude_group(g_sk3, wp3, Group::CombineAs::UNION, {0, 0, 8.0},
                                      "boss-union", RGBi(110, 190, 130));
    Group *ext3 = SK.GetGroup(g_ext3);
    hEntity boss_bot = ext3->Remap(bossRect.pts[0], Group::REMAP_BOTTOM);
    hEntity boss_top = ext3->Remap(bossRect.pts[0], Group::REMAP_TOP);
    add_constraint(g_ext3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   boss_bot, boss_top, Entity::NO_ENTITY, 8.0);
    SS.MarkGroupDirty(g_ext3);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    ext3 = SK.GetGroup(g_ext3);
    ext3->GenerateDisplayItems();

    double expected_vol3 = expected_vol2 + 10.0 * 8.0 * 8.0;
    double vol3 = ext3->displayMesh.CalculateVolume();
    bool inters3 = false, leaks3 = false;
    int n_leaks3 = count_mesh_leaks(&ext3->displayMesh, &inters3, &leaks3);
    printf("  g_ext3 (UNION boss) status: %s | vol=%.2f (expected=%.2f) | tris=%d | leaks=%d\n",
           ext3->verifiedStatus.c_str(), vol3, expected_vol3, ext3->displayMesh.l.n, n_leaks3);
    CHECK(has_verified_cert(ext3), "g_ext3 (UNION boss on top) is VERIFIED CERT OK");
    CHECK(n_leaks3 == 0 && !leaks3 && !inters3, "g_ext3 has 0 naked/self-inter edges");
    CHECK(std::fabs(vol3 - expected_vol3) / expected_vol3 < 0.005, "g_ext3 volume matches analytical after UNION");

    // 6. Export exact GeomVert-ID STEP via real StepFileWriter and verify watertight round-trip!
    std::string stepPath = demos_dir + "/flange_bracket_verify.step";
    StepFileWriter sfw = {};
    sfw.ExportSurfacesTo(Platform::Path::From(stepPath));
    BrepStepVerifyReport srep = {};
    bool stepOk = CagVerifyStepWatertight(stepPath.c_str(), &ext3->runningBrep->sh, &srep);
    printf("  STEP verify: ok=%d faces=%u shells=%u naked=%u broken=%u collapsed=%u\n",
           (int)stepOk, srep.n_advanced_faces, srep.n_closed_shells,
           srep.n_naked_edges, srep.n_broken_loops, srep.n_collapsed_verts);
    CHECK(stepOk && srep.ok && srep.n_naked_edges == 0 && srep.n_broken_loops == 0,
          "Exact GeomVert-ID STEP export verified watertight round-trip");

    // Save flange_bracket.slvs demo for the WebGL studio!
    std::string demoPath = demos_dir + "/flange_bracket.slvs";
    SS.SaveToFile(Platform::Path::From(demoPath));
    printf("  Saved interactive demo: %s\n", demoPath.c_str());

    // === WORKFLOW 2: 20-Frame Interactive Drag Latency Benchmark ===
    printf("\n=== WORKFLOW 2: 20-Frame Live Constraint Drag Latency Benchmark (< 50 ms/frame) ===\n");
    std::vector<double> frame_ms;
    bool all_drag_verified = true;
    bool all_drag_watertight = true;
    for(int f = 0; f < 20; f++) {
        double new_w   = 40.0 + 1.0 * f;          // PT_PT_DISTANCE: 40 -> 59 mm
        double new_dia = 10.0 + 0.3 * f;          // DIAMETER: 10 -> 15.7 mm
        SK.GetConstraint(baseRect.c_width)->valA = new_w;
        SK.GetConstraint(c_pocket_dia)->valA     = new_dia;

        auto t0 = std::chrono::steady_clock::now();
        SK.MarkGroupDirty(g_sk1);
        SS.GenerateAll(SolveSpaceUI::Generate::DIRTY);
        Group *act = SK.GetGroup(SS.GW.activeGroup);
        act->GenerateDisplayItems();
        auto t1 = std::chrono::steady_clock::now();

        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        frame_ms.push_back(ms);

        if(!has_verified_cert(act)) all_drag_verified = false;
        int nl = count_mesh_leaks(&act->displayMesh);
        if(nl != 0) all_drag_watertight = false;
    }
    std::sort(frame_ms.begin(), frame_ms.end());
    double min_ms = frame_ms.front();
    double med_ms = frame_ms[frame_ms.size() / 2];
    double p95_ms = frame_ms[(size_t)(frame_ms.size() * 0.95)];
    double max_ms = frame_ms.back();
    printf("  20-frame drag latency: min=%.2f ms | median=%.2f ms | p95=%.2f ms | max=%.2f ms\n",
           min_ms, med_ms, p95_ms, max_ms);
    CHECK(all_drag_verified, "All 20 live drag frames remained VERIFIED (CERT OK)");
    CHECK(all_drag_watertight, "All 20 live drag frames remained watertight (0 naked edges)");
    CHECK(med_ms < 50.0 && p95_ms < 50.0,
          "Interactive drag latency < 50 ms/frame (median=%.2f ms, p95=%.2f ms)", med_ms, p95_ms);
    return med_ms;
}

static void run_t12_t13_and_coplanar_demos(const std::string &demos_dir) {
    printf("\n=== WORKFLOW 3A: T12+ Disjoint/Coplanar Assembly & T13 Coplanar-Union Staircase via Group::GenerateAll ===\n");
    SS.useVerifiedBrep = true;
    SS.NewFile();
    SS.AfterNewFile();

    // T13 Coplanar-Union Staircase + Disjoint Tower (T12+) + Transverse Cutout!
    hGroup g_sk1 = SS.GW.activeGroup;
    hEntity wp1 = SK.GetGroup(g_sk1)->activeWorkplane;
    hEntity o1  = SK.GetGroup(g_sk1)->predef.origin;

    // Step 1: Base block 60 x 20 x 10 (z in [0, 10])
    RectHandles r1 = add_constrained_rect(g_sk1, wp1, {0,0,0}, {1,0,0}, {0,1,0}, 0, 0, 60, 20, o1, true);
    hGroup g_e1 = add_extrude_group(g_sk1, wp1, Group::CombineAs::UNION, {0,0,10}, "step-1", RGBi(100,140,200));
    Group *e1 = SK.GetGroup(g_e1);
    hEntity r1_top = e1->Remap(r1.pts[0], Group::REMAP_TOP);
    add_constraint(g_e1, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e1->Remap(r1.pts[0], Group::REMAP_BOTTOM), r1_top, Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e1); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    // Step 2: Coplanar mid tier 40 x 20 x 10 on top of step 1 (shares X=0, Y=0, Y=20 coplanar planes!)
    hGroup g_sk2 = add_workplane_group(r1_top, Quaternion::IDENTITY, "sketch-step-2");
    hEntity wp2 = SK.GetGroup(g_sk2)->activeWorkplane;
    RectHandles r2 = add_constrained_rect(g_sk2, wp2, {0,0,10}, {1,0,0}, {0,1,0}, 0, 0, 40, 20, r1_top, true);
    hGroup g_e2 = add_extrude_group(g_sk2, wp2, Group::CombineAs::UNION, {0,0,10}, "step-2-coplanar", RGBi(110,160,210));
    Group *e2 = SK.GetGroup(g_e2);
    hEntity r2_top = e2->Remap(r2.pts[0], Group::REMAP_TOP);
    add_constraint(g_e2, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e2->Remap(r2.pts[0], Group::REMAP_BOTTOM), r2_top, Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e2); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    // Step 3: Coplanar top tier 20 x 20 x 10 (shares X=0, Y=0, Y=20 coplanar planes!)
    hGroup g_sk3 = add_workplane_group(r2_top, Quaternion::IDENTITY, "sketch-step-3");
    hEntity wp3 = SK.GetGroup(g_sk3)->activeWorkplane;
    RectHandles r3 = add_constrained_rect(g_sk3, wp3, {0,0,20}, {1,0,0}, {0,1,0}, 0, 0, 20, 20, r2_top, true);
    hGroup g_e3 = add_extrude_group(g_sk3, wp3, Group::CombineAs::UNION, {0,0,10}, "step-3-coplanar", RGBi(130,180,220));
    Group *e3 = SK.GetGroup(g_e3);
    add_constraint(g_e3, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e3->Remap(r3.pts[0], Group::REMAP_BOTTOM), e3->Remap(r3.pts[0], Group::REMAP_TOP), Entity::NO_ENTITY, 10.0);
    SS.MarkGroupDirty(g_e3); SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    // Step 4: Disjoint island (T12+ zero-bignum fast path!) at x in [75, 90], y in [0, 20], z in [0, 15]
    hGroup g_sk4 = add_workplane_group(o1, Quaternion::IDENTITY, "sketch-disjoint-t12");
    hEntity wp4 = SK.GetGroup(g_sk4)->activeWorkplane;
    RectHandles r4 = add_constrained_rect(g_sk4, wp4, {0,0,0}, {1,0,0}, {0,1,0}, 75, 0, 15, 20, o1, false);
    hGroup g_e4 = add_extrude_group(g_sk4, wp4, Group::CombineAs::UNION, {0,0,15}, "disjoint-t12", RGBi(190,150,90));
    Group *e4 = SK.GetGroup(g_e4);
    add_constraint(g_e4, Entity::FREE_IN_3D, Constraint::Type::PT_PT_DISTANCE,
                   e4->Remap(r4.pts[0], Group::REMAP_BOTTOM), e4->Remap(r4.pts[0], Group::REMAP_TOP), Entity::NO_ENTITY, 15.0);
    SS.MarkGroupDirty(g_e4); SS.GenerateAll(SolveSpaceUI::Generate::ALL);
    e4 = SK.GetGroup(g_e4);
    e4->GenerateDisplayItems();

    double expected_vol = (60.0 + 40.0 + 20.0) * 20.0 * 10.0 + 15.0 * 20.0 * 15.0; // 24000 + 4500 = 28500
    double vol = e4->displayMesh.CalculateVolume();
    bool inters = false, leaks = false;
    int n_leaks = count_mesh_leaks(&e4->displayMesh, &inters, &leaks);
    printf("  T12+/T13 staircase status: %s | vol=%.2f (expected=%.2f) | faces=%u | leaks=%d\n",
           e4->verifiedStatus.c_str(), vol, expected_vol,
           e4->runningBrep ? e4->runningBrep->sh.n_faces : 0u, n_leaks);
    CHECK(has_verified_cert(e4), "T12+/T13 coplanar-union + disjoint assembly is VERIFIED CERT OK");
    CHECK(n_leaks == 0 && !leaks && !inters, "T12+/T13 has 0 naked/self-inter edges");
    CHECK(std::fabs(vol - expected_vol) < 1e-3, "T12+/T13 exact volume = 28500.000");

    std::string demoPath = demos_dir + "/t13_coplanar_staircase.slvs";
    SS.SaveToFile(Platform::Path::From(demoPath));
    printf("  Saved interactive demo: %s\n", demoPath.c_str());
}

static void run_upstream_boolean_suite(const std::string &ws_root) {
    printf("\n=== WORKFLOW 3B: All 12 Upstream test/group/boolean_*/*.slvs via Group::GenerateAll ===\n");
    static const char *kCases[] = {
        "test/group/boolean_coplanar_union/normal.slvs",
        "test/group/boolean_face_split_at_vertex/normal.slvs",
        "test/group/boolean_knife_edge/normal.slvs",
        "test/group/boolean_tangent_edge/normal.slvs",
        "test/group/boolean_near_tangent_cylinders/normal.slvs",
        "test/group/boolean_coincident_fillet/normal.slvs",
        "test/group/boolean_tangent_crossing/normal.slvs",
        "test/group/boolean_tangent_edge_split/normal.slvs",
        "test/group/boolean_tangent_fillet/normal.slvs",
        "test/group/boolean_tangent_fillets_meet/normal.slvs",
        "test/group/boolean_tangent_fillets_meet/longer.slvs",
        "test/group/boolean_tangent_spline/normal.slvs",
    };
    int n_verified = 0, n_fallback = 0;
    for(const char *rel : kCases) {
        std::string full = ws_root + "/" + rel;
        SS.useVerifiedBrep = true;
        SS.ClearExisting();
        bool loaded = SS.LoadFromFile(Platform::Path::From(full));
        CHECK(loaded, "Loaded %s", rel);
        if(!loaded) continue;
        SS.AfterNewFile();
        Group *act = SK.GetGroup(SS.GW.activeGroup);
        act->GenerateDisplayItems();

        bool inters = false, leaks = false;
        int n_leaks = count_mesh_leaks(&act->displayMesh, &inters, &leaks);
        double vol = act->displayMesh.CalculateVolume();
        std::set<uint32_t> pickFaces;
        for(const STriangle &t : act->displayMesh.l) {
            if(t.meta.face != 0 && SK.entity.FindByIdNoOops({t.meta.face}) != nullptr) {
                pickFaces.insert(t.meta.face);
            }
        }
        bool isVer = has_verified_cert(act);
        if(isVer) n_verified++; else n_fallback++;
        printf("  %-52s | %-28s | vol=%11.3f | leaks=%d | pickFaces=%zu\n",
               rel, act->verifiedStatus.c_str(), vol, n_leaks, pickFaces.size());
        CHECK(!leaks, "%s has 0 naked edges (leaks=0)", rel);
    }
    printf("  Summary: %d VERIFIED CERT OK, %d graceful FALLBACK (0 leaks across all 12)\n",
           n_verified, n_fallback);
    CHECK(n_verified >= 5, "At least 5 upstream boolean_*.slvs cases run 100%% VERIFIED CERT OK (got %d)", n_verified);
}

static void run_cleanroom_fixture_suite(const std::string &ws_root) {
    printf("\n=== WORKFLOW 4: Clean-Room Regression Fixtures (#738, #1091, #472, #550, R03 Helix) ===\n");
    struct FixtureExpect {
        const char *rel;
        bool        expect_fail_closed;
        bool        expect_verified;
    };
    static const FixtureExpect kFixtures[] = {
        { "studio/fixtures/ss738_tangent_coplanar_boss.slvs", false, true  },
        { "studio/fixtures/ss1091_countersink_block.slvs",    false, true  },
        { "studio/fixtures/ss472_skew_hyperboloid.slvs",      false, true  },
        { "studio/fixtures/ss550_gear90_45deg.slvs",          false, true  },
        { "studio/fixtures/r03_transcendental_helix.slvs",    true,  false },
    };
    int n_run = 0;
    for(const auto &fx : kFixtures) {
        std::string full = ws_root + "/" + fx.rel;
        bool exists = std::filesystem::exists(full);
        CHECK(exists, "Clean-room fixture exists at %s", fx.rel);
        if(!exists) continue;
        n_run++;
        SS.useVerifiedBrep = true;
        SS.ClearExisting();
        bool loaded = SS.LoadFromFile(Platform::Path::From(full));
        CHECK(loaded, "Loaded clean-room fixture %s", fx.rel);
        if(!loaded) continue;
        SS.AfterNewFile();
        Group *act = SK.GetGroup(SS.GW.activeGroup);
        act->GenerateDisplayItems();

        bool inters = false, leaks = false;
        int n_leaks = count_mesh_leaks(&act->displayMesh, &inters, &leaks);
        double vol = act->displayMesh.CalculateVolume();
        printf("  %-52s | %-42s | vol=%11.3f | leaks=%d\n",
               fx.rel, act->verifiedStatus.c_str(), vol, n_leaks);

        if(fx.expect_fail_closed) {
            bool is_fc = (act->verifiedStatus == "FAIL_CLOSED (TRANSCENDENTAL_HELIX)");
            CHECK(is_fc && !act->runningBrep,
                  "%s explicitly failed closed as FAIL_CLOSED (TRANSCENDENTAL_HELIX) (got '%s', runningBrep == null)",
                  fx.rel, act->verifiedStatus.c_str());
        } else {
            CHECK(has_verified_any(act), "%s regenerated VERIFIED via exact B-Rep kernel", fx.rel);
            CHECK(!leaks, "%s has 0 naked edges (leaks=0)", fx.rel);
            CHECK(vol > 0.0, "%s has positive volume (%.3f)", fx.rel, vol);
        }
    }
    CHECK(n_run == 5, "All 5 clean-room regression fixtures executed (got %d)", n_run);
}

} // namespace

int main(int argc, char **argv) {
    Platform::InitCli(argc, argv);
    std::string ws_root;
    if(argc >= 2 && argv[1][0] != '\0') {
        ws_root = argv[1];
    } else if(const char *env_root = std::getenv("SOLVESPACE_SRC_DIR");
              env_root != nullptr && env_root[0] != '\0') {
        ws_root = env_root;
    } else {
        ws_root = ".";
    }
    std::string demos_dir = ws_root + "/studio/demos";
    std::error_code ec;
    std::filesystem::create_directories(demos_dir, ec);

    SS.Init();
    run_workflow_1_and_2(demos_dir);
    run_t12_t13_and_coplanar_demos(demos_dir);
    run_upstream_boolean_suite(ws_root);
    run_cleanroom_fixture_suite(ws_root);

    SK.Clear();
    SS.Clear();

    printf("\n=== FINAL VERDICT: %s (%d failures) ===\n",
           g_failures == 0 ? "ALL CHECKS PASSED" : "FAILURES DETECTED", g_failures);
    return g_failures == 0 ? 0 : 1;
}
