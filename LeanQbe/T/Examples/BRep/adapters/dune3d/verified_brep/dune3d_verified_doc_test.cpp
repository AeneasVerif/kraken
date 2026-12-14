/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * dune3d_verified_doc_test.cpp
 * End-to-end verification of REAL Dune 3D Document + SolidModel::create +
 * SolidModelVerified (brep_exact_core + verified x86-64 machine code) +
 * OCCT 7.9.2 lazy interop bridge!
 *
 * Tests:
 *   1. Real .d3ddoc Extrude Box -> Extrude Circular Through-Hole + Polygonal Blind Pocket
 *      (save JSON -> reload Document::new_from_file -> STL + complete AP214 STEP T31 +
 *       OCCT STEPControl_Reader volume round-trip!)
 *   1b. Single-sketch Multi-Loop Extrude (`brep_make_extrude_general_rat`) with BOTH a
 *       circular hole AND a polygonal hexagonal hole in one sketch!
 *   2. Real .d3ddoc GroupSolidModelOperation (UNION, DIFFERENCE, INTERSECTION) between 2 Bodies
 *   3. Real .d3ddoc GroupLathe (Exact Stereographic Torus & Cylinder)
 *   4. OCCT Interop Bridge: SolidModelVerified Extrude+Diff -> OCCT GroupFillet, GroupChamfer,
 *      GroupLinearArray, and SolidModel::export_projections (HLR SVG) — zero downcast crashes!
 *   5. Head-to-head comparison: reload identical .d3ddoc files under DUNE3D_VERIFIED_BREP=1 vs 0!
 *   6. Shared Face-Workplane Exact Frames: extrude boss/pocket onto an existing axis-aligned face
 *      AND onto an oblique 45-degree beveled parent face in Q(sqrt(2)) (0 coplanar epsilon gap)!
 *   7. Edge-Level TNP R02 Survival: mutate upstream sketch dimensions + add unrelated hole/pocket
 *      -> surviving vertical edge keeps EXACT SAME `m_edges` key & downstream `GroupFillet` stays attached!
 *   8. `EntityArc2D` Mixed Line+Arc Multi-Loop `GroupExtrude` (rounded rect + circular hole, A/B vs OCCT!)
 *   9. General Polygon+Arc `GroupLathe` (360° grooved pulley) & `GroupRevolve` (90° SINGLE + ±60° OFFSET_SYMMETRIC)
 *  10. Native `GroupLinearArray` (disjoint + overlapping certified UNION directly on `SolidModelVerified`, A/B vs OCCT!)
 *  11. Native `GroupMirrorVertical`/`Horizontal` (`det = -1`, `m_include_source = false` & flush `true`, A/B vs OCCT!)
 *  12. Native Arbitrary-n `GroupPolarArray` (`BREP_NF_PRIMITIVE` deg=4/6: n=5 pentagonal bolt circle,
 *      n=7 overlapping 7-spoke hub certified UNION, n=9 nonagonal array — A/B vs OCCT + AP214 STEP!)
 *  13. Live Non-Cascading Fallback Isolation (Tier 1/2/3), ResolvedPredecessor Rule-of-Five,
 *      INTERSECTION fail-closed, conservative curved-surface AABB overlap, hardened Tier 3
 *      re-ingestion (convexity/cap-normal/single-solid), and wrap-around [ARC0, LINE1, ARC2] Cayley loops!
 */
#include "document/document.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group_chamfer.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_fillet.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_mirror_hv.hpp"
#include "document/group/group_polar_array.hpp"
#include "document/group/group_reference.hpp"
#include "document/group/group_revolve.hpp"
#include "document/group/group_sketch.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "document/solid_model/solid_model.hpp"
#include "document/solid_model/solid_model_occ.hpp"
#include "document/solid_model/verified_brep/brep_adapter_common.hpp"
#include "document/solid_model/verified_brep/solid_model_verified.hpp"
#include "document/solid_model/verified_brep/solid_model_verified_internal.hpp"
#include "logger/logger.hpp"
#include "nlohmann/json.hpp"
#include "preferences/preferences.hpp"
#include "util/fs_util.hpp"
#include "util/util.hpp"
#include <glibmm.h>

#include <BRepAlgoAPI_Cut.hxx>
#include <BRepBuilderAPI_Transform.hxx>
#include <BRepCheck_Analyzer.hxx>
#include <BRepGProp.hxx>
#include <BRepPrimAPI_MakeBox.hxx>
#include <BRepPrimAPI_MakeCylinder.hxx>
#include <BRep_Builder.hxx>
#include <GProp_GProps.hxx>
#include <STEPControl_Reader.hxx>
#include <TopExp_Explorer.hxx>
#include <TopoDS_Compound.hxx>
#include <gp_Ax1.hxx>
#include <gp_Trsf.hxx>
#include <glm/gtc/quaternion.hpp>

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <vector>

using namespace dune3d;
namespace fs = std::filesystem;

namespace {

int g_failures = 0;

void check(bool cond, const std::string &msg)
{
    if (!cond) {
        std::cerr << "  [FAIL] " << msg << "\n";
        g_failures++;
    }
    else {
        std::cout << "  [PASS] " << msg << "\n";
    }
}

void add_poly_lines(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, const std::vector<glm::dvec2> &pts)
{
    for (size_t i = 0; i < pts.size(); i++) {
        auto &line = doc.add_entity<EntityLine2D>(UUID::random());
        line.m_group = group_uu;
        line.m_wrkpl = wrkpl_uu;
        line.m_p1 = pts[i];
        line.m_p2 = pts[(i + 1) % pts.size()];
    }
}

void add_rect_lines(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, double x0, double y0, double x1,
                    double y1)
{
    add_poly_lines(doc, group_uu, wrkpl_uu, {{x0, y0}, {x1, y0}, {x1, y1}, {x0, y1}});
}

void add_circle(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, double cx, double cy, double r)
{
    auto &c = doc.add_entity<EntityCircle2D>(UUID::random());
    c.m_group = group_uu;
    c.m_wrkpl = wrkpl_uu;
    c.m_center = {cx, cy};
    c.m_radius = r;
}

void add_line(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, glm::dvec2 p1, glm::dvec2 p2)
{
    auto &l = doc.add_entity<EntityLine2D>(UUID::random());
    l.m_group = group_uu;
    l.m_wrkpl = wrkpl_uu;
    l.m_p1 = p1;
    l.m_p2 = p2;
}

void add_arc(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, glm::dvec2 from, glm::dvec2 to,
             glm::dvec2 center)
{
    auto &a = doc.add_entity<EntityArc2D>(UUID::random());
    a.m_group = group_uu;
    a.m_wrkpl = wrkpl_uu;
    a.m_from = from;
    a.m_to = to;
    a.m_center = center;
}

void add_bezier(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, glm::dvec2 p1, glm::dvec2 p2, glm::dvec2 c1,
                glm::dvec2 c2)
{
    auto &b = doc.add_entity<EntityBezier2D>(UUID::random());
    b.m_group = group_uu;
    b.m_wrkpl = wrkpl_uu;
    b.m_p1 = p1;
    b.m_p2 = p2;
    b.m_c1 = c1;
    b.m_c2 = c2;
}

double compute_faces_signed_volume(const face::Faces &faces)
{
    double v6 = 0.0;
    for (const auto &f : faces) {
        for (const auto &[i0, i1, i2] : f.triangle_indices) {
            const auto &a = f.vertices[i0];
            const auto &b = f.vertices[i1];
            const auto &c = f.vertices[i2];
            double ax = a.x, ay = a.y, az = a.z;
            double bx = b.x, by = b.y, bz = b.z;
            double cx = c.x, cy = c.y, cz = c.z;
            v6 += ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx);
        }
    }
    return v6 / 6.0;
}

struct QVert {
    int64_t x, y, z;
    bool operator==(const QVert &o) const
    {
        return x == o.x && y == o.y && z == o.z;
    }
};
struct QVertH {
    size_t operator()(const QVert &k) const
    {
        return ((size_t)k.x * 73856093ULL) ^ ((size_t)k.y * 19349663ULL) ^ ((size_t)k.z * 83492791ULL);
    }
};
struct EdgeK {
    uint64_t a, b;
    bool operator==(const EdgeK &o) const
    {
        return a == o.a && b == o.b;
    }
};
struct EdgeKH {
    size_t operator()(const EdgeK &k) const
    {
        return (size_t)(k.a * 2654435761ULL ^ (k.b + 0x9e3779b97f4a7c15ULL));
    }
};

int count_faces_naked_edges(const face::Faces &faces)
{
    std::unordered_map<QVert, uint64_t, QVertH> vmap;
    std::unordered_map<EdgeK, int, EdgeKH> ec;
    uint64_t next = 0;
    auto vid = [&](float x, float y, float z) {
        QVert q{(int64_t)std::llround(x * 1e4), (int64_t)std::llround(y * 1e4), (int64_t)std::llround(z * 1e4)};
        auto it = vmap.find(q);
        if (it != vmap.end())
            return it->second;
        uint64_t id = next++;
        vmap.emplace(q, id);
        return id;
    };
    for (const auto &f : faces) {
        for (const auto &[i0, i1, i2] : f.triangle_indices) {
            uint64_t a = vid(f.vertices[i0].x, f.vertices[i0].y, f.vertices[i0].z);
            uint64_t b = vid(f.vertices[i1].x, f.vertices[i1].y, f.vertices[i1].z);
            uint64_t c = vid(f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z);
            if (a != b && b != c && c != a) {
                ec[{a, b}]++;
                ec[{b, c}]++;
                ec[{c, a}]++;
            }
        }
    }
    int naked = 0;
    for (const auto &kv : ec) {
        auto it = ec.find({kv.first.b, kv.first.a});
        if (it == ec.end() || it->second != kv.second)
            naked++;
    }
    return naked;
}

double compute_occ_volume(const TopoDS_Shape &shape)
{
    if (shape.IsNull())
        return 0.0;
    GProp_GProps props;
    BRepGProp::VolumeProperties(shape, props);
    return props.Mass();
}

const Group *find_group_by_name(const Document &doc, const std::string &name)
{
    for (const auto *g : doc.get_groups_sorted()) {
        if (g->m_name == name)
            return g;
    }
    return nullptr;
}

void save_doc(const Document &doc, const fs::path &path)
{
    save_json_to_file(path, doc.serialize());
}

void verify_step_occt_roundtrip(const fs::path &step_path, double expected_vol, const std::string &label)
{
    check(brep_common::verify_step_has_ap214_roots(step_path.c_str()),
          label + " AP214 STEP root product-structure entities present");
    STEPControl_Reader reader;
    IFSelect_ReturnStatus status = reader.ReadFile(step_path.c_str());
    Standard_Integer n_roots = (status == IFSelect_RetDone) ? reader.TransferRoots() : 0;
    TopoDS_Shape shape = (n_roots > 0) ? reader.OneShape() : TopoDS_Shape();
    double occ_vol = compute_occ_volume(shape);
    bool valid = !shape.IsNull() && BRepCheck_Analyzer(shape).IsValid();
    check(status == IFSelect_RetDone && n_roots > 0 && valid && std::abs(occ_vol - expected_vol) < 1e-2,
          label + " OCCT STEPControl_Reader round-trip OK (vol=" + std::to_string(occ_vol) + " vs "
                  + std::to_string(expected_vol) + ")");
}

unsigned int find_vertical_edge(const SolidModel &m, double x, double y, double z_len)
{
    for (const auto &[eid, poly] : m.m_edges) {
        if (poly.size() < 2)
            continue;
        glm::dvec3 a = poly.front(), b = poly.back();
        if (std::abs(a.x - x) < 1e-4 && std::abs(a.y - y) < 1e-4 && std::abs(b.x - x) < 1e-4 && std::abs(b.y - y) < 1e-4
            && std::abs(std::abs(a.z - b.z) - z_len) < 1e-4) {
            return eid;
        }
    }
    return UINT32_MAX;
}

} // namespace

const Preferences &Preferences::get()
{
    static Preferences the_preferences;
    return the_preferences;
}

int main(int argc, char **argv)
{
    Glib::init();
    fs::path out_dir = (argc > 1) ? fs::path(argv[1]) : fs::path("/tmp/dune3d_verified_test_out");
    fs::create_directories(out_dir);

    Logger::get().set_log_handler([](const Logger::Item &it) {
        if (it.level == Logger::Level::INFO && it.domain == Logger::Domain::DOCUMENT) {
            std::cout << "    [LOG] " << it.message << "\n";
        }
        else if (it.level == Logger::Level::CRITICAL) {
            std::cerr << "    [CRIT] " << it.message << " " << it.detail << "\n";
        }
    });

    setenv("DUNE3D_VERIFIED_BREP", "1", 1);
    SolidModelVerified::reset_total_verified_x64_calls();

    /* =====================================================================
     * TEST 1: Extrude Box -> Circular Through-Hole + Polygonal Blind Pocket
     * ===================================================================== */
    std::cout << "\n=== TEST 1: Extrude Box + Circular Through-Hole + Polygonal Pocket (.d3ddoc) ===\n";
    const fs::path doc1_path = out_dir / "test1_pocket.d3ddoc";
    const double expected_vol1 = 20.0 * 16.0 * 10.0 - M_PI * 3.0 * 3.0 * 10.0 - 5.0 * 4.0 * 5.0;
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk1_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk1_uu).m_name = "Sketch Box";
        add_rect_lines(doc, sk1_uu, xy, 0, 0, 20, 16);

        auto &ex1 = doc.insert_group<GroupExtrude>(UUID::random(), sk1_uu);
        ex1.m_name = "Extrude Box";
        ex1.m_wrkpl = xy;
        ex1.m_source_group = sk1_uu;
        ex1.m_dvec = {0, 0, 10};
        ex1.m_operation = IGroupSolidModel::Operation::UNION;

        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), ex1.m_uuid);
        sk2.m_name = "Sketch Hole";
        sk2.m_active_wrkpl = xy;
        add_circle(doc, sk2.m_uuid, xy, 7.0, 8.0, 3.0);

        auto &ex2 = doc.insert_group<GroupExtrude>(UUID::random(), sk2.m_uuid);
        ex2.m_name = "Extrude Hole";
        ex2.m_wrkpl = xy;
        ex2.m_source_group = sk2.m_uuid;
        ex2.m_dvec = {0, 0, 10};
        ex2.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        auto &sk3 = doc.insert_group<GroupSketch>(UUID::random(), ex2.m_uuid);
        sk3.m_name = "Sketch Pocket";
        sk3.m_active_wrkpl = xy;
        add_rect_lines(doc, sk3.m_uuid, xy, 13.0, 6.0, 18.0, 10.0);

        auto &ex3 = doc.insert_group<GroupExtrude>(UUID::random(), sk3.m_uuid);
        ex3.m_name = "Extrude Pocket";
        ex3.m_wrkpl = xy;
        ex3.m_source_group = sk3.m_uuid;
        ex3.m_mode = GroupExtrude::Mode::OFFSET;
        ex3.m_dvec = {0, 0, 10};
        ex3.m_offset_mul = 0.5; /* offset = 5, dvec = 5 -> z in [5, 10] */
        ex3.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc1_path);
    }
    {
        Document loaded = Document::new_from_file(doc1_path);
        const auto *g = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, "Extrude Pocket"));
        check(g != nullptr && g->get_solid_model() != nullptr, "Reloaded Test1 .d3ddoc has final SolidModel");
        const auto *sv = dynamic_cast<const SolidModelVerified *>(g ? g->get_solid_model() : nullptr);
        check(sv != nullptr, "Test1 final SolidModel is SolidModelVerified");
        if (sv) {
            check(sv->m_stats.cert_rc == (int)BREP_OK, "Test1 brep_cert_check == BREP_OK");
            check(sv->m_stats.verified_x64_calls > 0,
                  "Test1 live verified x86-64 calls > 0 (" + std::to_string(sv->m_stats.verified_x64_calls) + ")");
            check(sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0,
                  "Test1 x64 watertight OK & 0 naked edges");
            double vol_err = std::abs(sv->m_stats.exact_volume - expected_vol1);
            check(vol_err < 1e-4, "Test1 exact volume matches analytic (" + std::to_string(sv->m_stats.exact_volume)
                                          + " vs " + std::to_string(expected_vol1) + ")");

            const fs::path stl_path = out_dir / "test1_pocket.stl";
            sv->export_stl(stl_path);
            check(fs::exists(stl_path) && fs::file_size(stl_path) > 84,
                  "Test1 binary STL exported (" + std::to_string(fs::file_size(stl_path)) + " bytes)");

            const fs::path step_path = out_dir / "test1_pocket.step";
            sv->export_step(step_path);
            BrepStepVerifyReport srep{};
            u64 s_rc = brep_verify_step_watertight(step_path.c_str(), &sv->m_shell_acc, &srep);
            check(s_rc == BREP_OK && srep.ok && srep.n_naked_edges == 0 && srep.n_collapsed_verts == 0
                          && srep.n_broken_loops == 0,
                  "Test1 exact STEP AP214 (T31 zero-alias) verified watertight (faces="
                          + std::to_string(srep.n_advanced_faces) + ", edges=" + std::to_string(srep.n_edge_curves)
                          + ", naked=" + std::to_string(srep.n_naked_edges) + ")");
            verify_step_occt_roundtrip(step_path, expected_vol1, "Test1");
            check(sv->m_stats.toponame_sorted_ok && sv->m_stats.toponame_bsearch_ok,
                  "Test1 TopoName-stabilized m_edges sorted & bsearch verified");
        }
    }

    /* =====================================================================
     * TEST 1b: Single-Sketch Multi-Loop Extrude (`brep_make_extrude_general_rat`)
     *          Plate with BOTH a circular hole AND a polygonal hexagonal hole!
     * ===================================================================== */
    std::cout << "\n=== TEST 1b: Single-Sketch Multi-Hole Extrude (Circle + Hex Hole in One Shot) ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Multi-Hole Plate";
        add_rect_lines(doc, sk_uu, xy, 0, 0, 24, 16);
        add_circle(doc, sk_uu, xy, 7.0, 8.0, 2.5);
        /* Exact rational hexagonal hole centered at (17, 8), area = 15.0 */
        add_poly_lines(doc, sk_uu, xy,
                       {{14.5, 8.0}, {15.75, 10.0}, {18.25, 10.0}, {19.5, 8.0}, {18.25, 6.0}, {15.75, 6.0}});

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Extrude Multi-Hole Plate";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 4};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        const double expected = (24.0 * 16.0 - M_PI * 2.5 * 2.5 - 15.0) * 4.0;
        check(sv != nullptr && sv->m_stats.used_multiloop_extrude && sv->m_stats.cert_rc == (int)BREP_OK
                      && sv->m_stats.naked_edges == 0 && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.toponame_sorted_ok && sv->m_stats.toponame_bsearch_ok,
              "Test1b multi-hole sketch (circle + hex) built via single-shot brep_make_extrude_general_rat");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - expected) < 1e-4,
                  "Test1b exact volume matches (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(expected) + ")");
            const fs::path step1b = out_dir / "test1b_multihole.step";
            sv->export_step(step1b);
            BrepStepVerifyReport srep{};
            u64 s_rc = brep_verify_step_watertight(step1b.c_str(), &sv->m_shell_acc, &srep);
            check(s_rc == BREP_OK && srep.ok, "Test1b multi-hole AP214 STEP watertight OK");
            verify_step_occt_roundtrip(step1b, expected, "Test1b");
        }
    }

    /* =====================================================================
     * TEST 2: GroupSolidModelOperation (UNION, DIFFERENCE, INTERSECTION)
     * ===================================================================== */
    std::cout << "\n=== TEST 2: GroupSolidModelOperation UNION / DIFFERENCE / INTERSECTION (.d3ddoc) ===\n";
    const fs::path doc2_path = out_dir / "test2_solid_ops.d3ddoc";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID skA_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(skA_uu).m_name = "Sketch A";
        add_rect_lines(doc, skA_uu, xy, 0, 0, 10, 10);

        auto &exA = doc.insert_group<GroupExtrude>(UUID::random(), skA_uu);
        exA.m_name = "Body A";
        exA.m_wrkpl = xy;
        exA.m_source_group = skA_uu;
        exA.m_dvec = {0, 0, 10};

        /* Body B starts a separate Dune 3D Body */
        auto &skB = doc.insert_group<GroupSketch>(UUID::random(), exA.m_uuid);
        skB.m_name = "Sketch B";
        skB.m_body.emplace();
        skB.m_body->m_name = "Body B";
        skB.m_active_wrkpl = xy;
        add_rect_lines(doc, skB.m_uuid, xy, 5, 5, 15, 15);

        auto &exB = doc.insert_group<GroupExtrude>(UUID::random(), skB.m_uuid);
        exB.m_name = "Body B Extrude";
        exB.m_wrkpl = xy;
        exB.m_source_group = skB.m_uuid;
        exB.m_dvec = {0, 0, 10};

        auto &opU = doc.insert_group<GroupSolidModelOperation>(UUID::random(), exB.m_uuid);
        opU.m_name = "Op Union";
        opU.m_body.emplace();
        opU.m_body->m_name = "Result Union";
        opU.m_operation = IGroupSolidModel::Operation::UNION;
        opU.m_source_group_argument = exA.m_uuid;
        opU.m_source_group_tool = exB.m_uuid;

        auto &opD = doc.insert_group<GroupSolidModelOperation>(UUID::random(), opU.m_uuid);
        opD.m_name = "Op Difference";
        opD.m_body.emplace();
        opD.m_body->m_name = "Result Diff";
        opD.m_operation = IGroupSolidModel::Operation::DIFFERENCE;
        opD.m_source_group_argument = exA.m_uuid;
        opD.m_source_group_tool = exB.m_uuid;

        auto &opI = doc.insert_group<GroupSolidModelOperation>(UUID::random(), opD.m_uuid);
        opI.m_name = "Op Intersection";
        opI.m_body.emplace();
        opI.m_body->m_name = "Result Inter";
        opI.m_operation = IGroupSolidModel::Operation::INTERSECTION;
        opI.m_source_group_argument = exA.m_uuid;
        opI.m_source_group_tool = exB.m_uuid;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc2_path);
    }
    {
        Document loaded = Document::new_from_file(doc2_path);
        struct OpExpect {
            const char *name;
            double vol;
        } ops[] = {
                {"Op Union", 1750.0},
                {"Op Difference", 750.0},
                {"Op Intersection", 250.0},
        };
        for (const auto &oe : ops) {
            const auto *g = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, oe.name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(g ? g->get_solid_model() : nullptr);
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.verified_x64_calls > 0
                          && sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0,
                  std::string(oe.name) + ": SolidModelVerified CERT OK ("
                          + (sv ? sv->verified_status_string() : std::string("NULL")) + ")");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - oe.vol) < 1e-4,
                      std::string(oe.name) + " exact volume == " + std::to_string(oe.vol) + " (got "
                              + std::to_string(sv->m_stats.exact_volume) + ")");
            }
        }
    }

    /* =====================================================================
     * TEST 3: GroupLathe (Exact Stereographic Torus + Cylinder)
     * ===================================================================== */
    std::cout << "\n=== TEST 3: GroupLathe Exact Stereographic Torus & Cylinder (.d3ddoc) ===\n";
    const fs::path doc3_path = out_dir / "test3_lathe.d3ddoc";
    const double expected_torus_vol = 2.0 * M_PI * M_PI * 10.0 * 3.0 * 3.0;
    const double expected_cyl_vol = M_PI * 4.0 * 4.0 * 8.0;
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID zx = ref.get_workplane_zx_uuid(); /* ZX workplane: u = +Z, v = +X */

        UUID skT_uu = doc.get_groups_sorted().back()->m_uuid;
        auto &skT = doc.get_group<GroupSketch>(skT_uu);
        skT.m_name = "Sketch Torus";
        skT.m_active_wrkpl = zx;
        /* In ZX workplane: u = z = 0, v = r = 10, radius = 3 */
        add_circle(doc, skT_uu, zx, 0.0, 10.0, 3.0);

        auto &latheT = doc.insert_group<GroupLathe>(UUID::random(), skT_uu);
        latheT.m_name = "Lathe Torus";
        latheT.m_wrkpl = zx;
        latheT.m_source_group = skT_uu;
        latheT.m_normal = xy; /* normal of XY is +Z */
        latheT.m_origin = {xy, 1};

        auto &skC = doc.insert_group<GroupSketch>(UUID::random(), latheT.m_uuid);
        skC.m_name = "Sketch Cyl";
        skC.m_body.emplace();
        skC.m_body->m_name = "Body Lathe Cyl";
        skC.m_active_wrkpl = zx;
        /* u = z in [0, 8], v = r in [0, 4] */
        add_rect_lines(doc, skC.m_uuid, zx, 0.0, 0.0, 8.0, 4.0);

        auto &latheC = doc.insert_group<GroupLathe>(UUID::random(), skC.m_uuid);
        latheC.m_name = "Lathe Cyl";
        latheC.m_wrkpl = zx;
        latheC.m_source_group = skC.m_uuid;
        latheC.m_normal = xy;
        latheC.m_origin = {xy, 1};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc3_path);
    }
    {
        Document loaded = Document::new_from_file(doc3_path);
        const auto *gT = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, "Lathe Torus"));
        const auto *svT = dynamic_cast<const SolidModelVerified *>(gT ? gT->get_solid_model() : nullptr);
        check(svT != nullptr && svT->m_stats.cert_rc == (int)BREP_OK && svT->m_stats.x64_watertight_ok
                      && svT->m_stats.naked_edges == 0,
              "Lathe Torus: SolidModelVerified CERT OK (" + (svT ? svT->verified_status_string() : "NULL") + ")");
        if (svT) {
            check(std::abs(svT->m_stats.exact_volume - expected_torus_vol) < 1e-2,
                  "Lathe Torus exact volume (" + std::to_string(svT->m_stats.exact_volume) + " vs "
                          + std::to_string(expected_torus_vol) + ")");
        }
        const auto *gC = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, "Lathe Cyl"));
        const auto *svC = dynamic_cast<const SolidModelVerified *>(gC ? gC->get_solid_model() : nullptr);
        check(svC != nullptr && svC->m_stats.cert_rc == (int)BREP_OK && svC->m_stats.x64_watertight_ok
                      && svC->m_stats.naked_edges == 0,
              "Lathe Cyl: SolidModelVerified CERT OK (" + (svC ? svC->verified_status_string() : "NULL") + ")");
        if (svC) {
            check(std::abs(svC->m_stats.exact_volume - expected_cyl_vol) < 1e-2,
                  "Lathe Cyl exact volume (" + std::to_string(svC->m_stats.exact_volume) + " vs "
                          + std::to_string(expected_cyl_vol) + ")");
        }
    }

    /* =====================================================================
     * TEST 4: OCCT Interop Bridge (Verified Extrude+Diff -> Fillet, Chamfer,
     *         LinearArray, and HLR Projection — ZERO SolidModelOcc crashes!)
     * ===================================================================== */
    std::cout << "\n=== TEST 4: OCCT Interop Bridge (Verified -> Fillet / Chamfer / Array / HLR) ===\n";
    const fs::path doc4_path = out_dir / "test4_interop.d3ddoc";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk1_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk1_uu).m_name = "Sketch Base";
        add_rect_lines(doc, sk1_uu, xy, 0, 0, 20, 16);

        auto &ex1 = doc.insert_group<GroupExtrude>(UUID::random(), sk1_uu);
        ex1.m_name = "Verified Base";
        ex1.m_wrkpl = xy;
        ex1.m_source_group = sk1_uu;
        ex1.m_dvec = {0, 0, 10};

        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), ex1.m_uuid);
        sk2.m_name = "Sketch Bore";
        sk2.m_active_wrkpl = xy;
        add_circle(doc, sk2.m_uuid, xy, 10.0, 8.0, 3.0);

        auto &ex2 = doc.insert_group<GroupExtrude>(UUID::random(), sk2.m_uuid);
        ex2.m_name = "Verified Bore";
        ex2.m_wrkpl = xy;
        ex2.m_source_group = sk2.m_uuid;
        ex2.m_dvec = {0, 0, 10};
        ex2.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex2.get_solid_model());
        check(sv != nullptr && sv->has_valid_solid(), "Test4 base Extrude+Bore built via SolidModelVerified");

        /* Find a straight outer vertical edge of length 10 at (0, 0, z) in sv->m_edges */
        unsigned int fillet_eid = UINT32_MAX;
        unsigned int chamfer_eid = UINT32_MAX;
        if (sv) {
            for (const auto &[eid, poly] : sv->m_edges) {
                if (poly.size() < 2)
                    continue;
                glm::dvec3 a = poly.front(), b = poly.back();
                bool is_v00 = (std::abs(a.x) < 1e-4 && std::abs(a.y) < 1e-4 && std::abs(b.x) < 1e-4
                               && std::abs(b.y) < 1e-4 && std::abs(std::abs(a.z - b.z) - 10.0) < 1e-4);
                bool is_v20 = (std::abs(a.x - 20.0) < 1e-4 && std::abs(a.y) < 1e-4 && std::abs(b.x - 20.0) < 1e-4
                               && std::abs(b.y) < 1e-4 && std::abs(std::abs(a.z - b.z) - 10.0) < 1e-4);
                if (is_v00)
                    fillet_eid = eid;
                if (is_v20)
                    chamfer_eid = eid;
            }
            const TopoDS_Shape &bridged = sv->get_occ_shape_acc();
            BRepCheck_Analyzer analyzer(bridged);
            double occ_vol = compute_occ_volume(bridged);
            double expected_base = 20.0 * 16.0 * 10.0 - M_PI * 9.0 * 10.0;
            check(!bridged.IsNull() && analyzer.IsValid() && std::abs(occ_vol - expected_base) < 1e-2,
                  "Lazy BrepShell->TopoDS_Shape bridge valid (BRepCheck OK, vol=" + std::to_string(occ_vol) + ")");
        }

        check(fillet_eid != UINT32_MAX && chamfer_eid != UINT32_MAX,
              "Located outer box edges in SolidModelVerified::m_edges (fillet_eid=" + std::to_string(fillet_eid)
                      + ", chamfer_eid=" + std::to_string(chamfer_eid) + ")");

        /* Downstream OCCT GroupFillet on SolidModelVerified */
        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex2.m_uuid);
        fil.m_name = "OCCT Fillet";
        fil.m_radius = 1.5;
        fil.m_edges.insert(fillet_eid);

        /* Downstream OCCT GroupChamfer on the filleted body */
        auto &ch = doc.insert_group<GroupChamfer>(UUID::random(), fil.m_uuid);
        ch.m_name = "OCCT Chamfer";
        ch.m_radius = 1.0;
        /* Select an edge on the filleted solid (we pick the vertical edge at x=20, y=0 after updating fil!) */

        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending(fil.m_uuid);

        const SolidModel *fil_m = fil.get_solid_model();
        const double expected_base = 20.0 * 16.0 * 10.0 - M_PI * 9.0 * 10.0;
        const double expected_fil_vol = expected_base - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 10.0;
        check(fil_m != nullptr && fil_m->has_valid_solid() && !fil_m->m_faces.empty(),
              "Downstream OCCT GroupFillet succeeded on SolidModelVerified!");
        if (fil_m) {
            double v_fil = compute_occ_volume(fil_m->get_occ_shape_acc());
            check(std::abs(v_fil - expected_fil_vol) < 0.05,
                  "Filleted volume matches analytic (" + std::to_string(v_fil) + " vs "
                          + std::to_string(expected_fil_vol) + ")");
            /* Find x=20, y=0 vertical edge index on fil_m for GroupChamfer */
            unsigned int ch_occ_eid = 0;
            bool found_ch = false;
            for (const auto &[eid, poly] : fil_m->m_edges) {
                if (poly.size() < 2)
                    continue;
                glm::dvec3 a = poly.front(), b = poly.back();
                if (std::abs(a.x - 20.0) < 1e-4 && std::abs(a.y) < 1e-4 && std::abs(b.x - 20.0) < 1e-4
                    && std::abs(b.y) < 1e-4 && std::abs(std::abs(a.z - b.z) - 10.0) < 1e-4) {
                    ch_occ_eid = eid;
                    found_ch = true;
                    break;
                }
            }
            if (found_ch) {
                ch.m_edges.insert(ch_occ_eid);
                doc.set_group_update_solid_model_pending(ch.m_uuid);
                doc.update_pending();
            }
        }

        const SolidModel *ch_m = ch.get_solid_model();
        const double expected_ch_vol = expected_fil_vol - 0.5 * 1.0 * 1.0 * 10.0;
        check(ch_m != nullptr && ch_m->has_valid_solid() && !ch_m->m_faces.empty(),
              "Downstream OCCT GroupChamfer succeeded after Fillet!");
        if (ch_m) {
            double v_ch = compute_occ_volume(ch_m->get_occ_shape_acc());
            check(std::abs(v_ch - expected_ch_vol) < 0.05,
                  "Chamfered volume matches analytic (" + std::to_string(v_ch) + " vs " + std::to_string(expected_ch_vol)
                          + ")");
        }

        /* Test GroupLinearArray on SolidModelVerified (now native Verified!) AND on OCCT Fillet (site #5 fallback!) */
        auto &arr = doc.insert_group<GroupLinearArray>(UUID::random(), ch.m_uuid);
        arr.m_name = "Verified Array";
        arr.m_body.emplace();
        arr.m_body->m_name = "Arrayed Body";
        arr.m_sources = GroupReplicate::Sources::BODY;
        arr.m_source_group = ex2.m_uuid; /* directly references SolidModelVerified -> native Verified LinearArray! */
        arr.m_count = 2;
        arr.m_dvec = {30.0, 0.0, 0.0};

        auto &arr_occ = doc.insert_group<GroupLinearArray>(UUID::random(), arr.m_uuid);
        arr_occ.m_name = "OCCT Array Fallback";
        arr_occ.m_body.emplace();
        arr_occ.m_body->m_name = "Arrayed Filleted Body";
        arr_occ.m_sources = GroupReplicate::Sources::BODY;
        arr_occ.m_source_group = ch.m_uuid; /* references SolidModelOcc -> OCCT fallback via site #5! */
        arr_occ.m_count = 2;
        arr_occ.m_dvec = {30.0, 0.0, 0.0};

        doc.set_group_generate_pending(arr.m_uuid);
        doc.update_pending();

        const SolidModel *arr_m = arr.get_solid_model();
        const auto *arr_sv = dynamic_cast<const SolidModelVerified *>(arr_m);
        check(arr_sv != nullptr && arr_sv->has_valid_solid()
                      && std::abs(arr_sv->m_stats.exact_volume - 2.0 * expected_base) < 1e-2
                      && std::abs(compute_occ_volume(arr_sv->get_occ_shape_acc()) - 2.0 * expected_base) < 0.1,
              "Native SolidModelVerified GroupLinearArray succeeded directly on SolidModelVerified!");

        const SolidModel *arr_occ_m = arr_occ.get_solid_model();
        check(arr_occ_m != nullptr && arr_occ_m->has_valid_solid() && !arr_occ_m->is_verified_brep()
                      && std::abs(compute_occ_volume(arr_occ_m->get_occ_shape_acc()) - 2.0 * expected_ch_vol) < 0.1,
              "OCCT GroupLinearArray fallback succeeded on downstream SolidModelOcc!");

        /* Test HLR projection export directly on SolidModelVerified (site #6: solid_model_export.cpp) */
        if (sv) {
            const fs::path svg_path = out_dir / "test4_projection.svg";
            SolidModel::export_projections(svg_path, {sv}, {10, 8, 5}, glm::quat_identity<double, glm::defaultp>());
            check(fs::exists(svg_path) && fs::file_size(svg_path) > 100,
                  "HLR SolidModel::export_projections succeeded on SolidModelVerified ("
                          + std::to_string(fs::file_size(svg_path)) + " bytes)");
        }

        save_doc(doc, doc4_path);
    }

    /* =====================================================================
     * TEST 5: Head-to-Head Comparison (DUNE3D_VERIFIED_BREP=1 vs 0)
     * ===================================================================== */
    std::cout << "\n=== TEST 5: Head-to-Head Comparison (DUNE3D_VERIFIED_BREP=1 vs 0) ===\n";
    struct BenchDoc {
        const char *label;
        fs::path path;
        const char *target_group;
    } benches[] = {
            {"Test1 Pocket", doc1_path, "Extrude Pocket"},
            {"Test2 Union", doc2_path, "Op Union"},
            {"Test2 Diff", doc2_path, "Op Difference"},
            {"Test2 Inter", doc2_path, "Op Intersection"},
            {"Test3 Torus", doc3_path, "Lathe Torus"},
            {"Test3 Cyl", doc3_path, "Lathe Cyl"},
    };

    std::cout << std::left << std::setw(18) << "Benchmark" << std::setw(12) << "Ver(ms)" << std::setw(12) << "OCC(ms)"
              << std::setw(14) << "Ver Vol" << std::setw(14) << "OCC Vol" << std::setw(12) << "RelErr" << std::setw(10)
              << "VerNaked" << std::setw(12) << "x64 Calls" << "\n";
    std::cout << std::string(104, '-') << "\n";

    for (const auto &b : benches) {
        /* Run Verified (DUNE3D_VERIFIED_BREP=1) */
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        uint64_t x64_before = SolidModelVerified::total_verified_x64_calls();
        auto tv0 = std::chrono::steady_clock::now();
        Document dv = Document::new_from_file(b.path);
        auto tv1 = std::chrono::steady_clock::now();
        double ver_ms = std::chrono::duration<double, std::milli>(tv1 - tv0).count();
        uint64_t x64_delta = SolidModelVerified::total_verified_x64_calls() - x64_before;
        const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, b.target_group));
        const auto *mv = gv ? gv->get_solid_model() : nullptr;
        const auto *sv = dynamic_cast<const SolidModelVerified *>(mv);
        double ver_vol = sv ? sv->m_stats.exact_volume : (mv ? compute_faces_signed_volume(mv->m_faces) : 0.0);
        int ver_naked = sv ? sv->m_stats.naked_edges : (mv ? count_faces_naked_edges(mv->m_faces) : -1);

        /* Run Pure OCCT (DUNE3D_VERIFIED_BREP=0) */
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        auto to0 = std::chrono::steady_clock::now();
        Document do_ = Document::new_from_file(b.path);
        auto to1 = std::chrono::steady_clock::now();
        double occ_ms = std::chrono::duration<double, std::milli>(to1 - to0).count();
        const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, b.target_group));
        const auto *mo = go ? go->get_solid_model() : nullptr;
        double occ_vol = mo ? compute_occ_volume(mo->get_occ_shape_acc()) : 0.0;

        double rel_err = (occ_vol > 1e-9) ? std::abs(ver_vol - occ_vol) / occ_vol : std::abs(ver_vol - occ_vol);

        std::cout << std::left << std::setw(18) << b.label << std::fixed << std::setprecision(2) << std::setw(12)
                  << ver_ms << std::setw(12) << occ_ms << std::setprecision(4) << std::setw(14) << ver_vol
                  << std::setw(14) << occ_vol << std::scientific << std::setprecision(2) << std::setw(12) << rel_err
                  << std::fixed << std::setw(10) << ver_naked << std::setw(12) << x64_delta << "\n";

        check(sv != nullptr && mo != nullptr && !mo->is_verified_brep(),
              std::string(b.label) + ": Verified(1) vs OCCT(0) mode dispatch verified");
        check(rel_err < 1e-4 && ver_naked == 0 && x64_delta > 0,
              std::string(b.label) + ": Verified vs OCCT volume match (<1e-4), 0 naked edges, x64>0");
    }

    /* =====================================================================
     * TEST 6: Shared Face-Workplane Exact Frames (Axis-Aligned & Oblique 45 deg!)
     * ===================================================================== */
    std::cout << "\n=== TEST 6: Shared Face-Workplane Exact Frames (Top Face + Oblique 45-deg Bevel) ===\n";
    setenv("DUNE3D_VERIFIED_BREP", "1", 1);
    {
        /* 6a: Axis-aligned top-face boss + pocket sharing exact parent plane z=10 */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk1_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk1_uu).m_name = "Sketch Base";
        add_rect_lines(doc, sk1_uu, xy, 0, 0, 20, 16);

        auto &ex1 = doc.insert_group<GroupExtrude>(UUID::random(), sk1_uu);
        ex1.m_name = "Extrude Base";
        ex1.m_wrkpl = xy;
        ex1.m_source_group = sk1_uu;
        ex1.m_dvec = {0, 0, 10};

        auto &sk_top = doc.insert_group<GroupSketch>(UUID::random(), ex1.m_uuid);
        sk_top.m_name = "Sketch Top Face Boss";
        auto &wp_top = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_top.m_group = sk_top.m_uuid;
        wp_top.m_origin = {4.0, 3.0, 10.0};
        wp_top.m_normal = glm::quat_identity<double, glm::defaultp>();
        wp_top.m_size = {20.0, 20.0};
        sk_top.m_active_wrkpl = wp_top.m_uuid;
        add_rect_lines(doc, sk_top.m_uuid, wp_top.m_uuid, 0, 0, 8, 6);

        auto &ex_boss = doc.insert_group<GroupExtrude>(UUID::random(), sk_top.m_uuid);
        ex_boss.m_name = "Extrude Top Boss";
        ex_boss.m_wrkpl = wp_top.m_uuid;
        ex_boss.m_source_group = sk_top.m_uuid;
        ex_boss.m_dvec = {0, 0, 5};
        ex_boss.m_operation = IGroupSolidModel::Operation::UNION;

        auto &sk_pk = doc.insert_group<GroupSketch>(UUID::random(), ex_boss.m_uuid);
        sk_pk.m_name = "Sketch Top Face Pocket";
        sk_pk.m_active_wrkpl = wp_top.m_uuid;
        add_circle(doc, sk_pk.m_uuid, wp_top.m_uuid, 12.0, 8.0, 2.0);

        auto &ex_pk = doc.insert_group<GroupExtrude>(UUID::random(), sk_pk.m_uuid);
        ex_pk.m_name = "Extrude Top Pocket";
        ex_pk.m_wrkpl = wp_top.m_uuid;
        ex_pk.m_source_group = sk_pk.m_uuid;
        ex_pk.m_dvec = {0, 0, -4};
        ex_pk.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_boss = dynamic_cast<const SolidModelVerified *>(ex_boss.get_solid_model());
        const auto *sv_pk = dynamic_cast<const SolidModelVerified *>(ex_pk.get_solid_model());
        const double exp_vol6a = 20.0 * 16.0 * 10.0 + 8.0 * 6.0 * 5.0 - M_PI * 4.0 * 4.0;
        check(sv_boss != nullptr && sv_boss->m_stats.used_shared_face_frame && sv_boss->m_stats.cert_rc == (int)BREP_OK,
              "Test6a top-face boss used exact shared parent-face frame (CERT OK)");
        check(sv_pk != nullptr && sv_pk->m_stats.used_shared_face_frame && sv_pk->m_stats.cert_rc == (int)BREP_OK
                      && sv_pk->m_stats.naked_edges == 0 && sv_pk->m_stats.x64_watertight_ok,
              "Test6a top-face circular pocket used exact shared parent-face frame (CERT OK, 0 naked)");
        if (sv_pk) {
            check(std::abs(sv_pk->m_stats.exact_volume - exp_vol6a) < 1e-3,
                  "Test6a exact volume matches (" + std::to_string(sv_pk->m_stats.exact_volume) + " vs "
                          + std::to_string(exp_vol6a) + ")");
        }
    }
    {
        /* 6b: Oblique 45-degree beveled face workplane -> boss + circular pocket in exact Q(sqrt(2))! */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_wedge = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_wedge).m_name = "Sketch 45-deg Bevel Block";
        /* 5-vertex beveled square: slanted face is x + y = 18 with normal (+sqrt(2)/2, +sqrt(2)/2, 0) */
        add_poly_lines(doc, sk_wedge, xy, {{0, 0}, {14, 0}, {14, 4}, {4, 14}, {0, 14}});

        auto &ex_wedge = doc.insert_group<GroupExtrude>(UUID::random(), sk_wedge);
        ex_wedge.m_name = "Extrude Bevel Block";
        ex_wedge.m_wrkpl = xy;
        ex_wedge.m_source_group = sk_wedge;
        ex_wedge.m_dvec = {0, 0, 12};

        /* Attach workplane directly onto the 45-deg slanted face x + y = 18 */
        const double inv_s2 = 1.0 / std::sqrt(2.0);
        const glm::dvec3 wu_45{-inv_s2, inv_s2, 0.0};
        const glm::dvec3 wv_45{0.0, 0.0, 1.0};
        const glm::dvec3 wn_45{inv_s2, inv_s2, 0.0};

        auto &sk_ob = doc.insert_group<GroupSketch>(UUID::random(), ex_wedge.m_uuid);
        sk_ob.m_name = "Sketch Oblique Boss";
        auto &wp_45 = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_45.m_group = sk_ob.m_uuid;
        wp_45.m_origin = {9.0, 9.0, 6.0};
        wp_45.m_normal = glm::normalize(glm::quat_cast(glm::dmat3(wu_45, wv_45, wn_45)));
        wp_45.m_size = {20.0, 20.0};
        sk_ob.m_active_wrkpl = wp_45.m_uuid;
        add_rect_lines(doc, sk_ob.m_uuid, wp_45.m_uuid, -2.0, -2.0, 2.0, 2.0);

        auto &ex_ob_boss = doc.insert_group<GroupExtrude>(UUID::random(), sk_ob.m_uuid);
        ex_ob_boss.m_name = "Extrude Oblique Boss";
        ex_ob_boss.m_wrkpl = wp_45.m_uuid;
        ex_ob_boss.m_source_group = sk_ob.m_uuid;
        ex_ob_boss.m_dvec = 4.0 * wn_45;
        ex_ob_boss.m_operation = IGroupSolidModel::Operation::UNION;

        auto &sk_ob_pk = doc.insert_group<GroupSketch>(UUID::random(), ex_ob_boss.m_uuid);
        sk_ob_pk.m_name = "Sketch Oblique Pocket";
        sk_ob_pk.m_active_wrkpl = wp_45.m_uuid;
        add_circle(doc, sk_ob_pk.m_uuid, wp_45.m_uuid, 4.0, 0.0, 1.2);

        auto &ex_ob_pk = doc.insert_group<GroupExtrude>(UUID::random(), sk_ob_pk.m_uuid);
        ex_ob_pk.m_name = "Extrude Oblique Pocket";
        ex_ob_pk.m_wrkpl = wp_45.m_uuid;
        ex_ob_pk.m_source_group = sk_ob_pk.m_uuid;
        ex_ob_pk.m_dvec = -3.0 * wn_45;
        ex_ob_pk.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_ob = dynamic_cast<const SolidModelVerified *>(ex_ob_boss.get_solid_model());
        const auto *sv_pk = dynamic_cast<const SolidModelVerified *>(ex_ob_pk.get_solid_model());
        const double base_vol = (14.0 * 14.0 - 0.5 * 10.0 * 10.0) * 12.0; /* 1752.0 */
        const double exp_vol6b = base_vol + 4.0 * 4.0 * 4.0 - M_PI * 1.2 * 1.2 * 3.0;

        check(sv_ob != nullptr && sv_ob->m_stats.used_shared_face_frame && sv_ob->m_stats.cert_rc == (int)BREP_OK
                      && sv_ob->m_shell_acc.nf.kind == BREP_NF_SQRT2 && sv_ob->m_shell_acc.nf.deg == 2u,
              "Test6b oblique 45-deg boss shared exact Q(sqrt(2)) plane (0 coplanar gap, CERT OK)");
        check(sv_pk != nullptr && sv_pk->m_stats.used_shared_face_frame && sv_pk->m_stats.cert_rc == (int)BREP_OK
                      && sv_pk->m_stats.naked_edges == 0 && sv_pk->m_stats.x64_watertight_ok
                      && sv_pk->m_shell_acc.nf.kind == BREP_NF_SQRT2,
              "Test6b oblique 45-deg circular pocket shared exact Q(sqrt(2)) plane (CERT OK, 0 naked)");
        if (sv_pk) {
            check(std::abs(sv_pk->m_stats.exact_volume - exp_vol6b) < 1e-3,
                  "Test6b oblique exact volume matches (" + std::to_string(sv_pk->m_stats.exact_volume) + " vs "
                          + std::to_string(exp_vol6b) + ")");
            const fs::path step6b = out_dir / "test6b_oblique.step";
            sv_pk->export_step(step6b);
            BrepStepVerifyReport srep{};
            u64 s_rc = brep_verify_step_watertight(step6b.c_str(), &sv_pk->m_shell_acc, &srep);
            check(s_rc == BREP_OK && srep.ok, "Test6b oblique AP214 STEP watertight OK");
            verify_step_occt_roundtrip(step6b, exp_vol6b, "Test6b");
        }
    }

    /* =====================================================================
     * TEST 7: Edge-Level TNP R02 Survival + Downstream GroupFillet Attachment!
     * ===================================================================== */
    std::cout << "\n=== TEST 7: TNP R02 Edge-Key & Downstream GroupFillet Survival ===\n";
    setenv("DUNE3D_VERIFIED_BREP", "1", 1);
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk1_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk1_uu).m_name = "Sketch TNP Base";

        /* Store stable UUIDs for the 4 rectangle lines so we can mutate dimensions in-place! */
        UUID u_bot = UUID::random(), u_right = UUID::random(), u_top = UUID::random(), u_left = UUID::random();
        auto set_rect_dims = [&](double w, double h) {
            auto set_line = [&](const UUID &uu, glm::dvec2 p1, glm::dvec2 p2) {
                if (doc.m_entities.count(uu)) {
                    auto &l = doc.get_entity<EntityLine2D>(uu);
                    l.m_p1 = p1;
                    l.m_p2 = p2;
                }
                else {
                    auto &l = doc.add_entity<EntityLine2D>(uu);
                    l.m_group = sk1_uu;
                    l.m_wrkpl = xy;
                    l.m_p1 = p1;
                    l.m_p2 = p2;
                }
            };
            set_line(u_bot, {0, 0}, {w, 0});
            set_line(u_right, {w, 0}, {w, h});
            set_line(u_top, {w, h}, {0, h});
            set_line(u_left, {0, h}, {0, 0});
        };
        set_rect_dims(20.0, 16.0);

        auto &ex1 = doc.insert_group<GroupExtrude>(UUID::random(), sk1_uu);
        ex1.m_name = "TNP Base Extrude";
        ex1.m_wrkpl = xy;
        ex1.m_source_group = sk1_uu;
        ex1.m_dvec = {0, 0, 10};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv1 = dynamic_cast<const SolidModelVerified *>(ex1.get_solid_model());
        check(sv1 != nullptr && sv1->m_stats.toponame_sorted_ok && sv1->m_stats.toponame_bsearch_ok,
              "Test7 initial base block built with verified TopoName m_edges");
        const unsigned int orig_eid = sv1 ? find_vertical_edge(*sv1, 0.0, 0.0, 10.0) : UINT32_MAX;
        check(orig_eid != UINT32_MAX && orig_eid >= 0x80000000u,
              "Test7 recorded stable TopoName m_edges key for (0,0) vertical edge (key=" + std::to_string(orig_eid)
                      + ")");

        /* Attach downstream GroupFillet referencing `orig_eid` */
        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex1.m_uuid);
        fil.m_name = "TNP Downstream Fillet";
        fil.m_radius = 1.5;
        fil.m_edges.insert(orig_eid);
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();

        const double exp_fil_v1 = 20.0 * 16.0 * 10.0 - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 10.0;
        const SolidModel *fil_m1 = fil.get_solid_model();
        check(fil_m1 != nullptr && std::abs(compute_occ_volume(fil_m1->get_occ_shape_acc()) - exp_fil_v1) < 0.05,
              "Test7 initial downstream GroupFillet attached to (0,0) edge (vol="
                      + std::to_string(fil_m1 ? compute_occ_volume(fil_m1->get_occ_shape_acc()) : 0.0) + ")");

        /* NOW MUTATE upstream dimensions (20x16x10 -> 28x22x14) AND insert new unrelated hole + pocket BEFORE fillet! */
        set_rect_dims(28.0, 22.0);
        ex1.m_dvec = {0, 0, 14};

        auto &sk_hole = doc.insert_group<GroupSketch>(UUID::random(), ex1.m_uuid);
        sk_hole.m_name = "TNP Inserted Hole Sketch";
        sk_hole.m_active_wrkpl = xy;
        add_circle(doc, sk_hole.m_uuid, xy, 14.0, 11.0, 3.0);

        auto &ex_hole = doc.insert_group<GroupExtrude>(UUID::random(), sk_hole.m_uuid);
        ex_hole.m_name = "TNP Inserted Hole";
        ex_hole.m_wrkpl = xy;
        ex_hole.m_source_group = sk_hole.m_uuid;
        ex_hole.m_dvec = {0, 0, 14};
        ex_hole.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        auto &sk_pk = doc.insert_group<GroupSketch>(UUID::random(), ex_hole.m_uuid);
        sk_pk.m_name = "TNP Inserted Pocket Sketch";
        sk_pk.m_active_wrkpl = xy;
        add_rect_lines(doc, sk_pk.m_uuid, xy, 20.0, 14.0, 25.0, 18.0);

        auto &ex_pk = doc.insert_group<GroupExtrude>(UUID::random(), sk_pk.m_uuid);
        ex_pk.m_name = "TNP Inserted Pocket";
        ex_pk.m_wrkpl = xy;
        ex_pk.m_source_group = sk_pk.m_uuid;
        ex_pk.m_mode = GroupExtrude::Mode::OFFSET;
        ex_pk.m_dvec = {0, 0, 14};
        ex_pk.m_offset_mul = 8.0 / 14.0; /* z in [8, 14] -> depth 6 */
        ex_pk.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* Regenerate entire document WITHOUT touching `fil.m_edges`! */
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_mut = dynamic_cast<const SolidModelVerified *>(ex_pk.get_solid_model());
        const unsigned int mutated_eid = sv_mut ? find_vertical_edge(*sv_mut, 0.0, 0.0, 14.0) : UINT32_MAX;
        check(sv_mut != nullptr && sv_mut->m_stats.toponame_sorted_ok && sv_mut->m_stats.toponame_bsearch_ok
                      && mutated_eid == orig_eid && sv_mut->m_edges.count(orig_eid) == 1u,
              "Test7 TNP R02 SURVIVED: (0,0) vertical edge kept EXACT SAME key (" + std::to_string(mutated_eid)
                      + " == " + std::to_string(orig_eid) + ") across dim edit + new hole + pocket!");

        const SolidModel *fil_m2 = fil.get_solid_model();
        const double exp_mut_base = 28.0 * 22.0 * 14.0 - M_PI * 9.0 * 14.0 - 5.0 * 4.0 * 6.0;
        const double exp_fil_v2 = exp_mut_base - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 14.0;
        const double got_fil_v2 = fil_m2 ? compute_occ_volume(fil_m2->get_occ_shape_acc()) : 0.0;
        check(fil_m2 != nullptr && fil_m2->has_valid_solid() && std::abs(got_fil_v2 - exp_fil_v2) < 0.05,
              "Test7 downstream GroupFillet stayed attached to exact (0,0) edge after mutation (vol="
                      + std::to_string(got_fil_v2) + " vs " + std::to_string(exp_fil_v2) + ")");
    }

    /* =====================================================================
     * TEST 8: `EntityArc2D` Mixed Line+Arc Multi-Loop GroupExtrude (.d3ddoc)
     * ===================================================================== */
    std::cout << "\n=== TEST 8: EntityArc2D Rounded-Rect + Circular Hole GroupExtrude (.d3ddoc) ===\n";
    const fs::path doc8_path = out_dir / "test8_arc2d_extrude.d3ddoc";
    const double exp_vol8 = (16.0 * 10.0 - (4.0 - M_PI) * 4.0 - M_PI * 4.0) * 5.0;
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Rounded Plate";

        /* Rounded rectangle [0,16] x [0,10] with R=2 corners + central R=2 hole */
        add_line(doc, sk_uu, xy, {2, 0}, {14, 0});
        add_arc(doc, sk_uu, xy, {14, 0}, {16, 2}, {14, 2});
        add_line(doc, sk_uu, xy, {16, 2}, {16, 8});
        add_arc(doc, sk_uu, xy, {16, 8}, {14, 10}, {14, 8});
        add_line(doc, sk_uu, xy, {14, 10}, {2, 10});
        add_arc(doc, sk_uu, xy, {2, 10}, {0, 8}, {2, 8});
        add_line(doc, sk_uu, xy, {0, 8}, {0, 2});
        add_arc(doc, sk_uu, xy, {0, 2}, {2, 0}, {2, 2});
        add_circle(doc, sk_uu, xy, 8.0, 5.0, 2.0);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Extrude Rounded Plate";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 5};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc8_path);
    }
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc8_path);
        const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, "Extrude Rounded Plate"));
        const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.naked_edges == 0 && sv->m_stats.used_multiloop_extrude,
              "Test8 EntityArc2D rounded rect + hole extruded via SolidModelVerified (CERT OK, 0 naked)");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - exp_vol8) < 1e-3,
                  "Test8 exact volume matches analytic (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(exp_vol8) + ")");
            const fs::path step8 = out_dir / "test8_arc2d.step";
            sv->export_step(step8);
            BrepStepVerifyReport srep{};
            u64 s_rc = brep_verify_step_watertight(step8.c_str(), &sv->m_shell_acc, &srep);
            check(s_rc == BREP_OK && srep.ok, "Test8 AP214 STEP watertight OK");
            verify_step_occt_roundtrip(step8, exp_vol8, "Test8");
        }
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc8_path);
        const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, "Extrude Rounded Plate"));
        const double occ_v = (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
        check(sv != nullptr && std::abs(sv->m_stats.exact_volume - occ_v) < 1e-2,
              "Test8 A/B Verified vs OCCT volume match (" + std::to_string(sv ? sv->m_stats.exact_volume : 0.0)
                      + " vs " + std::to_string(occ_v) + ")");
    }

    /* =====================================================================
     * TEST 9: General Polygon+Arc GroupLathe (Grooved Pulley) & GroupRevolve (90° & ±60°)
     * ===================================================================== */
    std::cout << "\n=== TEST 9: General Lathe (Grooved Pulley) & Partial GroupRevolve (.d3ddoc) ===\n";
    const fs::path doc9_path = out_dir / "test9_revolve.d3ddoc";
    const double exp_pulley9 = 192.0 * M_PI - (6.0 * M_PI * M_PI - (4.0 / 3.0) * M_PI);
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID zx = ref.get_workplane_zx_uuid(); /* ZX workplane: u = +Z, v = +X (r) */

        UUID skP_uu = doc.get_groups_sorted().back()->m_uuid;
        auto &skP = doc.get_group<GroupSketch>(skP_uu);
        skP.m_name = "Sketch Grooved Pulley";
        skP.m_active_wrkpl = zx;
        /* In ZX workplane: u = z in [0, 6], v = r in [2, 6]; concave groove arc of R=1 at (z=3, r=6)
         * curving inward toward r=5 (in ZX (u,v), CCW from (2,6) to (4,6) around (3,6) passes through (3,5)!) */
        add_line(doc, skP_uu, zx, {0, 2}, {0, 6});
        add_line(doc, skP_uu, zx, {0, 6}, {2, 6});
        add_arc(doc, skP_uu, zx, {2, 6}, {4, 6}, {3, 6});
        add_line(doc, skP_uu, zx, {4, 6}, {6, 6});
        add_line(doc, skP_uu, zx, {6, 6}, {6, 2});
        add_line(doc, skP_uu, zx, {6, 2}, {0, 2});

        auto &latheP = doc.insert_group<GroupLathe>(UUID::random(), skP_uu);
        latheP.m_name = "Lathe Grooved Pulley";
        latheP.m_wrkpl = zx;
        latheP.m_source_group = skP_uu;
        latheP.m_normal = xy;
        latheP.m_origin = {xy, 1};

        auto &rev90 = doc.insert_group<GroupRevolve>(UUID::random(), latheP.m_uuid);
        rev90.m_name = "Revolve 90 Pulley Sector";
        rev90.m_body.emplace();
        rev90.m_body->m_name = "Body Revolve 90";
        rev90.m_wrkpl = zx;
        rev90.m_source_group = skP_uu;
        rev90.m_normal = xy;
        rev90.m_origin = {xy, 1};
        rev90.m_angle = 90.0;
        rev90.m_mode = GroupRevolve::Mode::SINGLE;

        auto &revSym = doc.insert_group<GroupRevolve>(UUID::random(), rev90.m_uuid);
        revSym.m_name = "Revolve Sym 120 Sector";
        revSym.m_body.emplace();
        revSym.m_body->m_name = "Body Revolve Sym";
        revSym.m_wrkpl = zx;
        revSym.m_source_group = skP_uu;
        revSym.m_normal = xy;
        revSym.m_origin = {xy, 1};
        revSym.m_angle = 60.0;
        revSym.m_mode = GroupRevolve::Mode::OFFSET_SYMMETRIC; /* -60 to +60 -> 120 deg! */

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc9_path);
    }
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc9_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc9_path);

        struct RevCase {
            const char *name;
            double exp_vol;
        } rcases[] = {
                {"Lathe Grooved Pulley", exp_pulley9},
                {"Revolve 90 Pulley Sector", 0.25 * exp_pulley9},
                {"Revolve Sym 120 Sector", (1.0 / 3.0) * exp_pulley9},
        };
        for (const auto &rc : rcases) {
            const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, rc.name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
            const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, rc.name));
            const double occ_v = (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                          && sv->m_stats.naked_edges == 0,
                  std::string(rc.name) + ": SolidModelVerified CERT OK & 0 naked ("
                          + (sv ? sv->verified_status_string() : std::string("NULL")) + ")");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - rc.exp_vol) < 0.05
                              && std::abs(sv->m_stats.exact_volume - occ_v) < 0.05,
                      std::string(rc.name) + " exact vol matches analytic & OCCT ("
                              + std::to_string(sv->m_stats.exact_volume) + " vs " + std::to_string(occ_v) + ")");
            }
        }
    }

    /* =====================================================================
     * TEST 10: Native GroupLinearArray (Disjoint + Overlapping Certified UNION)
     * ===================================================================== */
    std::cout << "\n=== TEST 10: Native GroupLinearArray (Disjoint & Overlapping UNION) (.d3ddoc) ===\n";
    const fs::path doc10_path = out_dir / "test10_linear_array.d3ddoc";
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Seed Block";
        add_rect_lines(doc, sk_uu, xy, 0, 0, 6, 4);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Seed Block";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 5};

        auto &arr_ov = doc.insert_group<GroupLinearArray>(UUID::random(), ex.m_uuid);
        arr_ov.m_name = "Overlapping LinearArray";
        arr_ov.m_body.emplace();
        arr_ov.m_body->m_name = "Body Overlap Array";
        arr_ov.m_sources = GroupReplicate::Sources::BODY;
        arr_ov.m_source_group = ex.m_uuid;
        arr_ov.m_count = 3;
        arr_ov.m_dvec = {4.0, 0.0, 0.0}; /* x in [0,6], [4,10], [8,14] -> union 14x4x5 = 280 */

        auto &arr_dj = doc.insert_group<GroupLinearArray>(UUID::random(), arr_ov.m_uuid);
        arr_dj.m_name = "Disjoint LinearArray";
        arr_dj.m_body.emplace();
        arr_dj.m_body->m_name = "Body Disjoint Array";
        arr_dj.m_sources = GroupReplicate::Sources::BODY;
        arr_dj.m_source_group = ex.m_uuid;
        arr_dj.m_count = 3;
        arr_dj.m_dvec = {10.0, 0.0, 0.0}; /* 3 disjoint blocks -> 3 * 120 = 360 */

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc10_path);
    }
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc10_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc10_path);

        for (auto [name, exp_v, exp_sh] :
             std::vector<std::tuple<const char *, double, u32>>{{"Overlapping LinearArray", 280.0, 1u},
                                                                {"Disjoint LinearArray", 360.0, 3u}}) {
            const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
            const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, name));
            const double occ_v = (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                          && sv->m_stats.naked_edges == 0 && sv->m_shell_acc.n_sheets == exp_sh,
                  std::string(name) + ": native SolidModelVerified CERT OK (sheets="
                          + std::to_string(sv ? sv->m_shell_acc.n_sheets : 0u) + ")");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - exp_v) < 1e-3 && std::abs(sv->m_stats.exact_volume - occ_v) < 1e-2,
                      std::string(name) + " exact vol == OCCT (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                              + std::to_string(occ_v) + ")");
            }
        }
    }

    /* =====================================================================
     * TEST 11: Native GroupMirrorVertical & GroupMirrorHorizontal (det = -1)
     * ===================================================================== */
    std::cout << "\n=== TEST 11: Native GroupMirror (det = -1, Single & Flush Include-Source) (.d3ddoc) ===\n";
    const fs::path doc11_path = out_dir / "test11_mirror.d3ddoc";
    const double exp_lblock = (10.0 * 8.0 - 5.0 * 4.0 - M_PI * 1.5 * 1.5) * 6.0;
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Asymmetric L-Plate";
        /* Asymmetric L-shape flush on X=0 plane (x in [0,10], y in [0,8] minus [5,10]x[4,8]) + off-center circle hole */
        add_poly_lines(doc, sk_uu, xy, {{0, 0}, {10, 0}, {10, 4}, {5, 4}, {5, 8}, {0, 8}});
        add_circle(doc, sk_uu, xy, 2.5, 2.5, 1.5);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Asymmetric L-Plate";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 6};

        /* Mirror across X=0 (GroupMirrorVertical on XY workplane) — mirror only */
        auto &mir_only = doc.insert_group<GroupMirrorVertical>(UUID::random(), ex.m_uuid);
        mir_only.m_name = "Mirror Only";
        mir_only.m_body.emplace();
        mir_only.m_body->m_name = "Body Mirrored Only";
        mir_only.m_active_wrkpl = xy;
        mir_only.m_sources = GroupReplicate::Sources::BODY;
        mir_only.m_source_group = ex.m_uuid;
        mir_only.m_include_source = false;

        /* Mirror across X=0 with m_include_source = true (flush coplanar certified UNION -> 2x volume, 1 sheet!) */
        auto &mir_both = doc.insert_group<GroupMirrorVertical>(UUID::random(), mir_only.m_uuid);
        mir_both.m_name = "Mirror Flush Union";
        mir_both.m_body.emplace();
        mir_both.m_body->m_name = "Body Mirrored Union";
        mir_both.m_active_wrkpl = xy;
        mir_both.m_sources = GroupReplicate::Sources::BODY;
        mir_both.m_source_group = ex.m_uuid;
        mir_both.m_include_source = true;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc11_path);
    }
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc11_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc11_path);

        for (auto [name, exp_v] :
             std::vector<std::pair<const char *, double>>{{"Mirror Only", exp_lblock},
                                                          {"Mirror Flush Union", 2.0 * exp_lblock}}) {
            const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
            const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, name));
            const double occ_v = (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                          && sv->m_stats.naked_edges == 0 && sv->m_stats.volume > 0.0,
                  std::string(name) + ": native SolidModelVerified det=-1 mirror CERT OK & positive outward volume");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - exp_v) < 1e-2 && std::abs(sv->m_stats.exact_volume - occ_v) < 1e-2,
                      std::string(name) + " exact vol matches analytic & OCCT ("
                              + std::to_string(sv->m_stats.exact_volume) + " vs " + std::to_string(occ_v) + ")");
                const TopoDS_Shape &bridged = sv->get_occ_shape_acc();
                BRepCheck_Analyzer an(bridged);
                check(!bridged.IsNull() && an.IsValid() && std::abs(compute_occ_volume(bridged) - exp_v) < 0.05,
                      std::string(name) + " OCCT interop bridge valid (BRepCheck OK)");
                const fs::path step_m = out_dir / (std::string("test11_") + (exp_v > 1.5 * exp_lblock ? "union" : "only") + ".step");
                sv->export_step(step_m);
                BrepStepVerifyReport srep{};
                u64 s_rc = brep_verify_step_watertight(step_m.c_str(), &sv->m_shell_acc, &srep);
                check(s_rc == BREP_OK && srep.ok, std::string(name) + " AP214 STEP watertight OK");
                verify_step_occt_roundtrip(step_m, exp_v, name);
            }
        }
    }

    /* =====================================================================
     * TEST 12: Native Arbitrary-n GroupPolarArray (`BREP_NF_PRIMITIVE` deg=4/6)
     *          n=5 Pentagonal Bolt Circle, n=7 Overlapping 7-Spoke Hub, n=9 Nonagonal
     * ===================================================================== */
    std::cout << "\n=== TEST 12: Native Arbitrary-n GroupPolarArray (n=5, n=7 Hub, n=9) (.d3ddoc) ===\n";
    const fs::path doc12_path = out_dir / "test12_polar_array.d3ddoc";
    const double exp_hub7 = 3.0 * 7.0 * (14.0 - 1.0 / std::tan(M_PI / 7.0));
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();

        /* Seed 1: Bolt lug at x in [8, 10], y in [-1, 1], z in [0, 3] (vol = 12) */
        UUID sk_lug = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_lug).m_name = "Sketch Bolt Lug";
        add_rect_lines(doc, sk_lug, xy, 8, -1, 10, 1);

        auto &ex_lug = doc.insert_group<GroupExtrude>(UUID::random(), sk_lug);
        ex_lug.m_name = "Bolt Lug";
        ex_lug.m_wrkpl = xy;
        ex_lug.m_source_group = sk_lug;
        ex_lug.m_dvec = {0, 0, 3};

        /* 12a: n = 5 Pentagonal Bolt Circle (72 deg, BREP_NF_PRIMITIVE deg=4) */
        auto &pa5 = doc.insert_group<GroupPolarArray>(UUID::random(), ex_lug.m_uuid);
        pa5.m_name = "Polar N5 Bolt Circle";
        pa5.m_body.emplace();
        pa5.m_body->m_name = "Body Polar N5";
        pa5.m_active_wrkpl = xy;
        pa5.m_center = {0, 0};
        pa5.m_sources = GroupReplicate::Sources::BODY;
        pa5.m_source_group = ex_lug.m_uuid;
        pa5.m_count = 5;
        pa5.m_delta_angle = 72.0;

        /* 12c: n = 9 Nonagonal Bolt Circle (40 deg, BREP_NF_PRIMITIVE deg=6) */
        auto &pa9 = doc.insert_group<GroupPolarArray>(UUID::random(), pa5.m_uuid);
        pa9.m_name = "Polar N9 Nonagonal";
        pa9.m_body.emplace();
        pa9.m_body->m_name = "Body Polar N9";
        pa9.m_active_wrkpl = xy;
        pa9.m_center = {0, 0};
        pa9.m_sources = GroupReplicate::Sources::BODY;
        pa9.m_source_group = ex_lug.m_uuid;
        pa9.m_count = 9;
        pa9.m_delta_angle = 40.0;

        /* Seed 2: Hub spoke arm [-2, 7] x [-1, 1] x [0, 3] for overlapping 7-spoke hub */
        auto &sk_arm = doc.insert_group<GroupSketch>(UUID::random(), pa9.m_uuid);
        sk_arm.m_name = "Sketch Hub Spoke";
        sk_arm.m_body.emplace();
        sk_arm.m_body->m_name = "Body Hub Seed";
        sk_arm.m_active_wrkpl = xy;
        add_rect_lines(doc, sk_arm.m_uuid, xy, -2, -1, 7, 1);

        auto &ex_arm = doc.insert_group<GroupExtrude>(UUID::random(), sk_arm.m_uuid);
        ex_arm.m_name = "Hub Spoke";
        ex_arm.m_wrkpl = xy;
        ex_arm.m_source_group = sk_arm.m_uuid;
        ex_arm.m_dvec = {0, 0, 3};

        /* 12b: n = 7 Overlapping 7-Spoke Hub (360/7 deg, BREP_NF_PRIMITIVE deg=6, certified UNION!) */
        auto &pa7 = doc.insert_group<GroupPolarArray>(UUID::random(), ex_arm.m_uuid);
        pa7.m_name = "Polar N7 Spoke Hub";
        pa7.m_body.emplace();
        pa7.m_body->m_name = "Body Polar N7 Hub";
        pa7.m_active_wrkpl = xy;
        pa7.m_center = {0, 0};
        pa7.m_sources = GroupReplicate::Sources::BODY;
        pa7.m_source_group = ex_arm.m_uuid;
        pa7.m_count = 7;
        pa7.m_delta_angle = 360.0 / 7.0;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc12_path);
    }
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document dv = Document::new_from_file(doc12_path);
        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc12_path);

        struct PolarCase {
            const char *name;
            double exp_vol;
            u32 exp_deg;
            u32 exp_sheets;
            const char *step_file;
        } pcases[] = {
                {"Polar N5 Bolt Circle", 60.0, 4u, 5u, "test12_polar_n5.step"},
                {"Polar N7 Spoke Hub", exp_hub7, 6u, 1u, "test12_polar_n7_hub.step"},
                {"Polar N9 Nonagonal", 108.0, 6u, 9u, nullptr},
        };
        for (const auto &pc : pcases) {
            const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, pc.name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
            const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, pc.name));
            const double occ_v =
                    (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                          && sv->m_stats.naked_edges == 0 && sv->m_shell_acc.nf.kind == BREP_NF_PRIMITIVE
                          && sv->m_shell_acc.nf.deg == pc.exp_deg && sv->m_shell_acc.n_sheets == pc.exp_sheets,
                  std::string(pc.name) + ": native SolidModelVerified BREP_NF_PRIMITIVE deg="
                          + std::to_string(pc.exp_deg) + " CERT OK (sheets="
                          + std::to_string(sv ? sv->m_shell_acc.n_sheets : 0u) + ")");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - pc.exp_vol) < 1e-3
                              && std::abs(sv->m_stats.exact_volume - occ_v) < 1e-2,
                      std::string(pc.name) + " exact vol matches analytic & OCCT ("
                              + std::to_string(sv->m_stats.exact_volume) + " vs " + std::to_string(occ_v) + ")");
                const TopoDS_Shape &bridged = sv->get_occ_shape_acc();
                BRepCheck_Analyzer an(bridged);
                check(!bridged.IsNull() && an.IsValid() && std::abs(compute_occ_volume(bridged) - pc.exp_vol) < 0.05,
                      std::string(pc.name) + " OCCT interop bridge valid (BRepCheck OK)");
                if (pc.step_file) {
                    const fs::path sp = out_dir / pc.step_file;
                    sv->export_step(sp);
                    BrepStepVerifyReport srep{};
                    u64 s_rc = brep_verify_step_watertight(sp.c_str(), &sv->m_shell_acc, &srep);
                    check(s_rc == BREP_OK && srep.ok, std::string(pc.name) + " AP214 STEP watertight OK");
                    verify_step_occt_roundtrip(sp, pc.exp_vol, pc.name);
                }
            }
        }
    }

    /* =====================================================================
     * TEST 12d [P0 Regression]: Same-Body Shared-Face Mixed-NF GroupPolarArray
     *   Body A: 45-deg beveled wedge (`nf = Q`, beveled face `frame.nf = Q(sqrt(2))` deg 2)
     *   Body B: 60-deg revolved sector (`src_sh.nf = Q(sqrt(3))` deg 2)
     *   Same-body GroupPolarArray on Body A's 45-deg face (`wp_45`) ->
     *   `lifted.nf = Q(sqrt(2)+sqrt(3))` (deg 4) != `frame.nf` (deg 2)!
     *   Exercises explicit `nfe_embed_field` of BOTH `ax_orig` and `ax_unit` into `lifted.nf`!
     * ===================================================================== */
    std::cout << "\n=== TEST 12d: Same-Body Shared-Face Mixed-NF GroupPolarArray (Q(sqrt2) x Q(sqrt3)) ===\n";
    {
        setenv("DUNE3D_VERIFIED_BREP", "1", 1);
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID zx = ref.get_workplane_zx_uuid();

        /* Body A: 45-deg beveled wedge (base_vol = 1752.0) */
        UUID sk_w = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_w).m_name = "Sketch Wedge12d";
        add_poly_lines(doc, sk_w, xy, {{0, 0}, {14, 0}, {14, 4}, {4, 14}, {0, 14}});
        auto &ex_w = doc.insert_group<GroupExtrude>(UUID::random(), sk_w);
        ex_w.m_name = "Wedge 12d";
        ex_w.m_wrkpl = xy;
        ex_w.m_source_group = sk_w;
        ex_w.m_dvec = {0, 0, 12};

        /* Body B: 60-deg revolved cylinder sector (`src_sh.nf = Q(sqrt(3))`, vol = pi*(2^2 - 1^2)*2 / 6 = pi) */
        auto &sk_s = doc.insert_group<GroupSketch>(UUID::random(), ex_w.m_uuid);
        sk_s.m_name = "Sketch Rev60 Seed";
        sk_s.m_body.emplace();
        sk_s.m_body->m_name = "Body Rev60 Seed";
        sk_s.m_active_wrkpl = zx;
        add_rect_lines(doc, sk_s.m_uuid, zx, 14.0, 2.0, 16.0, 3.0); /* u=z in [14,16], v=r in [2,3] */

        auto &rev_s = doc.insert_group<GroupRevolve>(UUID::random(), sk_s.m_uuid);
        rev_s.m_name = "Rev60 Seed";
        rev_s.m_wrkpl = zx;
        rev_s.m_source_group = sk_s.m_uuid;
        rev_s.m_normal = xy;
        rev_s.m_origin = {xy, 1};
        rev_s.m_angle = 60.0;

        /* Attach workplane directly onto Body A's 45-deg beveled face x + y = 18 -> frame.nf = Q(sqrt(2))! */
        const double inv_s2 = 1.0 / std::sqrt(2.0);
        const glm::dvec3 wu_45{-inv_s2, inv_s2, 0.0};
        const glm::dvec3 wv_45{0.0, 0.0, 1.0};
        const glm::dvec3 wn_45{inv_s2, inv_s2, 0.0};

        auto &sk_wp = doc.insert_group<GroupSketch>(UUID::random(), rev_s.m_uuid);
        sk_wp.m_name = "Sketch Bevel Frame";
        sk_wp.m_body.emplace();
        sk_wp.m_body->m_name = "Body Bevel Polar";
        auto &wp_45 = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_45.m_group = sk_wp.m_uuid;
        wp_45.m_origin = {9.0, 9.0, 6.0};
        wp_45.m_normal = glm::normalize(glm::quat_cast(glm::dmat3(wu_45, wv_45, wn_45)));
        wp_45.m_size = {20.0, 20.0};
        sk_wp.m_active_wrkpl = wp_45.m_uuid;

        /* First put the 45-deg wedge into this body so `last_v` provides the shared 45-deg face! */
        auto &ex_w2 = doc.insert_group<GroupExtrude>(UUID::random(), sk_wp.m_uuid);
        ex_w2.m_name = "Wedge SameBody";
        ex_w2.m_wrkpl = xy;
        ex_w2.m_source_group = sk_w;
        ex_w2.m_dvec = {0, 0, 12};

        /* Same-body GroupPolarArray on wp_45 (`frame.nf = Q(sqrt(2))`) of `rev_s` (`src_sh.nf = Q(sqrt(3))`)! */
        auto &pa_mix = doc.insert_group<GroupPolarArray>(UUID::random(), ex_w2.m_uuid);
        pa_mix.m_name = "Polar SharedFace MixedNF";
        pa_mix.m_active_wrkpl = wp_45.m_uuid;
        pa_mix.m_center = {0, 0};
        pa_mix.m_sources = GroupReplicate::Sources::BODY;
        pa_mix.m_source_group = rev_s.m_uuid;
        pa_mix.m_operation = IGroupSolidModel::Operation::UNION;
        pa_mix.m_count = 2;
        pa_mix.m_delta_angle = 180.0;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const fs::path doc12d_path = out_dir / "test12d_mixed_nf_polar.d3ddoc";
        save_doc(doc, doc12d_path);

        const auto *sv = dynamic_cast<const SolidModelVerified *>(pa_mix.get_solid_model());
        const double exp_v_rev = M_PI * (9.0 - 4.0) * 2.0 / 6.0; /* (5/3)*pi */
        const double exp_v12d = (14.0 * 14.0 - 0.5 * 10.0 * 10.0) * 12.0 + 2.0 * exp_v_rev;

        setenv("DUNE3D_VERIFIED_BREP", "0", 1);
        Document do_ = Document::new_from_file(doc12d_path);
        const auto *go = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(do_, "Polar SharedFace MixedNF"));
        const double occ_v =
                (go && go->get_solid_model()) ? compute_occ_volume(go->get_solid_model()->get_occ_shape_acc()) : 0.0;

        check(sv != nullptr && sv->m_stats.used_shared_face_frame && sv->m_stats.cert_rc == (int)BREP_OK
                      && sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0
                      && sv->m_shell_acc.nf.kind == BREP_NF_SQRT2_SQRT3 && sv->m_shell_acc.nf.deg == 4u,
              "Test12d [P0] shared-face Q(sqrt2) x Q(sqrt3) -> Q(sqrt2+sqrt3) deg=4 polar array CERT OK");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - exp_v12d) < 1e-2
                          && std::abs(sv->m_stats.exact_volume - occ_v) < 1e-2,
                  "Test12d exact volume matches analytic & OCCT (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(occ_v) + ")");
            const TopoDS_Shape &bridged = sv->get_occ_shape_acc();
            BRepCheck_Analyzer an(bridged);
            check(!bridged.IsNull() && an.IsValid() && std::abs(compute_occ_volume(bridged) - exp_v12d) < 0.05,
                  "Test12d OCCT interop bridge valid (BRepCheck OK)");
        }
    }

#include "dune3d_verified_doc_test_isolation.inc"

    std::cout << "\n=== TOTAL LIVE VERIFIED x86-64 CALLS: " << SolidModelVerified::total_verified_x64_calls()
              << " ===\n";
    if (g_failures == 0) {
        std::cout << "ALL TESTS PASSED (0 failures)\n";
        return 0;
    }
    std::cerr << "FAILED WITH " << g_failures << " FAILURE(S)\n";
    return 1;
}
