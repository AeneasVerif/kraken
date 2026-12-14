/*
 * dune3d_verified_doc_test.cpp
 * End-to-end verification of REAL Dune 3D Document + SolidModel::create +
 * SolidModelVerified (brep_exact_core + verified x86-64 machine code) +
 * OCCT 7.9.2 lazy interop bridge!
 *
 * Tests:
 *   1. Real .d3ddoc Extrude Box -> Extrude Circular Through-Hole + Polygonal Blind Pocket
 *      (save JSON -> reload Document::new_from_file -> STL + exact AP214 STEP T31 check!)
 *   1b. Single-sketch Extrude with nested circular hole (Even-Odd nesting)
 *   2. Real .d3ddoc GroupSolidModelOperation (UNION, DIFFERENCE, INTERSECTION) between 2 Bodies
 *   3. Real .d3ddoc GroupLathe (Exact Stereographic Torus & Cylinder)
 *   4. OCCT Interop Bridge: SolidModelVerified Extrude+Diff -> OCCT GroupFillet, GroupChamfer,
 *      GroupLinearArray, and SolidModel::export_projections (HLR SVG) — zero downcast crashes!
 *   5. Head-to-head comparison: reload identical .d3ddoc files under DUNE3D_VERIFIED_BREP=1 vs 0!
 */
#include "document/document.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group_chamfer.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_fillet.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_reference.hpp"
#include "document/group/group_sketch.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "document/solid_model/solid_model.hpp"
#include "document/solid_model/solid_model_occ.hpp"
#include "document/solid_model/verified_brep/solid_model_verified.hpp"
#include "logger/logger.hpp"
#include "nlohmann/json.hpp"
#include "preferences/preferences.hpp"
#include "util/fs_util.hpp"
#include "util/util.hpp"
#include <glibmm.h>

#include <BRepCheck_Analyzer.hxx>
#include <BRepGProp.hxx>
#include <GProp_GProps.hxx>
#include <TopExp_Explorer.hxx>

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

void add_rect_lines(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, double x0, double y0, double x1,
                    double y1)
{
    glm::dvec2 pts[4] = {{x0, y0}, {x1, y0}, {x1, y1}, {x0, y1}};
    for (int i = 0; i < 4; i++) {
        auto &line = doc.add_entity<EntityLine2D>(UUID::random());
        line.m_group = group_uu;
        line.m_wrkpl = wrkpl_uu;
        line.m_p1 = pts[i];
        line.m_p2 = pts[(i + 1) % 4];
    }
}

void add_circle(Document &doc, const UUID &group_uu, const UUID &wrkpl_uu, double cx, double cy, double r)
{
    auto &c = doc.add_entity<EntityCircle2D>(UUID::random());
    c.m_group = group_uu;
    c.m_wrkpl = wrkpl_uu;
    c.m_center = {cx, cy};
    c.m_radius = r;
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
        }
    }

    /* =====================================================================
     * TEST 1b: Single-Sketch Extrude with Nested Circular Hole (Even-Odd)
     * ===================================================================== */
    std::cout << "\n=== TEST 1b: Single-Sketch Extrude with Nested Circular Hole ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Plate With Hole";
        add_rect_lines(doc, sk_uu, xy, 0, 0, 12, 12);
        add_circle(doc, sk_uu, xy, 6, 6, 2.5);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Extrude Plate With Hole";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 4};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        const double expected = (12.0 * 12.0 - M_PI * 2.5 * 2.5) * 4.0;
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.naked_edges == 0,
              "Test1b nested-hole sketch extruded via SolidModelVerified (CERT OK, 0 naked)");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - expected) < 1e-4,
                  "Test1b exact volume matches (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(expected) + ")");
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

        /* Test OCCT GroupLinearArray directly on SolidModelVerified (site #5: solid_model_replicate.cpp) */
        auto &arr = doc.insert_group<GroupLinearArray>(UUID::random(), ch.m_uuid);
        arr.m_name = "OCCT Array";
        arr.m_body.emplace();
        arr.m_body->m_name = "Arrayed Body";
        arr.m_sources = GroupReplicate::Sources::BODY;
        arr.m_source_group = ex2.m_uuid; /* directly references SolidModelVerified! */
        arr.m_count = 2;
        arr.m_dvec = {30.0, 0.0, 0.0};
        doc.set_group_generate_pending(arr.m_uuid);
        doc.update_pending();

        const SolidModel *arr_m = arr.get_solid_model();
        check(arr_m != nullptr && arr_m->has_valid_solid()
                      && std::abs(compute_occ_volume(arr_m->get_occ_shape_acc()) - 2.0 * expected_base) < 0.1,
              "Downstream OCCT GroupLinearArray succeeded directly on SolidModelVerified!");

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

    std::cout << "\n=== TOTAL LIVE VERIFIED x86-64 CALLS: " << SolidModelVerified::total_verified_x64_calls()
              << " ===\n";
    if (g_failures == 0) {
        std::cout << "ALL TESTS PASSED (0 failures)\n";
        return 0;
    }
    std::cerr << "FAILED WITH " << g_failures << " FAILURE(S)\n";
    return 1;
}
