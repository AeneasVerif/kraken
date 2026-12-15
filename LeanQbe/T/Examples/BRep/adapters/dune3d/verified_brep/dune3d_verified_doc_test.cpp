/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * dune3d_verified_doc_test.cpp
 * End-to-end ZERO-OCCT verification of REAL Dune 3D Documents +
 * SolidModel::create + SolidModelVerified (`brep_exact_core`, `brep_profiles`,
 * `brep_minkowski`, `brep_hlr`, `brep_freeform`, and live kernel-verified
 * SysV x86-64 machine code: PureGprFull + ExactRat + BezierCert)!
 *
 * Emits AP214 STEP files + manifest.json for strict FreeCAD 1.1.3
 * `BRepCheck=OK` + `BOPCheck=OK` verification.
 */
#include "document/constraint/all_constraints.hpp"
#include "document/document.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
#include "document/entity/entity_bezier3d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_line3d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group_chamfer.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_fillet.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_loft.hpp"
#include "document/group/group_mirror_hv.hpp"
#include "document/group/group_pipe.hpp"
#include "document/group/group_polar_array.hpp"
#include "document/group/group_reference.hpp"
#include "document/group/group_revolve.hpp"
#include "document/group/group_sketch.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "document/solid_model/solid_model.hpp"
#include "document/solid_model/verified_brep/brep_adapter_common.hpp"
#include "document/solid_model/verified_brep/solid_model_verified.hpp"
#include "document/solid_model/verified_brep/solid_model_verified_internal.hpp"
#include "import_step/import.hpp"
#include "logger/logger.hpp"
#include "nlohmann/json.hpp"
#include "preferences/preferences.hpp"
#include "solvespace/src/verified_slvs2/slvs2_solve_cert.hpp"
#include "system/system.hpp"
#include "util/fs_util.hpp"
#include "util/step_exporter.hpp"
#include "util/util.hpp"
#include <glibmm.h>

#include <glm/gtc/quaternion.hpp>

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace dune3d;
namespace fs = std::filesystem;

namespace {

int g_passes = 0;
int g_failures = 0;
std::string g_last_import_warning;

struct StepManifestEntry {
    std::string name;
    std::string filename;
    double expected_volume = 0.0;
    double rel_tol = 5e-3;
    int expected_solids = 1;
};

std::vector<StepManifestEntry> g_step_manifest;

void check(bool cond, const std::string &msg)
{
    if (!cond) {
        std::cerr << "  [FAIL] " << msg << "\n";
        g_failures++;
    }
    else {
        std::cout << "  [PASS] " << msg << "\n";
        g_passes++;
    }
}

void record_step_manifest(const std::string &name, const fs::path &step_path, double expected_vol,
                          double rel_tol = 5e-3, int expected_solids = 1)
{
    check(fs::exists(step_path) && fs::file_size(step_path) > 200
                  && brep_common::verify_step_has_ap214_roots(step_path.c_str()),
          name + " AP214 STEP emitted with valid root entities (" + step_path.filename().string() + ")");
    g_step_manifest.push_back({name, step_path.filename().string(), expected_vol, rel_tol, expected_solids});
}

void write_step_manifest(const fs::path &out_dir)
{
    const fs::path mp = out_dir / "manifest.json";
    std::ofstream out(mp, std::ios::trunc);
    out.imbue(std::locale::classic());
    out << "{\n  \"cases\": [\n";
    out << std::setprecision(10);
    for (size_t i = 0; i < g_step_manifest.size(); i++) {
        const auto &e = g_step_manifest[i];
        out << "    {\"name\": \"" << e.name << "\", \"path\": \"" << e.filename << "\", \"expected_volume\": "
            << e.expected_volume << ", \"rel_tol\": " << e.rel_tol << ", \"expected_solids\": " << e.expected_solids
            << "}" << ((i + 1 < g_step_manifest.size()) ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
    std::cout << "\nWrote FreeCAD STEP manifest (" << g_step_manifest.size() << " cases) -> " << mp << "\n";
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

UUID add_line3d(Document &doc, const UUID &group_uu, glm::dvec3 p1, glm::dvec3 p2)
{
    UUID uu = UUID::random();
    auto &l = doc.add_entity<EntityLine3D>(uu);
    l.m_group = group_uu;
    l.m_p1 = p1;
    l.m_p2 = p2;
    return uu;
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

UUID add_bezier3d(Document &doc, const UUID &group_uu, glm::dvec3 p1, glm::dvec3 c1, glm::dvec3 c2, glm::dvec3 p2)
{
    UUID uu = UUID::random();
    auto &b = doc.add_entity<EntityBezier3D>(uu);
    b.m_group = group_uu;
    b.m_p1 = p1;
    b.m_c1 = c1;
    b.m_c2 = c2;
    b.m_p2 = p2;
    return uu;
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

unsigned int find_edge_endpoints(const SolidModel &m, glm::dvec3 p0, glm::dvec3 p1, double tol = 1e-3)
{
    for (const auto &[eid, poly] : m.m_edges) {
        if (poly.size() < 2)
            continue;
        const glm::dvec3 a = poly.front();
        const glm::dvec3 b = poly.back();
        bool fwd = glm::length(a - p0) < tol && glm::length(b - p1) < tol;
        bool rev = glm::length(a - p1) < tol && glm::length(b - p0) < tol;
        if (fwd || rev)
            return eid;
    }
    return UINT32_MAX;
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

std::string read_file_text(const fs::path &path)
{
    std::ifstream in(path);
    std::ostringstream oss;
    oss << in.rdbuf();
    return oss.str();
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
    fs::path out_dir = (argc > 1) ? fs::path(argv[1]) : fs::path("/tmp/phase4b_dune3d/test_out");
    fs::create_directories(out_dir);

    Logger::get().set_log_handler([](const Logger::Item &it) {
        if (it.level == Logger::Level::INFO && it.domain == Logger::Domain::DOCUMENT) {
            std::cout << "    [LOG] " << it.message << "\n";
        }
        else if (it.level == Logger::Level::WARNING && it.domain == Logger::Domain::IMPORT) {
            g_last_import_warning = it.message;
        }
        else if (it.level == Logger::Level::CRITICAL) {
            std::cerr << "    [CRIT] " << it.message << " " << it.detail << "\n";
        }
    });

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
        ex3.m_offset_mul = 0.5;
        ex3.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();
        save_doc(doc, doc1_path);
    }
    {
        Document loaded = Document::new_from_file(doc1_path);
        const auto *g = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, "Extrude Pocket"));
        const auto *sv = dynamic_cast<const SolidModelVerified *>(g ? g->get_solid_model() : nullptr);
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.verified_x64_calls > 0
                      && sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0
                      && sv->m_stats.toponame_sorted_ok && sv->m_stats.toponame_bsearch_ok,
              "Test1 reloaded .d3ddoc SolidModelVerified CERT OK + TopoName OK");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - expected_vol1) < 1e-4,
                  "Test1 exact volume matches analytic (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(expected_vol1) + ")");
            const fs::path stl_path = out_dir / "test1_pocket.stl";
            sv->export_stl(stl_path);
            check(fs::exists(stl_path) && fs::file_size(stl_path) > 84,
                  "Test1 binary STL exported (" + std::to_string(fs::file_size(stl_path)) + " bytes)");
            const fs::path step_path = out_dir / "test1_pocket.step";
            sv->export_step(step_path);
            record_step_manifest("T01_extrude_pocket", step_path, expected_vol1, 1e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 1b: Single-Sketch Multi-Loop Extrude (Circle + Hex Hole)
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
                      && sv->m_stats.naked_edges == 0 && sv->m_stats.x64_watertight_ok,
              "Test1b multi-hole sketch built via single-shot brep_make_extrude_general_rat");
        if (sv) {
            check(std::abs(sv->m_stats.exact_volume - expected) < 1e-4,
                  "Test1b exact volume matches (" + std::to_string(sv->m_stats.exact_volume) + " vs "
                          + std::to_string(expected) + ")");
            const fs::path step1b = out_dir / "test1b_multihole.step";
            sv->export_step(step1b);
            record_step_manifest("T01b_multihole_plate", step1b, expected, 1e-3, 1);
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
            const char *step;
        } ops[] = {
                {"Op Union", 1750.0, "test2_union.step"},
                {"Op Difference", 750.0, "test2_diff.step"},
                {"Op Intersection", 250.0, "test2_inter.step"},
        };
        for (const auto &oe : ops) {
            const auto *g = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, oe.name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(g ? g->get_solid_model() : nullptr);
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.verified_x64_calls > 0
                          && sv->m_stats.x64_watertight_ok && sv->m_stats.naked_edges == 0,
                  std::string(oe.name) + ": SolidModelVerified CERT OK");
            if (sv) {
                check(std::abs(sv->m_stats.exact_volume - oe.vol) < 1e-4,
                      std::string(oe.name) + " exact volume == " + std::to_string(oe.vol));
                const fs::path sp = out_dir / oe.step;
                sv->export_step(sp);
                record_step_manifest(oe.name, sp, oe.vol, 1e-3, 1);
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
        UUID zx = ref.get_workplane_zx_uuid();

        UUID skT_uu = doc.get_groups_sorted().back()->m_uuid;
        auto &skT = doc.get_group<GroupSketch>(skT_uu);
        skT.m_name = "Sketch Torus";
        skT.m_active_wrkpl = zx;
        add_circle(doc, skT_uu, zx, 0.0, 10.0, 3.0);

        auto &latheT = doc.insert_group<GroupLathe>(UUID::random(), skT_uu);
        latheT.m_name = "Lathe Torus";
        latheT.m_wrkpl = zx;
        latheT.m_source_group = skT_uu;
        latheT.m_normal = xy;
        latheT.m_origin = {xy, 1};

        auto &skC = doc.insert_group<GroupSketch>(UUID::random(), latheT.m_uuid);
        skC.m_name = "Sketch Cyl";
        skC.m_body.emplace();
        skC.m_body->m_name = "Body Lathe Cyl";
        skC.m_active_wrkpl = zx;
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
                      && svT->m_stats.naked_edges == 0
                      && std::abs(svT->m_stats.exact_volume - expected_torus_vol) < 1e-2,
              "Lathe Torus: SolidModelVerified CERT OK + exact volume");
        if (svT) {
            const fs::path sp = out_dir / "test3_torus.step";
            svT->export_step(sp);
            record_step_manifest("T03_lathe_torus", sp, expected_torus_vol, 2e-3, 1);
        }

        const auto *gC = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(loaded, "Lathe Cyl"));
        const auto *svC = dynamic_cast<const SolidModelVerified *>(gC ? gC->get_solid_model() : nullptr);
        check(svC != nullptr && svC->m_stats.cert_rc == (int)BREP_OK && svC->m_stats.x64_watertight_ok
                      && svC->m_stats.naked_edges == 0 && std::abs(svC->m_stats.exact_volume - expected_cyl_vol) < 1e-2,
              "Lathe Cyl: SolidModelVerified CERT OK + exact volume");
    }

    /* =====================================================================
     * TEST 4: Zero-OCCT Full Feature Chain (Extrude+Bore -> Fillet -> Chamfer
     *         -> LinearArray -> Native HLR SVG/DXF Projection!)
     * ===================================================================== */
    std::cout << "\n=== TEST 4: 100% Zero-OCCT Chain (Extrude+Bore -> Fillet -> Chamfer -> Array -> HLR) ===\n";
    const fs::path doc4_path = out_dir / "test4_chain.d3ddoc";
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

        const unsigned int fillet_eid = sv ? find_vertical_edge(*sv, 0.0, 0.0, 10.0) : UINT32_MAX;
        check(fillet_eid != UINT32_MAX, "Test4 located (0,0) vertical edge for native GroupFillet");

        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex2.m_uuid);
        fil.m_name = "Native Fillet";
        fil.m_radius = 1.5;
        if (fillet_eid != UINT32_MAX)
            fil.m_edges.insert(fillet_eid);

        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();

        const auto *fil_sv = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        const double expected_base = 20.0 * 16.0 * 10.0 - M_PI * 9.0 * 10.0;
        const double expected_fil_vol = expected_base - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 10.0;
        check(fil_sv != nullptr && fil_sv->has_valid_solid() && fil_sv->m_stats.x64_watertight_ok
                      && fil_sv->m_stats.naked_edges == 0
                      && std::abs(fil_sv->m_stats.exact_volume - expected_fil_vol) < 0.05,
              "Test4 native zero-OCCT GroupFillet succeeded on holed block (vol="
                      + std::to_string(fil_sv ? fil_sv->m_stats.exact_volume : 0.0) + " vs "
                      + std::to_string(expected_fil_vol) + ")");

        auto &ch = doc.insert_group<GroupChamfer>(UUID::random(), fil.m_uuid);
        ch.m_name = "Native Chamfer";
        ch.m_radius = 1.0;
        const unsigned int ch_eid = fil_sv ? find_vertical_edge(*fil_sv, 20.0, 0.0, 10.0) : UINT32_MAX;
        if (ch_eid != UINT32_MAX)
            ch.m_edges.insert(ch_eid);

        doc.set_group_generate_pending(ch.m_uuid);
        doc.update_pending();

        const auto *ch_sv = dynamic_cast<const SolidModelVerified *>(ch.get_solid_model());
        const double expected_ch_vol = expected_fil_vol - 0.5 * 1.0 * 1.0 * 10.0;
        check(ch_sv != nullptr && ch_sv->has_valid_solid() && ch_sv->m_stats.x64_watertight_ok
                      && ch_sv->m_stats.naked_edges == 0
                      && std::abs(ch_sv->m_stats.exact_volume - expected_ch_vol) < 0.05,
              "Test4 native zero-OCCT GroupChamfer succeeded after GroupFillet (vol="
                      + std::to_string(ch_sv ? ch_sv->m_stats.exact_volume : 0.0) + " vs "
                      + std::to_string(expected_ch_vol) + ")");
        if (ch_sv) {
            const fs::path sp4 = out_dir / "test4_fillet_chamfer.step";
            ch_sv->export_step(sp4);
            record_step_manifest("T04_bore_fillet_chamfer", sp4, expected_ch_vol, 2e-3, 1);
        }

        auto &arr = doc.insert_group<GroupLinearArray>(UUID::random(), ch.m_uuid);
        arr.m_name = "Native Array of Filleted+Chamfered";
        arr.m_body.emplace();
        arr.m_body->m_name = "Arrayed Body";
        arr.m_sources = GroupReplicate::Sources::BODY;
        arr.m_source_group = ch.m_uuid;
        arr.m_count = 2;
        arr.m_dvec = {30.0, 0.0, 0.0};

        doc.set_group_generate_pending(arr.m_uuid);
        doc.update_pending();

        const auto *arr_sv = dynamic_cast<const SolidModelVerified *>(arr.get_solid_model());
        check(arr_sv != nullptr && arr_sv->has_valid_solid() && arr_sv->m_stats.x64_watertight_ok
                      && arr_sv->m_stats.naked_edges == 0
                      && std::abs(arr_sv->m_stats.exact_volume - 2.0 * expected_ch_vol) < 0.1,
              "Test4 native GroupLinearArray succeeded directly on Filleted+Chamfered SolidModelVerified!");

        if (ch_sv) {
            const fs::path svg_path = out_dir / "test4_projection.svg";
            const glm::dquat iso_q = glm::normalize(glm::quat_cast(glm::dmat3(
                    glm::normalize(glm::dvec3(1.0, -1.0, 0.0)), glm::normalize(glm::dvec3(1.0, 1.0, 2.0)),
                    glm::normalize(glm::dvec3(1.0, 1.0, -1.0)))));
            SolidModel::export_projections(svg_path, {ch_sv}, {10, 8, 5}, iso_q);
            const std::string svg_txt = read_file_text(svg_path);
            check(fs::exists(svg_path) && svg_txt.find("<svg") != std::string::npos
                          && svg_txt.find("id=\"visible\"") != std::string::npos
                          && svg_txt.find("id=\"hidden\"") != std::string::npos
                          && svg_txt.find("<line") != std::string::npos,
                  "Test4 native brep_hlr SolidModel::export_projections SVG valid ("
                          + std::to_string(svg_txt.size()) + " bytes)");
        }
        save_doc(doc, doc4_path);
    }

    /* =====================================================================
     * TEST 5: Deterministic Reload Timing Table (Zero-OCCT Verified Engine)
     * ===================================================================== */
    std::cout << "\n=== TEST 5: Zero-OCCT Document Reload Timing & Determinism Table ===\n";
    struct BenchDoc {
        const char *label;
        fs::path path;
        const char *target_group;
        double exp_vol;
    } benches[] = {
            {"Test1 Pocket", doc1_path, "Extrude Pocket", expected_vol1},
            {"Test2 Union", doc2_path, "Op Union", 1750.0},
            {"Test2 Diff", doc2_path, "Op Difference", 750.0},
            {"Test2 Inter", doc2_path, "Op Intersection", 250.0},
            {"Test3 Torus", doc3_path, "Lathe Torus", expected_torus_vol},
            {"Test3 Cyl", doc3_path, "Lathe Cyl", expected_cyl_vol},
    };
    std::cout << std::left << std::setw(18) << "Benchmark" << std::setw(12) << "Time(ms)" << std::setw(14) << "Vol"
              << std::setw(14) << "ExpVol" << std::setw(10) << "Naked" << std::setw(12) << "x64 Calls" << "\n";
    std::cout << std::string(80, '-') << "\n";
    for (const auto &b : benches) {
        uint64_t x64_before = SolidModelVerified::total_verified_x64_calls();
        auto tv0 = std::chrono::steady_clock::now();
        Document dv = Document::new_from_file(b.path);
        auto tv1 = std::chrono::steady_clock::now();
        double ver_ms = std::chrono::duration<double, std::milli>(tv1 - tv0).count();
        uint64_t x64_delta = SolidModelVerified::total_verified_x64_calls() - x64_before;
        const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(dv, b.target_group));
        const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
        double ver_vol = sv ? sv->m_stats.exact_volume : 0.0;
        int ver_naked = sv ? sv->m_stats.naked_edges : -1;
        double rel_err = std::abs(ver_vol - b.exp_vol) / std::max(1.0, std::abs(b.exp_vol));
        std::cout << std::left << std::setw(18) << b.label << std::fixed << std::setprecision(2) << std::setw(12)
                  << ver_ms << std::setprecision(4) << std::setw(14) << ver_vol << std::setw(14) << b.exp_vol
                  << std::setw(10) << ver_naked << std::setw(12) << x64_delta << "\n";
        check(sv != nullptr && rel_err < 1e-4 && ver_naked == 0 && x64_delta > 0,
              std::string(b.label) + ": zero-OCCT reload exact vol, 0 naked, x64>0");
    }

    /* =====================================================================
     * TEST 6: Shared Face-Workplane Exact Frames (Axis-Aligned & Oblique 45 deg)
     * ===================================================================== */
    std::cout << "\n=== TEST 6: Shared Face-Workplane Exact Frames (Top Face + Oblique 45-deg Bevel) ===\n";
    {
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
        check(sv_boss != nullptr && sv_boss->m_stats.used_shared_face_frame && sv_boss->m_stats.cert_rc == (int)BREP_OK
                      && sv_pk != nullptr && sv_pk->m_stats.used_shared_face_frame
                      && sv_pk->m_stats.cert_rc == (int)BREP_OK && sv_pk->m_stats.naked_edges == 0
                      && std::abs(sv_pk->m_stats.exact_volume - exp_vol6a) < 1e-3,
              "Test6a axis-aligned top-face boss + pocket shared exact frame (CERT OK)");
    }
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_wedge = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_wedge).m_name = "Sketch 45-deg Bevel Block";
        add_poly_lines(doc, sk_wedge, xy, {{0, 0}, {14, 0}, {14, 4}, {4, 14}, {0, 14}});

        auto &ex_wedge = doc.insert_group<GroupExtrude>(UUID::random(), sk_wedge);
        ex_wedge.m_name = "Extrude Bevel Block";
        ex_wedge.m_wrkpl = xy;
        ex_wedge.m_source_group = sk_wedge;
        ex_wedge.m_dvec = {0, 0, 12};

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

        const auto *sv_pk = dynamic_cast<const SolidModelVerified *>(ex_ob_pk.get_solid_model());
        const double base_vol = (14.0 * 14.0 - 0.5 * 10.0 * 10.0) * 12.0;
        const double exp_vol6b = base_vol + 4.0 * 4.0 * 4.0 - M_PI * 1.2 * 1.2 * 3.0;
        check(sv_pk != nullptr && sv_pk->m_stats.used_shared_face_frame && sv_pk->m_stats.cert_rc == (int)BREP_OK
                      && sv_pk->m_stats.naked_edges == 0 && sv_pk->m_shell_acc.nf.kind == BREP_NF_SQRT2
                      && std::abs(sv_pk->m_stats.exact_volume - exp_vol6b) < 1e-3,
              "Test6b oblique 45-deg Q(sqrt(2)) shared frame boss + circular pocket CERT OK");
        if (sv_pk) {
            const fs::path step6b = out_dir / "test6b_oblique.step";
            sv_pk->export_step(step6b);
            record_step_manifest("T06b_oblique_sqrt2", step6b, exp_vol6b, 2e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 7: Edge-Level TNP R02 Survival + Native Zero-OCCT GroupFillet!
     * ===================================================================== */
    std::cout << "\n=== TEST 7: TNP R02 Edge-Key & Native Zero-OCCT GroupFillet Survival ===\n";
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk1_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk1_uu).m_name = "Sketch TNP Base";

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
        const unsigned int orig_eid = sv1 ? find_vertical_edge(*sv1, 0.0, 0.0, 10.0) : UINT32_MAX;
        check(sv1 != nullptr && orig_eid != UINT32_MAX && orig_eid >= 0x80000000u,
              "Test7 recorded stable TopoName m_edges key for (0,0) edge");

        auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex1.m_uuid);
        fil.m_name = "TNP Native Fillet";
        fil.m_radius = 1.5;
        fil.m_edges.insert(orig_eid);
        doc.set_group_generate_pending(fil.m_uuid);
        doc.update_pending();

        const double exp_fil_v1 = 20.0 * 16.0 * 10.0 - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 10.0;
        const auto *fil_m1 = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        check(fil_m1 != nullptr && std::abs(fil_m1->m_stats.exact_volume - exp_fil_v1) < 0.05,
              "Test7 initial native GroupFillet attached to (0,0) edge");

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
        ex_pk.m_offset_mul = 8.0 / 14.0;
        ex_pk.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_mut = dynamic_cast<const SolidModelVerified *>(ex_pk.get_solid_model());
        const unsigned int mutated_eid = sv_mut ? find_vertical_edge(*sv_mut, 0.0, 0.0, 14.0) : UINT32_MAX;
        check(sv_mut != nullptr && mutated_eid == orig_eid && sv_mut->m_edges.count(orig_eid) == 1u,
              "Test7 TNP R02 SURVIVED across dim edit + inserted hole + pocket");

        const auto *fil_m2 = dynamic_cast<const SolidModelVerified *>(fil.get_solid_model());
        const double exp_mut_base = 28.0 * 22.0 * 14.0 - M_PI * 9.0 * 14.0 - 5.0 * 4.0 * 6.0;
        const double exp_fil_v2 = exp_mut_base - (1.0 - M_PI / 4.0) * 1.5 * 1.5 * 14.0;
        check(fil_m2 != nullptr && fil_m2->has_valid_solid() && fil_m2->m_stats.x64_watertight_ok
                      && std::abs(fil_m2->m_stats.exact_volume - exp_fil_v2) < 0.05,
              "Test7 native zero-OCCT GroupFillet stayed attached to (0,0) edge after mutation");
        if (fil_m2) {
            const fs::path sp7 = out_dir / "test7_tnp_fillet.step";
            fil_m2->export_step(sp7);
            record_step_manifest("T07_tnp_mutated_fillet", sp7, exp_fil_v2, 2e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 8: EntityArc2D Mixed Line+Arc Multi-Loop GroupExtrude
     * ===================================================================== */
    std::cout << "\n=== TEST 8: EntityArc2D Rounded-Rect + Circular Hole GroupExtrude ===\n";
    const double exp_vol8 = (16.0 * 10.0 - (4.0 - M_PI) * 4.0 - M_PI * 4.0) * 5.0;
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        doc.get_group(sk_uu).m_name = "Sketch Rounded Plate";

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

        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.naked_edges == 0 && std::abs(sv->m_stats.exact_volume - exp_vol8) < 1e-3,
              "Test8 EntityArc2D rounded rect + hole extruded via SolidModelVerified");
        if (sv) {
            const fs::path sp8 = out_dir / "test8_arc2d.step";
            sv->export_step(sp8);
            record_step_manifest("T08_arc2d_rounded_plate", sp8, exp_vol8, 2e-3, 1);
        }
    }

    /* =====================================================================
     * TEST 9: General Polygon+Arc GroupLathe & Partial GroupRevolve
     * ===================================================================== */
    std::cout << "\n=== TEST 9: General Lathe (Grooved Pulley) & Partial GroupRevolve ===\n";
    const double exp_pulley9 = 192.0 * M_PI - (6.0 * M_PI * M_PI - (4.0 / 3.0) * M_PI);
    {
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID zx = ref.get_workplane_zx_uuid();

        UUID skP_uu = doc.get_groups_sorted().back()->m_uuid;
        auto &skP = doc.get_group<GroupSketch>(skP_uu);
        skP.m_name = "Sketch Grooved Pulley";
        skP.m_active_wrkpl = zx;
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
        revSym.m_mode = GroupRevolve::Mode::OFFSET_SYMMETRIC;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        struct RevCase {
            const char *name;
            double exp_vol;
            const char *step;
        } rcases[] = {
                {"Lathe Grooved Pulley", exp_pulley9, "test9_pulley.step"},
                {"Revolve 90 Pulley Sector", 0.25 * exp_pulley9, "test9_rev90.step"},
                {"Revolve Sym 120 Sector", (1.0 / 3.0) * exp_pulley9, nullptr},
        };
        for (const auto &rc : rcases) {
            const auto *gv = dynamic_cast<const IGroupSolidModel *>(find_group_by_name(doc, rc.name));
            const auto *sv = dynamic_cast<const SolidModelVerified *>(gv ? gv->get_solid_model() : nullptr);
            check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                          && sv->m_stats.naked_edges == 0 && std::abs(sv->m_stats.exact_volume - rc.exp_vol) < 0.05,
                  std::string(rc.name) + ": SolidModelVerified CERT OK + exact volume");
            if (sv && rc.step) {
                const fs::path sp = out_dir / rc.step;
                sv->export_step(sp);
                record_step_manifest(rc.name, sp, rc.exp_vol, 3e-3, 1);
            }
        }
    }

    /* =====================================================================
     * TEST 10-13f: LinearArray, MirrorHV, PolarArray (n=7), Wrap Arc
     * ===================================================================== */
    std::cout << "\n=== TEST 10-13f: LinearArray, MirrorHV, PolarArray (n=7 Hub), Wrap Arc ===\n";
    {
        /* TEST 10: LinearArray */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        add_rect_lines(doc, sk_uu, xy, 0, 0, 6, 4);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "Seed Block";
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 5};

        auto &arr_ov = doc.insert_group<GroupLinearArray>(UUID::random(), ex.m_uuid);
        arr_ov.m_name = "Overlapping LinearArray";
        arr_ov.m_body.emplace();
        arr_ov.m_sources = GroupReplicate::Sources::BODY;
        arr_ov.m_source_group = ex.m_uuid;
        arr_ov.m_count = 3;
        arr_ov.m_dvec = {4.0, 0.0, 0.0};

        auto &arr_dj = doc.insert_group<GroupLinearArray>(UUID::random(), arr_ov.m_uuid);
        arr_dj.m_name = "Disjoint LinearArray";
        arr_dj.m_body.emplace();
        arr_dj.m_sources = GroupReplicate::Sources::BODY;
        arr_dj.m_source_group = ex.m_uuid;
        arr_dj.m_count = 3;
        arr_dj.m_dvec = {10.0, 0.0, 0.0};

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv_ov = dynamic_cast<const SolidModelVerified *>(arr_ov.get_solid_model());
        const auto *sv_dj = dynamic_cast<const SolidModelVerified *>(arr_dj.get_solid_model());
        check(sv_ov != nullptr && sv_ov->m_shell_acc.n_sheets == 1u && std::abs(sv_ov->m_stats.exact_volume - 280.0) < 1e-3,
              "Test10 overlapping GroupLinearArray exact vol=280, 1 sheet");
        check(sv_dj != nullptr && sv_dj->m_shell_acc.n_sheets == 3u && std::abs(sv_dj->m_stats.exact_volume - 360.0) < 1e-3,
              "Test10 disjoint GroupLinearArray exact vol=360, 3 sheets");
    }
    {
        /* TEST 11: GroupMirrorVertical */
        const double exp_lblock = (10.0 * 8.0 - 5.0 * 4.0 - M_PI * 1.5 * 1.5) * 6.0;
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        add_poly_lines(doc, sk_uu, xy, {{0, 0}, {10, 0}, {10, 4}, {5, 4}, {5, 8}, {0, 8}});
        add_circle(doc, sk_uu, xy, 2.5, 2.5, 1.5);

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_wrkpl = xy;
        ex.m_source_group = sk_uu;
        ex.m_dvec = {0, 0, 6};

        auto &mir_both = doc.insert_group<GroupMirrorVertical>(UUID::random(), ex.m_uuid);
        mir_both.m_name = "Mirror Flush Union";
        mir_both.m_body.emplace();
        mir_both.m_active_wrkpl = xy;
        mir_both.m_sources = GroupReplicate::Sources::BODY;
        mir_both.m_source_group = ex.m_uuid;
        mir_both.m_include_source = true;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv = dynamic_cast<const SolidModelVerified *>(mir_both.get_solid_model());
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.naked_edges == 0 && std::abs(sv->m_stats.exact_volume - 2.0 * exp_lblock) < 1e-2,
              "Test11 native GroupMirrorVertical det=-1 flush union CERT OK");
        if (sv) {
            const fs::path sp11 = out_dir / "test11_mirror_union.step";
            sv->export_step(sp11);
            record_step_manifest("T11_mirror_flush_union", sp11, 2.0 * exp_lblock, 2e-3, 1);
        }
    }
    {
        /* TEST 12: Arbitrary-n GroupPolarArray (n=7 overlapping spoke hub, BREP_NF_PRIMITIVE deg=6) */
        const double exp_hub7 = 3.0 * 7.0 * (14.0 - 1.0 / std::tan(M_PI / 7.0));
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk_arm = doc.get_groups_sorted().back()->m_uuid;
        add_rect_lines(doc, sk_arm, xy, -2, -1, 7, 1);

        auto &ex_arm = doc.insert_group<GroupExtrude>(UUID::random(), sk_arm);
        ex_arm.m_wrkpl = xy;
        ex_arm.m_source_group = sk_arm;
        ex_arm.m_dvec = {0, 0, 3};

        auto &pa7 = doc.insert_group<GroupPolarArray>(UUID::random(), ex_arm.m_uuid);
        pa7.m_name = "Polar N7 Spoke Hub";
        pa7.m_body.emplace();
        pa7.m_active_wrkpl = xy;
        pa7.m_center = {0, 0};
        pa7.m_sources = GroupReplicate::Sources::BODY;
        pa7.m_source_group = ex_arm.m_uuid;
        pa7.m_count = 7;
        pa7.m_delta_angle = 360.0 / 7.0;

        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const auto *sv7 = dynamic_cast<const SolidModelVerified *>(pa7.get_solid_model());
        check(sv7 != nullptr && sv7->m_stats.cert_rc == (int)BREP_OK && sv7->m_stats.x64_watertight_ok
                      && sv7->m_stats.naked_edges == 0 && sv7->m_shell_acc.nf.kind == BREP_NF_PRIMITIVE
                      && sv7->m_shell_acc.nf.deg == 6u && sv7->m_shell_acc.n_sheets == 1u
                      && std::abs(sv7->m_stats.exact_volume - exp_hub7) < 1e-2,
              "Test12 GroupPolarArray n=7 overlapping spoke hub (BREP_NF_PRIMITIVE deg=6) CERT OK");
        if (sv7) {
            const fs::path sp12 = out_dir / "test12_polar_n7_hub.step";
            sv7->export_step(sp12);
            record_step_manifest("T12_polar_n7_hub", sp12, exp_hub7, 2e-3, 1);
        }
    }
    {
        /* TEST 13f: Wrap-around [ARC0, LINE1, ARC2] Cayley arc loop extrusion */
        Document doc;
        auto &ref = doc.get_reference_group();
        UUID xy = ref.get_workplane_xy_uuid();
        UUID sk = doc.get_groups_sorted().back()->m_uuid;
        const double R = 10.0;
        const glm::dvec2 p0(R, 0.0);
        const glm::dvec2 p1(R * std::cos(50.0 * M_PI / 180.0), R * std::sin(50.0 * M_PI / 180.0));
        const glm::dvec2 p2(R * std::cos(110.0 * M_PI / 180.0), R * std::sin(110.0 * M_PI / 180.0));
        add_arc(doc, sk, xy, p0, p1, {0.0, 0.0});
        add_line(doc, sk, xy, p2, p0);
        add_arc(doc, sk, xy, p1, p2, {0.0, 0.0});

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
        ex.m_wrkpl = xy;
        ex.m_source_group = sk;
        ex.m_dvec = {0, 0, 5};
        doc.set_group_generate_pending(ref.m_uuid);
        doc.update_pending();

        const double theta = 110.0 * M_PI / 180.0;
        const double exp_v = 0.5 * R * R * (theta - std::sin(theta)) * 5.0;
        const auto *sv = dynamic_cast<const SolidModelVerified *>(ex.get_solid_model());
        check(sv != nullptr && sv->m_stats.cert_rc == (int)BREP_OK && sv->m_stats.x64_watertight_ok
                      && sv->m_stats.naked_edges == 0 && std::abs(sv->m_stats.exact_volume - exp_v) < 0.05,
              "Test13f wrap-around [ARC0, LINE1, ARC2] Cayley loop extruded cleanly");
    }

#include "dune3d_verified_doc_test_freeform.inc"

    /* =====================================================================
     * TEST 20: Live Verified SysV x86-64 SLVS2 `System::solve()` Certification
     *          (Algebraic Bracket + Angular ConstraintLinesAngle Crank-Slider)
     * ===================================================================== */
    std::cout << "\n=== TEST 20: Live Verified SLVS2 System::solve() Certification (Algebraic + Angular Crank-Slider) ===\n";
    {
        /* Snapshot telemetry from Tests 1-19 first (confirm 0 SLVS2 rejections/errors across whole suite!) */
        const char *perf_env = std::getenv("LEANQBE_SLVS2_PERF_CHECK");
        const bool strict_perf = (perf_env != nullptr && perf_env[0] != '\0' && perf_env[0] != '0');
        Slvs2SolveCertStats pre_st = {};
        slvs2_solve_cert_get_stats(&pre_st);
        std::cout << "  [Tests 1-19 SLVS2 telemetry] calls=" << pre_st.total_calls
                  << " ok_krawczyk=" << pre_st.ok_krawczyk << " ok_res=" << pre_st.ok_residual
                  << " ok_trig=" << pre_st.ok_krawczyk_trig
                  << " rej=(res:" << pre_st.rejected_residual << " rank:" << pre_st.rejected_rank
                  << " kraw:" << pre_st.rejected_krawczyk << " dom:" << pre_st.rejected_domain
                  << " bad:" << pre_st.rejected_bad_wire << " unsup:" << pre_st.unsupported_op
                  << " lim:" << pre_st.limit_exceeded << ") avg_us=" << pre_st.avg_us << "\n";
        check(pre_st.ok_krawczyk > 0ULL && pre_st.rejected_residual == 0ULL && pre_st.rejected_rank == 0ULL
                      && pre_st.rejected_krawczyk == 0ULL && pre_st.rejected_domain == 0ULL
                      && pre_st.rejected_bad_wire == 0ULL && pre_st.unsupported_op == 0ULL
                      && pre_st.limit_exceeded == 0ULL,
              "Test20a Tests 1-19 live Dune 3D solves certified by SLVS2 (ok_krawczyk="
                      + std::to_string(pre_st.ok_krawczyk) + ", ok_res=" + std::to_string(pre_st.ok_residual)
                      + ", 0 rejections/errors)");

        /* 20b: Algebraic constrained right-triangle sketch solved under STRICT=1 */
        slvs2_solve_cert_reset_stats();
        slvs2_solve_cert_set_strict_mode(1);
        {
            Document doc;
            auto &ref = doc.get_reference_group();
            UUID xy = ref.get_workplane_xy_uuid();
            UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
            doc.get_group(sk_uu).m_name = "Sketch Algebraic Triangle";

            auto &l_base = doc.add_entity<EntityLine2D>(UUID::random());
            l_base.m_group = sk_uu;
            l_base.m_wrkpl = xy;
            l_base.m_p1 = {0.0, 0.0};
            l_base.m_p2 = {12.0, 0.5};

            auto &l_leg = doc.add_entity<EntityLine2D>(UUID::random());
            l_leg.m_group = sk_uu;
            l_leg.m_wrkpl = xy;
            l_leg.m_p1 = {12.0, 0.5};
            l_leg.m_p2 = {11.5, 9.0};

            auto &l_hyp = doc.add_entity<EntityLine2D>(UUID::random());
            l_hyp.m_group = sk_uu;
            l_hyp.m_wrkpl = xy;
            l_hyp.m_p1 = {11.5, 9.0};
            l_hyp.m_p2 = {0.2, 0.1};

            auto add_coinc = [&](EntityAndPoint a, EntityAndPoint b) {
                auto &c = doc.add_constraint<ConstraintPointsCoincident>(UUID::random());
                c.m_group = sk_uu;
                c.m_wrkpl = xy;
                c.m_entity1 = a;
                c.m_entity2 = b;
            };
            add_coinc({l_base.m_uuid, 1}, {xy, 1});
            add_coinc({l_base.m_uuid, 2}, {l_leg.m_uuid, 1});
            add_coinc({l_leg.m_uuid, 2}, {l_hyp.m_uuid, 1});
            add_coinc({l_hyp.m_uuid, 2}, {l_base.m_uuid, 1});

            auto &ch = doc.add_constraint<ConstraintHorizontal>(UUID::random());
            ch.m_group = sk_uu;
            ch.m_wrkpl = xy;
            ch.m_entity1 = {l_base.m_uuid, 1};
            ch.m_entity2 = {l_base.m_uuid, 2};

            auto &cv = doc.add_constraint<ConstraintVertical>(UUID::random());
            cv.m_group = sk_uu;
            cv.m_wrkpl = xy;
            cv.m_entity1 = {l_leg.m_uuid, 1};
            cv.m_entity2 = {l_leg.m_uuid, 2};

            auto &cd1 = doc.add_constraint<ConstraintPointDistance>(UUID::random());
            cd1.m_group = sk_uu;
            cd1.m_wrkpl = xy;
            cd1.m_entity1 = {l_base.m_uuid, 1};
            cd1.m_entity2 = {l_base.m_uuid, 2};
            cd1.m_distance = 12.0;

            auto &cd2 = doc.add_constraint<ConstraintPointDistance>(UUID::random());
            cd2.m_group = sk_uu;
            cd2.m_wrkpl = xy;
            cd2.m_entity1 = {l_leg.m_uuid, 1};
            cd2.m_entity2 = {l_leg.m_uuid, 2};
            cd2.m_distance = 9.0;

            System sys(doc, sk_uu);
            auto sr = sys.solve();
            sys.update_document();

            Slvs2SolveCertResult last = {};
            slvs2_solve_cert_get_last_result(&last);
            const double hyp_len = glm::length(l_hyp.m_p1 - l_hyp.m_p2);
            std::cout << "  [20b Algebraic] result=" << (int)sr.result << " dof=" << sr.dof
                      << " hyp=" << hyp_len << " SLVS2=" << slvs2_solve_cert_status_name(last.status)
                      << " res=" << last.max_abs_res << " kappa=" << last.kappa_inf
                      << " us=" << last.elapsed_us << "\n";
            check(sr.result == SolveResult::OKAY && sr.dof == 0 && std::abs(hyp_len - 15.0) < 1e-6
                          && last.status == SLVS1_OK_KRAWCZYK && last.dof == 0ULL
                          && std::isfinite(last.elapsed_us) && last.elapsed_us > 0.0
                          && (!strict_perf || last.elapsed_us < 200.0),
                  "Test20b algebraic constrained 9-12-15 triangle solved & SLVS2-certified OK_KRAWCZYK ("
                          + std::to_string(last.elapsed_us) + " us)");
        }

        /* 20c: Angular ConstraintLinesAngle Crank-Slider sketch solved live under STRICT=1 */
        slvs2_solve_cert_reset_stats();
        {
            Document doc;
            auto &ref = doc.get_reference_group();
            UUID xy = ref.get_workplane_xy_uuid();
            UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
            doc.get_group(sk_uu).m_name = "Sketch Angular Crank-Slider";

            /* Horizontal guide axis L_ref from origin (0,0) to (80,0) */
            auto &l_ref = doc.add_entity<EntityLine2D>(UUID::random());
            l_ref.m_group = sk_uu;
            l_ref.m_wrkpl = xy;
            l_ref.m_p1 = {0.0, 0.0};
            l_ref.m_p2 = {80.0, 0.0};

            /* Crank L1 of length 20 at 37 deg above +X */
            auto &l_crank = doc.add_entity<EntityLine2D>(UUID::random());
            l_crank.m_group = sk_uu;
            l_crank.m_wrkpl = xy;
            l_crank.m_p1 = {0.0, 0.0};
            l_crank.m_p2 = {15.0, 12.0};

            /* Connecting rod L2 of length 50 from crank tip to slider on L_ref */
            auto &l_rod = doc.add_entity<EntityLine2D>(UUID::random());
            l_rod.m_group = sk_uu;
            l_rod.m_wrkpl = xy;
            l_rod.m_p1 = {15.0, 12.0};
            l_rod.m_p2 = {64.0, 0.0};

            auto add_coinc = [&](EntityAndPoint a, EntityAndPoint b) {
                auto &c = doc.add_constraint<ConstraintPointsCoincident>(UUID::random());
                c.m_group = sk_uu;
                c.m_wrkpl = xy;
                c.m_entity1 = a;
                c.m_entity2 = b;
            };
            add_coinc({l_ref.m_uuid, 1}, {xy, 1});
            add_coinc({l_crank.m_uuid, 1}, {xy, 1});
            add_coinc({l_crank.m_uuid, 2}, {l_rod.m_uuid, 1});

            auto &ch_ref = doc.add_constraint<ConstraintHorizontal>(UUID::random());
            ch_ref.m_group = sk_uu;
            ch_ref.m_wrkpl = xy;
            ch_ref.m_entity1 = {l_ref.m_uuid, 1};
            ch_ref.m_entity2 = {l_ref.m_uuid, 2};

            auto &cd_ref = doc.add_constraint<ConstraintPointDistance>(UUID::random());
            cd_ref.m_group = sk_uu;
            cd_ref.m_wrkpl = xy;
            cd_ref.m_entity1 = {l_ref.m_uuid, 1};
            cd_ref.m_entity2 = {l_ref.m_uuid, 2};
            cd_ref.m_distance = 80.0;

            auto &cd_crank = doc.add_constraint<ConstraintPointDistance>(UUID::random());
            cd_crank.m_group = sk_uu;
            cd_crank.m_wrkpl = xy;
            cd_crank.m_entity1 = {l_crank.m_uuid, 1};
            cd_crank.m_entity2 = {l_crank.m_uuid, 2};
            cd_crank.m_distance = 20.0;

            auto &cd_rod = doc.add_constraint<ConstraintPointDistance>(UUID::random());
            cd_rod.m_group = sk_uu;
            cd_rod.m_wrkpl = xy;
            cd_rod.m_entity1 = {l_rod.m_uuid, 1};
            cd_rod.m_entity2 = {l_rod.m_uuid, 2};
            cd_rod.m_distance = 50.0;

            auto &c_ang = doc.add_constraint<ConstraintLinesAngle>(UUID::random());
            c_ang.m_group = sk_uu;
            c_ang.m_wrkpl = xy;
            c_ang.m_entity1 = l_ref.m_uuid;
            c_ang.m_entity2 = l_crank.m_uuid;
            c_ang.m_angle = 37.0;

            auto &c_slide = doc.add_constraint<ConstraintPointOnLine>(UUID::random());
            c_slide.m_group = sk_uu;
            c_slide.m_wrkpl = xy;
            c_slide.m_point = {l_rod.m_uuid, 2};
            c_slide.m_line = l_ref.m_uuid;
            c_slide.m_val = 0.8;

            System sys(doc, sk_uu);
            auto sr = sys.solve();
            sys.update_document();

            Slvs2SolveCertStats st = {};
            slvs2_solve_cert_get_stats(&st);
            Slvs2SolveCertResult last = {};
            slvs2_solve_cert_get_last_result(&last);

            const double th = 37.0 * M_PI / 180.0;
            const double exp_cx = 20.0 * std::cos(th);
            const double exp_cy = 20.0 * std::sin(th);
            const double exp_sx = exp_cx + std::sqrt(50.0 * 50.0 - exp_cy * exp_cy);

            std::cout << "  [20c Crank-Slider] result=" << (int)sr.result << " dof=" << sr.dof
                      << " crank=(" << l_crank.m_p2.x << ", " << l_crank.m_p2.y << ")"
                      << " slider=(" << l_rod.m_p2.x << ", " << l_rod.m_p2.y << ") exp_sx=" << exp_sx
                      << " | SLVS2=" << slvs2_solve_cert_status_name(last.status)
                      << " trig=" << last.used_trig << " res=" << last.max_abs_res
                      << " kappa=" << last.kappa_inf << " us=" << last.elapsed_us << "\n";

            check(sr.result == SolveResult::OKAY && sr.dof == 0
                          && std::abs(l_crank.m_p2.x - exp_cx) < 1e-6 && std::abs(l_crank.m_p2.y - exp_cy) < 1e-6
                          && std::abs(l_rod.m_p2.x - exp_sx) < 1e-6 && std::abs(l_rod.m_p2.y) < 1e-6,
                  "Test20c Dune 3D ConstraintLinesAngle crank-slider kinematics exact under STRICT=1");
            check(last.status == SLVS1_OK_KRAWCZYK && last.used_trig == 1u && last.dof == 0ULL
                          && st.ok_krawczyk >= 1ULL && st.ok_krawczyk_trig >= 1ULL
                          && st.rejected_residual == 0ULL && st.rejected_rank == 0ULL
                          && st.rejected_krawczyk == 0ULL && st.rejected_domain == 0ULL
                          && st.rejected_bad_wire == 0ULL && st.unsupported_op == 0ULL
                          && st.limit_exceeded == 0ULL
                          && std::isfinite(st.avg_us) && st.avg_us > 0.0
                          && (!strict_perf || st.avg_us < 200.0),
                  "Test20d Dune 3D angular crank-slider live-certified by verified x86-64 SLVS2 (ok_krawczyk="
                          + std::to_string(st.ok_krawczyk) + ", trig=1, rejected=0, avg="
                          + std::to_string(st.avg_us) + " us)");
        }

        /* 20e (P0-1 regression): Cyclic redundant ConstraintPointsCoincident (p1=p2, p2=p3, p1=p3)
         * in Dune 3D (where forceDofCheck=false) MUST fail closed SLVS1_ERR_RANK / DIDNT_CONVERGE! */
        slvs2_solve_cert_reset_stats();
        {
            Document doc;
            auto &ref = doc.get_reference_group();
            UUID xy = ref.get_workplane_xy_uuid();
            UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
            doc.get_group(sk_uu).m_name = "Sketch Cyclic Coincident P0-1";

            auto &l1 = doc.add_entity<EntityLine2D>(UUID::random());
            l1.m_group = sk_uu; l1.m_wrkpl = xy; l1.m_p1 = {1.0, 1.0}; l1.m_p2 = {5.0, 1.0};
            auto &l2 = doc.add_entity<EntityLine2D>(UUID::random());
            l2.m_group = sk_uu; l2.m_wrkpl = xy; l2.m_p1 = {1.0, 1.0}; l2.m_p2 = {1.0, 5.0};
            auto &l3 = doc.add_entity<EntityLine2D>(UUID::random());
            l3.m_group = sk_uu; l3.m_wrkpl = xy; l3.m_p1 = {1.0, 1.0}; l3.m_p2 = {4.0, 4.0};

            auto add_coinc = [&](EntityAndPoint a, EntityAndPoint b) {
                auto &c = doc.add_constraint<ConstraintPointsCoincident>(UUID::random());
                c.m_group = sk_uu;
                c.m_wrkpl = xy;
                c.m_entity1 = a;
                c.m_entity2 = b;
            };
            add_coinc({l1.m_uuid, 1}, {l2.m_uuid, 1});
            add_coinc({l2.m_uuid, 1}, {l3.m_uuid, 1});
            add_coinc({l1.m_uuid, 1}, {l3.m_uuid, 1}); /* redundant 3-cycle! */

            System::SolveResultWithDof sr_ns = {SolveResult::OKAY, -1};
            Slvs2SolveCertResult last_ns = {};
            {
                slvs2_solve_cert_set_strict_mode(0);
                System sys_ns(doc, sk_uu);
                sr_ns = sys_ns.solve();
                slvs2_solve_cert_get_last_result(&last_ns);
            }

            System::SolveResultWithDof sr_st = {SolveResult::OKAY, -1};
            Slvs2SolveCertResult last_st = {};
            {
                slvs2_solve_cert_set_strict_mode(1);
                System sys_st(doc, sk_uu);
                sr_st = sys_st.solve();
                slvs2_solve_cert_get_last_result(&last_st);
            }

            std::cout << "  [20e Cyclic P0-1] nonstrict=(" << (int)sr_ns.result << ", "
                      << slvs2_solve_cert_status_name(last_ns.status) << ") strict=("
                      << (int)sr_st.result << ", " << slvs2_solve_cert_status_name(last_st.status) << ")\n";
            check(sr_ns.result == SolveResult::OKAY && last_ns.status == SLVS1_ERR_RANK
                          && sr_st.result == SolveResult::DIDNT_CONVERGE && last_st.status == SLVS1_ERR_RANK,
                  "Test20e (P0-1) Dune 3D cyclic redundant coincident sketch caught SLVS1_ERR_RANK & DIDNT_CONVERGE under STRICT=1");
        }
        slvs2_solve_cert_set_strict_mode(-1);
    }

    write_step_manifest(out_dir);

    std::cout << "\n=== SUMMARY: " << g_passes << " / " << (g_passes + g_failures)
              << " PASS (fail=" << g_failures << ") ===\n";
    std::cout << "=== TOTAL LIVE VERIFIED x86-64 CALLS: " << SolidModelVerified::total_verified_x64_calls()
              << " ===\n";
    if (g_failures == 0) {
        std::cout << "ALL ZERO-OCCT DUNE 3D TESTS PASSED (0 failures)\n";
        return 0;
    }
    std::cerr << "FAILED WITH " << g_failures << " FAILURE(S)\n";
    return 1;
}
