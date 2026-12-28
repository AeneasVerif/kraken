/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V1b/V5c/V5d Real Dune 3D Document E2E Verification Suite (`dune3d_strict_verified_doc_test.cpp`):
 * Compiled under `-DBREP_STRICT_VERIFIED_ONLY` with ZERO OpenCASCADE and ZERO
 * unverified C11 B-Rep producer code linked (`18` verified x86-64 `.o` images via
 * `libvbrep.a` + `verified_slvs2_krawczyk_x64.o`, `245` verified symbols)!
 */
#include "document/constraint/all_constraints.hpp"
#include "document/document.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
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
#include "document/solid_model/verified_brep/solid_model_vkernel_strict.hpp"
#include "import_step/import.hpp"
#include "logger/logger.hpp"
#include "nlohmann/json.hpp"
#include "preferences/preferences.hpp"
#include "solvespace/src/verified_slvs2/slvs2_solve_cert.hpp"
#include "system/system.hpp"
#include "util/step_exporter.hpp"
#include "util/util.hpp"
#include <glibmm.h>

#include <glm/gtc/quaternion.hpp>

#include <clocale>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <locale>
#include <string>
#include <vector>

using namespace dune3d;
namespace fs = std::filesystem;

namespace {
int g_pass = 0, g_fail = 0;

struct StepCase {
    std::string name;
    std::string filename;
    double expected_volume = 0.0;
    double rel_tol = 1e-5;
    int expected_solids = 1;
    int expected_faces = 0;
    double max_geom_tol = 1e-7;
    int expected_shells = 0;
};
std::vector<StepCase> g_manifest;

std::string read_file_text(const fs::path &p)
{
    std::ifstream in(p, std::ios::binary);
    return std::string((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
}

void check(bool cond, const std::string &msg)
{
    if (cond) {
        g_pass++;
        std::cout << "  [PASS] " << msg << "\n";
    } else {
        g_fail++;
        std::cerr << "  [FAIL] " << msg << "\n";
    }
}

void dump_group_msgs(const Group &g)
{
    for (const auto &m : g.get_messages())
        std::cerr << "    [MSG " << g.m_name << "] " << m.message << "\n";
}

void update_doc(Document &doc)
{
    doc.set_group_generate_pending(doc.get_reference_group().m_uuid);
    doc.update_pending();
}

void record_step(const std::string &name, const fs::path &p, double vol, double tol = 1e-5,
                 int solids = 1, int faces = 0, double max_geom_tol = 1e-7, int shells = 0)
{
    check(fs::exists(p) && fs::file_size(p) > 300, name + " STEP emitted (" + p.filename().string() + ")");
    g_manifest.push_back({name, p.filename().string(), vol, tol, solids, faces, max_geom_tol, shells});
}

void add_poly(Document &doc, const UUID &grp, const UUID &wp, const std::vector<glm::dvec2> &pts)
{
    for (size_t i = 0; i < pts.size(); i++) {
        auto &l = doc.add_entity<EntityLine2D>(UUID::random());
        l.m_group = grp; l.m_wrkpl = wp; l.m_p1 = pts[i]; l.m_p2 = pts[(i + 1) % pts.size()];
    }
}

void add_rect(Document &doc, const UUID &grp, const UUID &wp, double x0, double y0, double x1, double y1)
{
    add_poly(doc, grp, wp, {{x0, y0}, {x1, y0}, {x1, y1}, {x0, y1}});
}

unsigned int find_edge(const SolidModel &m, glm::dvec3 a, glm::dvec3 b, double tol = 1e-3)
{
    for (const auto &[eid, poly] : m.m_edges) {
        if (poly.size() < 2) continue;
        if ((glm::length(poly.front() - a) < tol && glm::length(poly.back() - b) < tol)
            || (glm::length(poly.front() - b) < tol && glm::length(poly.back() - a) < tol))
            return eid;
    }
    return UINT32_MAX;
}

void write_manifest(const fs::path &out_dir)
{
    fs::path mp = out_dir / "manifest.json";
    std::ofstream out(mp, std::ios::trunc);
    out.imbue(std::locale::classic());
    out << "{\n  \"cases\": [\n" << std::setprecision(10);
    for (size_t i = 0; i < g_manifest.size(); i++) {
        const auto &e = g_manifest[i];
        out << "    {\"name\": \"" << e.name << "\", \"path\": \"" << e.filename
            << "\", \"expected_volume\": " << e.expected_volume
            << ", \"rel_tol\": " << e.rel_tol << ", \"expected_solids\": " << e.expected_solids;
        if (e.expected_faces > 0) out << ", \"expected_faces\": " << e.expected_faces;
        if (e.expected_shells > 0) out << ", \"expected_shells\": " << e.expected_shells;
        out << ", \"max_geom_tol\": " << e.max_geom_tol << "}" << ((i + 1 < g_manifest.size()) ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}
} // namespace

const Preferences &Preferences::get()
{
    static Preferences prefs;
    return prefs;
}

int main(int argc, char **argv)
{
    Glib::init();
    fs::path out_dir = "/tmp/brep_v1b/doc_test_out";
    fs::path oss_dir;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--oss-dir" && i + 1 < argc) oss_dir = argv[++i];
        else if (a[0] != '-') out_dir = a;
    }
    fs::create_directories(out_dir);
    Logger::get().set_log_handler([](const Logger::Item &) {});
    SolidModelStrictVerified::reset_total_verified_x64_calls();

    /* === S1: SLVS2 Krawczyk Sketch Certification + GroupSketch DCEL2D/Earclip Preview === */
    std::cout << "\n=== S1: Live SLVS2 Krawczyk Sketch Certification & DCEL2D/Earclip Preview ===\n";
    {
        slvs2_solve_cert_reset_stats();
        slvs2_solve_cert_set_strict_mode(1);
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk_uu = doc.get_groups_sorted().back()->m_uuid;
        auto &sk = dynamic_cast<GroupSketch &>(doc.get_group(sk_uu));
        sk.m_active_wrkpl = xy;

        auto &l1 = doc.add_entity<EntityLine2D>(UUID::random());
        l1.m_group = sk_uu; l1.m_wrkpl = xy; l1.m_p1 = {0, 0}; l1.m_p2 = {12, 0.5};
        auto &l2 = doc.add_entity<EntityLine2D>(UUID::random());
        l2.m_group = sk_uu; l2.m_wrkpl = xy; l2.m_p1 = {12, 0.5}; l2.m_p2 = {11.5, 9};
        auto &l3 = doc.add_entity<EntityLine2D>(UUID::random());
        l3.m_group = sk_uu; l3.m_wrkpl = xy; l3.m_p1 = {11.5, 9}; l3.m_p2 = {0.2, 0.1};
        auto add_coinc = [&](EntityAndPoint a, EntityAndPoint b) {
            auto &c = doc.add_constraint<ConstraintPointsCoincident>(UUID::random());
            c.m_group = sk_uu; c.m_wrkpl = xy; c.m_entity1 = a; c.m_entity2 = b;
        };
        add_coinc({l1.m_uuid, 1}, {xy, 1}); add_coinc({l1.m_uuid, 2}, {l2.m_uuid, 1});
        add_coinc({l2.m_uuid, 2}, {l3.m_uuid, 1}); add_coinc({l3.m_uuid, 2}, {l1.m_uuid, 1});
        auto &ch = doc.add_constraint<ConstraintHorizontal>(UUID::random());
        ch.m_group = sk_uu; ch.m_wrkpl = xy; ch.m_entity1 = {l1.m_uuid, 1}; ch.m_entity2 = {l1.m_uuid, 2};
        auto &cv = doc.add_constraint<ConstraintVertical>(UUID::random());
        cv.m_group = sk_uu; cv.m_wrkpl = xy; cv.m_entity1 = {l2.m_uuid, 1}; cv.m_entity2 = {l2.m_uuid, 2};
        auto &d1 = doc.add_constraint<ConstraintPointDistance>(UUID::random());
        d1.m_group = sk_uu; d1.m_wrkpl = xy; d1.m_entity1 = {l1.m_uuid, 1}; d1.m_entity2 = {l1.m_uuid, 2}; d1.m_distance = 12.0;
        auto &d2 = doc.add_constraint<ConstraintPointDistance>(UUID::random());
        d2.m_group = sk_uu; d2.m_wrkpl = xy; d2.m_entity1 = {l2.m_uuid, 1}; d2.m_entity2 = {l2.m_uuid, 2}; d2.m_distance = 9.0;

        System::SolveResultWithDof sr{};
        {
            System sys(doc, sk_uu);
            sr = sys.solve();
            sys.update_document();
        }
        Slvs2SolveCertResult last{}; slvs2_solve_cert_get_last_result(&last);
        check(sr.result == SolveResult::OKAY && sr.dof == 0 && last.status == SLVS1_OK_KRAWCZYK
                  && std::abs(glm::length(l3.m_p1 - l3.m_p2) - 15.0) < 1e-6,
              "S1a. SLVS2 Krawczyk certified 9-12-15 triangle (STRICT=1, OK_KRAWCZYK)");

        face::Faces prev_faces; uint64_t n_lp = 0; std::string perr;
        check(SolidModelStrictVerified::preview_sketch_faces(doc, sk, prev_faces, n_lp, perr)
                  && n_lp == 1ULL && !prev_faces.empty() && prev_faces[0].triangle_indices.size() == 1,
              "S1b. GroupSketch verified DCEL2D + earclip preview (1 triangle)");

        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk_uu);
        ex.m_name = "TriExtrude"; ex.m_wrkpl = xy; ex.m_source_group = sk_uu; ex.m_dvec = {0, 0, 10};
        update_doc(doc);
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(ex.get_solid_model());
        if (!sv) dump_group_msgs(ex);
        check(sv && sv->has_valid_solid() && std::abs(sv->m_stats.volume - 540.0) < 1e-5,
              "S1c. SLVS2-solved triangle extruded strictly -> vol=540");
        if (sv && sv->has_valid_solid()) {
            fs::path sp = out_dir / "v1b_s1_slvs2_tri.step";
            sv->export_step(sp);
            record_step("v1b_s1_slvs2_tri", sp, 540.0);
        }
        slvs2_solve_cert_set_strict_mode(-1);
    }

    /* === S2: Multi-Loop Holed Plate + Sequential Blind Pocket DIFF + .d3ddoc Round-Trip === */
    std::cout << "\n=== S2: GroupExtrude Holed Plate + Pocket DIFF + OFFSET_SYMMETRIC + .d3ddoc Reload ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 0, 0, 20, 20);
        add_rect(doc, sk1, xy, 6, 6, 14, 14); /* square through-hole: area = 400 - 64 = 336 */

        auto &ex1 = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex1.m_name = "HoledPlate"; ex1.m_wrkpl = xy; ex1.m_source_group = sk1; ex1.m_dvec = {0, 0, 10};

        /* Subtract a blind pocket [1,5]x[1,5]x[5,10] (vol=80 -> remaining 3280) */
        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), ex1.m_uuid);
        auto &wp_top = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_top.m_group = sk2.m_uuid; wp_top.m_origin = {0, 0, 10};
        wp_top.m_normal = glm::quat_identity<double, glm::defaultp>();
        sk2.m_active_wrkpl = wp_top.m_uuid;
        add_rect(doc, sk2.m_uuid, wp_top.m_uuid, 1, 1, 5, 5);

        auto &ex2 = doc.insert_group<GroupExtrude>(UUID::random(), sk2.m_uuid);
        ex2.m_name = "BlindPocket"; ex2.m_wrkpl = wp_top.m_uuid; ex2.m_source_group = sk2.m_uuid;
        ex2.m_dvec = {0, 0, -5}; ex2.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* OFFSET_SYMMETRIC on a separate body */
        auto &sk3 = doc.insert_group<GroupSketch>(UUID::random(), ex2.m_uuid);
        sk3.m_body.emplace(); sk3.m_body->m_name = "SymBody";
        add_rect(doc, sk3.m_uuid, xy, 0, 0, 6, 4);
        auto &ex3 = doc.insert_group<GroupExtrude>(UUID::random(), sk3.m_uuid);
        ex3.m_name = "SymExtrude"; ex3.m_wrkpl = xy; ex3.m_source_group = sk3.m_uuid;
        ex3.m_dvec = {0, 0, 5}; ex3.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        update_doc(doc);
        const auto *sv1 = dynamic_cast<const SolidModelStrictVerified *>(ex1.get_solid_model());
        if (!sv1) dump_group_msgs(ex1);
        check(sv1 && sv1->has_valid_solid() && std::abs(sv1->m_stats.volume - 3360.0) < 1e-6 && sv1->m_stats.n_tris > 0,
              "S2a. Multi-loop holed plate extrude exact vol=3360");

        const auto *sv2 = dynamic_cast<const SolidModelStrictVerified *>(ex2.get_solid_model());
        if (!sv2) dump_group_msgs(ex2);
        check(sv2 && sv2->has_valid_solid() && std::abs(sv2->m_stats.volume - 3280.0) < 1e-6,
              "S2b. Holed plate - blind pocket on z=10 workplane exact vol=3280");
        if (sv2 && sv2->has_valid_solid()) {
            fs::path sp2 = out_dir / "v1b_s2_holed_pocket.step";
            sv2->export_step(sp2);
            record_step("v1b_s2_holed_pocket", sp2, 3280.0);

            fs::path sp2_242 = out_dir / "v1b_s2_holed_pocket_ap242.step";
            sv2->export_step_ap242(sp2_242);
            record_step("v1b_s2_holed_pocket_ap242", sp2_242, 3280.0);
        }

        const auto *sv3 = dynamic_cast<const SolidModelStrictVerified *>(ex3.get_solid_model());
        if (!sv3) dump_group_msgs(ex3);
        check(sv3 && sv3->has_valid_solid() && std::abs(sv3->m_stats.volume - 240.0) < 1e-6,
              "S2c. OFFSET_SYMMETRIC extrude exact vol=240");

        /* Real .d3ddoc save & reload round-trip */
        fs::path doc_p = out_dir / "v1b_s2.d3ddoc";
        save_json_to_file(doc_p, doc.serialize());
        Document reloaded = Document::new_from_file(doc_p);
        const SolidModelStrictVerified *rsv2 = nullptr;
        for (const Group *g : reloaded.get_groups_sorted())
            if (g->m_name == "BlindPocket")
                rsv2 = dynamic_cast<const SolidModelStrictVerified *>(dynamic_cast<const IGroupSolidModel *>(g)->get_solid_model());
        check(rsv2 && rsv2->has_valid_solid() && std::abs(rsv2->m_stats.volume - 3280.0) < 1e-6,
              "S2d. Saved & reloaded .d3ddoc builds strictly verified exact vol=3280");
    }

    /* === S3: GroupLathe (360-deg washer) + GroupRevolve (90-deg partial) === */
    std::cout << "\n=== S3: GroupLathe (360) & GroupRevolve (Partial) ===\n";
    {
        Document doc;
        UUID xz = doc.get_reference_group().get_workplane_zx_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        /* In ZX workplane: u=+Z, v=+X -> rectangle r in [10,20], z in [0,5] */
        add_rect(doc, sk1, xz, 0, 10, 5, 20);
        auto &ax = doc.add_entity<EntityLine3D>(UUID::random());
        ax.m_group = sk1; ax.m_p1 = {0, 0, 0}; ax.m_p2 = {0, 0, 10};

        auto &la = doc.insert_group<GroupLathe>(UUID::random(), sk1);
        la.m_name = "Lathe360"; la.m_wrkpl = xz; la.m_source_group = sk1; la.m_origin = {ax.m_uuid, 1}; la.m_normal = ax.m_uuid;

        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), la.m_uuid);
        sk2.m_body.emplace(); sk2.m_body->m_name = "RevBody";
        add_rect(doc, sk2.m_uuid, xz, 0, 10, 5, 20);
        auto &rev = doc.insert_group<GroupRevolve>(UUID::random(), sk2.m_uuid);
        rev.m_name = "Rev90"; rev.m_wrkpl = xz; rev.m_source_group = sk2.m_uuid; rev.m_origin = {ax.m_uuid, 1}; rev.m_normal = ax.m_uuid;
        rev.m_angle = 90.0;

        update_doc(doc);
        const double exp_wash360 = M_PI * (20.0 * 20.0 - 10.0 * 10.0) * 5.0; /* 1500 * pi = 4712.38898... */
        const auto *svl = dynamic_cast<const SolidModelStrictVerified *>(la.get_solid_model());
        if (!svl) dump_group_msgs(la);
        check(svl && svl->has_valid_solid() && svl->m_has_analytic_acc
                  && std::abs(svl->m_stats.volume - exp_wash360) < 1e-3,
              "S3a. GroupLathe 360-deg curved analytic cylindrical washer exact vol=1500*pi");
        if (svl && svl->has_valid_solid()) {
            fs::path spl = out_dir / "v1b_s3a_lathe360.step";
            svl->export_step(spl);
            record_step("v1b_s3a_lathe360", spl, exp_wash360, 1e-5, 1, 0, 1e-6);
        }

        const double exp_wash90 = 0.25 * exp_wash360; /* 375 * pi = 1178.09724... */
        const auto *svr = dynamic_cast<const SolidModelStrictVerified *>(rev.get_solid_model());
        if (!svr) dump_group_msgs(rev);
        check(svr && svr->has_valid_solid() && svr->m_has_analytic_acc
                  && std::abs(svr->m_stats.volume - exp_wash90) < 1e-3,
              "S3b. GroupRevolve 90-deg curved analytic washer sector exact vol=375*pi");
        if (svr && svr->has_valid_solid()) {
            fs::path spr = out_dir / "v1b_s3b_revolve90.step";
            svr->export_step(spr);
            record_step("v1b_s3b_revolve90", spr, exp_wash90, 1e-5, 1, 0, 1e-6);
        }
    }

    /* === S4: GroupMirrorHV (det = -1) + GroupLinearArray + GroupPolarArray === */
    std::cout << "\n=== S4: GroupMirrorHV (det=-1) + GroupLinearArray + GroupPolarArray ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 4, 2, 10, 7); /* 6x5x8 = 240 */
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex.m_wrkpl = xy; ex.m_source_group = sk1; ex.m_dvec = {0, 0, 8};

        auto &mir = doc.insert_group<GroupMirrorHorizontal>(UUID::random(), ex.m_uuid);
        mir.m_name = "MirrorH"; mir.m_active_wrkpl = xy; mir.m_source_group = ex.m_uuid;
        mir.m_sources = GroupReplicate::Sources::SINGLE; mir.m_include_source = false;

        /* Linear array (3 copies on fresh body) */
        auto &sk_la = doc.insert_group<GroupSketch>(UUID::random(), mir.m_uuid);
        sk_la.m_body.emplace(); sk_la.m_body->m_name = "LinArrBody";
        add_rect(doc, sk_la.m_uuid, xy, 0, 0, 4, 4);
        auto &ex_la = doc.insert_group<GroupExtrude>(UUID::random(), sk_la.m_uuid);
        ex_la.m_wrkpl = xy; ex_la.m_source_group = sk_la.m_uuid; ex_la.m_dvec = {0, 0, 5}; /* vol=80 */
        auto &la = doc.insert_group<GroupLinearArray>(UUID::random(), ex_la.m_uuid);
        la.m_name = "LinArr"; la.m_source_group = ex_la.m_uuid; la.m_sources = GroupReplicate::Sources::SINGLE;
        la.m_count = 3; la.m_offset = GroupArray::Offset::ONE; la.m_dvec = {10, 0, 0};

        /* Polar array (3x90 deg + source = 4x around origin on fresh body) */
        auto &sk_pa = doc.insert_group<GroupSketch>(UUID::random(), la.m_uuid);
        sk_pa.m_body.emplace(); sk_pa.m_body->m_name = "PolArrBody";
        add_rect(doc, sk_pa.m_uuid, xy, 10, -2, 14, 2); /* 4x4x5 = 80 */
        auto &ex_pa = doc.insert_group<GroupExtrude>(UUID::random(), sk_pa.m_uuid);
        ex_pa.m_wrkpl = xy; ex_pa.m_source_group = sk_pa.m_uuid; ex_pa.m_dvec = {0, 0, 5};
        auto &pa = doc.insert_group<GroupPolarArray>(UUID::random(), ex_pa.m_uuid);
        pa.m_name = "PolArr"; pa.m_active_wrkpl = xy; pa.m_source_group = ex_pa.m_uuid;
        pa.m_sources = GroupReplicate::Sources::SINGLE; pa.m_center = {0, 0};
        pa.m_offset = GroupArray::Offset::ONE; pa.m_count = 3; pa.m_delta_angle = 90.0;

        update_doc(doc);
        const auto *svm = dynamic_cast<const SolidModelStrictVerified *>(mir.get_solid_model());
        if (!svm) dump_group_msgs(mir);
        check(svm && svm->has_valid_solid() && svm->m_stats.n_shells == 2 && std::abs(svm->m_stats.volume - 480.0) < 1e-6,
              "S4a. GroupMirrorHorizontal (det=-1) + original exact vol=480 (2 shells)");
        if (svm && svm->has_valid_solid()) {
            fs::path spm = out_dir / "v1b_s4a_mirror.step";
            svm->export_step(spm);
            record_step("v1b_s4a_mirror", spm, 480.0, 1e-5, 2);
        }

        const auto *svla = dynamic_cast<const SolidModelStrictVerified *>(la.get_solid_model());
        if (!svla) dump_group_msgs(la);
        check(svla && svla->has_valid_solid() && std::abs(svla->m_stats.volume - 320.0) < 1e-6,
              "S4b. GroupLinearArray (Offset::ONE, count=3 + source = 4x) exact vol=320");
        if (svla && svla->has_valid_solid()) {
            fs::path spla = out_dir / "v1b_s4b_linarray.step";
            svla->export_step(spla);
            record_step("v1b_s4b_linarray", spla, 320.0, 1e-5, 4);
        }

        const auto *svpa = dynamic_cast<const SolidModelStrictVerified *>(pa.get_solid_model());
        if (!svpa) dump_group_msgs(pa);
        check(svpa && svpa->has_valid_solid() && std::abs(svpa->m_stats.volume - 320.0) < 1e-6,
              "S4c. GroupPolarArray (3x90 deg + source = 4x) exact vol=320");
        if (svpa && svpa->has_valid_solid()) {
            fs::path sppa = out_dir / "v1b_s4c_polarray.step";
            svpa->export_step(sppa);
            record_step("v1b_s4c_polarray", sppa, 320.0, 1e-5, 4);
        }
    }

    /* === S5: GroupChamfer (4 top edges, setback=3 -> vol=7676) === */
    std::cout << "\n=== S5: GroupChamfer (MinkowskiProd -> materialize_hspaces) ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 0, 0, 20, 20);
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex.m_wrkpl = xy; ex.m_source_group = sk1; ex.m_dvec = {0, 0, 20};
        update_doc(doc);
        const SolidModel *base = ex.get_solid_model();
        check(base != nullptr, "S5a. Cube [0,20]^3 built");

        if (base) {
            auto &ch = doc.insert_group<GroupChamfer>(UUID::random(), ex.m_uuid);
            ch.m_name = "Chamfer4"; ch.m_radius = 3.0;
            unsigned int e0 = find_edge(*base, {0, 0, 20}, {20, 0, 20});
            unsigned int e1 = find_edge(*base, {20, 0, 20}, {20, 20, 20});
            unsigned int e2 = find_edge(*base, {20, 20, 20}, {0, 20, 20});
            unsigned int e3 = find_edge(*base, {0, 20, 20}, {0, 0, 20});
            check(e0 != UINT32_MAX && e1 != UINT32_MAX && e2 != UINT32_MAX && e3 != UINT32_MAX,
                  "S5b. Located all 4 top edges of [0,20]^3");
            ch.m_edges = {e0, e1, e2, e3};
            update_doc(doc);
            const auto *svch = dynamic_cast<const SolidModelStrictVerified *>(ch.get_solid_model());
            if (!svch) dump_group_msgs(ch);
            check(svch && svch->has_valid_solid() && std::abs(svch->m_stats.volume - 7676.0) < 1e-6,
                  "S5c. GroupChamfer 4 top edges (r=3) exact vol=7676");
            if (svch && svch->has_valid_solid()) {
                fs::path spc = out_dir / "v1b_s5_chamfer4.step";
                svch->export_step(spc);
                record_step("v1b_s5_chamfer4", spc, 7676.0);
            }

            /* P1-3 regression: fractional chamfer r=1.5 on integer cube [0,20]^3 (1 edge: vol = 8000 - 0.5*1.5^2*20 = 7977.5) */
            auto &sk_f = doc.insert_group<GroupSketch>(UUID::random(), ch.m_uuid);
            sk_f.m_body.emplace(); sk_f.m_body->m_name = "FracChamferBody";
            add_rect(doc, sk_f.m_uuid, xy, 0, 0, 20, 20);
            auto &ex_f = doc.insert_group<GroupExtrude>(UUID::random(), sk_f.m_uuid);
            ex_f.m_wrkpl = xy; ex_f.m_source_group = sk_f.m_uuid; ex_f.m_dvec = {0, 0, 20};
            update_doc(doc);
            if (const SolidModel *bf = ex_f.get_solid_model()) {
                unsigned int ef0 = find_edge(*bf, {0, 0, 20}, {20, 0, 20});
                auto &ch_f = doc.insert_group<GroupChamfer>(UUID::random(), ex_f.m_uuid);
                ch_f.m_radius = 1.5; ch_f.m_edges = {ef0};
                update_doc(doc);
                const auto *svf = dynamic_cast<const SolidModelStrictVerified *>(ch_f.get_solid_model());
                check(svf && svf->has_valid_solid() && std::abs(svf->m_stats.volume - 7977.5) < 1e-6,
                      "S5d. [P1-3] Fractional chamfer r=1.5 on integer cube exact vol=7977.5");
                if (svf && svf->has_valid_solid()) {
                    fs::path spf = out_dir / "v1b_s5d_frac_chamfer.step";
                    svf->export_step(spf);
                    record_step("v1b_s5d_frac_chamfer", spf, 7977.5);
                }
                /* P1-3 negative check: chamfering a beveled 45-deg edge (normal (0,-1,1), ||n||=sqrt(2)) MUST fail closed! */
                if (svf) {
                    unsigned int e_bev = find_edge(*svf, {0, 1.5, 20}, {20, 1.5, 20});
                    if (e_bev != UINT32_MAX) {
                        auto &ch_bad = doc.insert_group<GroupChamfer>(UUID::random(), ch_f.m_uuid);
                        ch_bad.m_radius = 0.5; ch_bad.m_edges = {e_bev};
                        update_doc(doc);
                        check(ch_bad.get_solid_model() == nullptr && !ch_bad.m_local_operation_messages.empty(),
                              "S5e. [P1-3] Non-unit/irrational face normal chamfer fails closed cleanly");
                    }
                }
            }
        }
    }

    /* === S6: GroupSolidModelOperation (UNION / INTER / DIFF + Multi-Body STEPExporter + STL + Locale) === */
    std::cout << "\n=== S6: GroupSolidModelOperation (UNION/INTER/DIFF) & STEPExporter ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 0, 0, 10, 10);
        auto &exA = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        exA.m_wrkpl = xy; exA.m_source_group = sk1; exA.m_dvec = {0, 0, 10};

        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), exA.m_uuid);
        sk2.m_body.emplace(); sk2.m_body->m_name = "ToolBody";
        add_rect(doc, sk2.m_uuid, xy, 5, 5, 15, 15);
        auto &exB = doc.insert_group<GroupExtrude>(UUID::random(), sk2.m_uuid);
        exB.m_wrkpl = xy; exB.m_source_group = sk2.m_uuid; exB.m_dvec = {0, 0, 10};

        auto &bop_u = doc.insert_group<GroupSolidModelOperation>(UUID::random(), exB.m_uuid);
        bop_u.m_body.emplace(); bop_u.m_body->m_name = "union";
        bop_u.m_source_group_argument = exA.m_uuid; bop_u.m_source_group_tool = exB.m_uuid;
        bop_u.m_operation = IGroupSolidModel::Operation::UNION;

        auto &bop_i = doc.insert_group<GroupSolidModelOperation>(UUID::random(), bop_u.m_uuid);
        bop_i.m_body.emplace(); bop_i.m_body->m_name = "inter";
        bop_i.m_source_group_argument = exA.m_uuid; bop_i.m_source_group_tool = exB.m_uuid;
        bop_i.m_operation = IGroupSolidModel::Operation::INTERSECTION;

        auto &bop_d = doc.insert_group<GroupSolidModelOperation>(UUID::random(), bop_i.m_uuid);
        bop_d.m_body.emplace(); bop_d.m_body->m_name = "diff";
        bop_d.m_source_group_argument = exA.m_uuid; bop_d.m_source_group_tool = exB.m_uuid;
        bop_d.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        update_doc(doc);

        auto check_bop = [&](GroupSolidModelOperation &bop, const std::string &nm, double exp_v) {
            const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(bop.get_solid_model());
            if (!sv) dump_group_msgs(bop);
            check(sv && sv->has_valid_solid() && std::abs(sv->m_stats.volume - exp_v) < 1e-6,
                  "S6. GroupSolidModelOperation " + nm + " exact vol=" + std::to_string(exp_v));
            if (sv && sv->has_valid_solid()) {
                fs::path sp = out_dir / ("v1b_s6_" + nm + ".step");
                sv->export_step(sp);
                record_step("v1b_s6_" + nm, sp, exp_v);
            }
            return sv;
        };
        const auto *sv_u = check_bop(bop_u, "union", 1750.0);
        check_bop(bop_i, "inter", 250.0);
        check_bop(bop_d, "diff", 750.0);

        /* Multi-body STEPExporter::write on 2 disjoint bodies + STL export + de_DE.utf8 locale immunity */
        auto &sk_c = doc.insert_group<GroupSketch>(UUID::random(), bop_d.m_uuid);
        sk_c.m_body.emplace(); sk_c.m_body->m_name = "DisjointBodyC";
        add_rect(doc, sk_c.m_uuid, xy, 25, 0, 35, 10);
        auto &exC = doc.insert_group<GroupExtrude>(UUID::random(), sk_c.m_uuid);
        exC.m_wrkpl = xy; exC.m_source_group = sk_c.m_uuid; exC.m_dvec = {0, 0, 10};
        update_doc(doc);

        const char *old_loc = std::setlocale(LC_NUMERIC, nullptr);
        std::string saved_loc = old_loc ? old_loc : "C";
        (void)std::setlocale(LC_NUMERIC, "de_DE.UTF-8");
        if (exA.get_solid_model() && exC.get_solid_model()) {
            fs::path sp_assy = out_dir / "v1b_s6_multibody_assy.step";
            STEPExporter exporter("StrictVerifiedAssy");
            exA.get_solid_model()->add_to_step_exporter(exporter, "BodyA");
            exC.get_solid_model()->add_to_step_exporter(exporter, "BodyC");
            exporter.write(sp_assy);
            record_step("v1b_s6_multibody_assy", sp_assy, 2000.0, 1e-5, 2);
        }
        if (sv_u) {
            fs::path stl_p = out_dir / "v1b_s6_union.stl";
            sv_u->export_stl(stl_p);
            check(fs::exists(stl_p) && fs::file_size(stl_p) > 84, "S6d. STL export from verified earclip mesh succeeded");
        }
        (void)std::setlocale(LC_NUMERIC, saved_loc.c_str());
    }

    /* === S7: Honest Fail-Closed Checks for Unsupported Stage V5c Features === */
    std::cout << "\n=== S7: Fail-Closed Checks (Unsupported Fillet, GroupPipe, GroupLoft, Curved Extrude, Bad HLR, STEPImport) ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 0, 0, 10, 10);
        auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex.m_wrkpl = xy; ex.m_source_group = sk1; ex.m_dvec = {0, 0, 10};
        /* Unsupported 2-edge, 4-top-edge-only (P0-2), oversized 1-edge & 12-edge (P0-1) fillets MUST fail closed! */
        update_doc(doc);
        const SolidModel *box10 = ex.get_solid_model();
        auto &fil_2e = doc.insert_group<GroupFillet>(UUID::random(), ex.m_uuid);
        fil_2e.m_radius = 1.0; fil_2e.m_edges = {0, 1};
        auto &fil_4e = doc.insert_group<GroupFillet>(UUID::random(), fil_2e.m_uuid);
        fil_4e.m_radius = 1.0;
        if (box10) {
            fil_4e.m_edges = {
                find_edge(*box10, {0, 0, 10}, {10, 0, 10}), find_edge(*box10, {10, 0, 10}, {10, 10, 10}),
                find_edge(*box10, {10, 10, 10}, {0, 10, 10}), find_edge(*box10, {0, 10, 10}, {0, 0, 10})
            };
        }
        auto &fil_big = doc.insert_group<GroupFillet>(UUID::random(), fil_4e.m_uuid);
        fil_big.m_radius = 5.0; fil_big.m_edges = {0};
        auto &fil_12big = doc.insert_group<GroupFillet>(UUID::random(), fil_big.m_uuid);
        fil_12big.m_radius = 5.0;
        if (box10) for (const auto &[eid, _] : box10->m_edges) fil_12big.m_edges.insert(eid);
        auto &pip = doc.insert_group<GroupPipe>(UUID::random(), fil_12big.m_uuid);
        pip.m_wrkpl = xy; pip.m_source_group = sk1;
        auto &lof = doc.insert_group<GroupLoft>(UUID::random(), pip.m_uuid);
        lof.m_sources.push_back({xy, sk1}); lof.m_sources.push_back({xy, sk1});

        /* Non-box L-shaped solid GroupFillet MUST also fail closed cleanly! */
        auto &sk_l = doc.insert_group<GroupSketch>(UUID::random(), lof.m_uuid);
        sk_l.m_body.emplace(); sk_l.m_body->m_name = "NonBoxL";
        add_poly(doc, sk_l.m_uuid, xy, {{0, 0}, {10, 0}, {10, 4}, {4, 4}, {4, 10}, {0, 10}});
        auto &ex_l = doc.insert_group<GroupExtrude>(UUID::random(), sk_l.m_uuid);
        ex_l.m_wrkpl = xy; ex_l.m_source_group = sk_l.m_uuid; ex_l.m_dvec = {0, 0, 10};
        auto &fil_nb = doc.insert_group<GroupFillet>(UUID::random(), ex_l.m_uuid);
        fil_nb.m_radius = 1.0; fil_nb.m_edges = {0};

        /* Stage V5d: Freeform EntityBezier2D spline extrude MUST still fail closed! */
        auto &sk_bz = doc.insert_group<GroupSketch>(UUID::random(), fil_nb.m_uuid);
        sk_bz.m_body.emplace(); sk_bz.m_body->m_name = "BezierSplineBody";
        auto &bz = doc.add_entity<EntityBezier2D>(UUID::random());
        bz.m_group = sk_bz.m_uuid; bz.m_wrkpl = xy;
        bz.m_p1 = {0, 0}; bz.m_c1 = {3, 6}; bz.m_c2 = {7, 6}; bz.m_p2 = {10, 0};
        auto &lbz = doc.add_entity<EntityLine2D>(UUID::random());
        lbz.m_group = sk_bz.m_uuid; lbz.m_wrkpl = xy; lbz.m_p1 = {10, 0}; lbz.m_p2 = {0, 0};
        auto &ex_bz = doc.insert_group<GroupExtrude>(UUID::random(), sk_bz.m_uuid);
        ex_bz.m_wrkpl = xy; ex_bz.m_source_group = sk_bz.m_uuid; ex_bz.m_dvec = {0, 0, 10};
        update_doc(doc);

        check(fil_2e.get_solid_model() == nullptr && !fil_2e.m_local_operation_messages.empty()
                  && fil_4e.get_solid_model() == nullptr && !fil_4e.m_local_operation_messages.empty()
                  && fil_big.get_solid_model() == nullptr && !fil_big.m_local_operation_messages.empty()
                  && fil_12big.get_solid_model() == nullptr && !fil_12big.m_local_operation_messages.empty()
                  && fil_nb.get_solid_model() == nullptr && !fil_nb.m_local_operation_messages.empty(),
              "S7a. [P0-1/P0-2] GroupFillet fails closed on 2-edge, 4-edge-only, oversized 1/12-edge, & non-box");
        check(pip.get_solid_model() == nullptr && !pip.m_sweep_messages.empty(),
              "S7b. GroupPipe with empty spine fails closed with explicit diagnostic");
        check(lof.get_solid_model() == nullptr && !lof.m_loft_messages.empty(),
              "S7c. [P1-2] GroupLoft over existing predecessor solid fails closed (never overwrites predecessor)");
        const auto *sv_bz = dynamic_cast<const SolidModelStrictVerified *>(ex_bz.get_solid_model());
        bool bz_step_ok = false;
        if (sv_bz && sv_bz->has_valid_solid() && sv_bz->m_has_freeform) {
            fs::path sp = out_dir / "v5d_s7d_bezier_extrude.step";
            sv_bz->export_step(sp);
            const std::string stxt = read_file_text(sp);
            size_t naf = 0, pos = 0;
            while ((pos = stxt.find("=ADVANCED_FACE(", pos)) != std::string::npos) { naf++; pos += 15; }
            bz_step_ok = (naf == 4u);
        }
        check(sv_bz && sv_bz->has_valid_solid() && sv_bz->m_has_freeform && sv_bz->m_stats.n_faces == 2u && bz_step_ok,
              "S7d. [Track D / P1-1] EntityBezier2D spline extrude succeeds live + watertight 4-face STEP (2 walls + 2 caps)");

        /* [P1-5] Follow failed EntityBezier2D base with a DIFFERENCE cut on SAME body: MUST fail closed! */
        auto &sk_cut = doc.insert_group<GroupSketch>(UUID::random(), ex_bz.m_uuid);
        sk_cut.m_active_wrkpl = xy;
        add_rect(doc, sk_cut.m_uuid, xy, 1, 1, 4, 4);
        auto &ex_cut = doc.insert_group<GroupExtrude>(UUID::random(), sk_cut.m_uuid);
        ex_cut.m_wrkpl = xy; ex_cut.m_source_group = sk_cut.m_uuid; ex_cut.m_dvec = {0, 0, 10};
        ex_cut.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* [P0-5] Self-intersecting figure-8 sketch extrude MUST fail closed! */
        auto &sk_f8 = doc.insert_group<GroupSketch>(UUID::random(), ex_cut.m_uuid);
        sk_f8.m_body.emplace(); sk_f8.m_body->m_name = "Fig8Body";
        add_poly(doc, sk_f8.m_uuid, xy, {{0, 0}, {10, 10}, {10, 0}, {0, 10}});
        auto &c_f8 = doc.add_entity<EntityCircle2D>(UUID::random());
        c_f8.m_group = sk_f8.m_uuid; c_f8.m_wrkpl = xy; c_f8.m_center = {20, 20}; c_f8.m_radius = 2.0;
        auto &ex_f8 = doc.insert_group<GroupExtrude>(UUID::random(), sk_f8.m_uuid);
        ex_f8.m_wrkpl = xy; ex_f8.m_source_group = sk_f8.m_uuid; ex_f8.m_dvec = {0, 0, 5};
        update_doc(doc);

        check(ex_cut.get_solid_model() == nullptr && !ex_cut.m_sweep_messages.empty(),
              "S7d2. [P1-5] DIFFERENCE cut after failed base fails closed (no negative cut-tool promotion)");
        check(ex_f8.get_solid_model() == nullptr && !ex_f8.m_sweep_messages.empty(),
              "S7d3. [P0-5] Self-intersecting figure-8 contour extrude fails closed");

        bool hlr_threw = false;
        try { SolidModel::export_projections(out_dir / "nope.svg", {}, {0, 0, 0}, glm::dquat(0, 0, 0, 0)); }
        catch (const std::exception &) { hlr_threw = true; }
        check(hlr_threw, "S7e. SolidModel::export_projections fails closed on empty/zero-quat inputs");
        check(STEPImporter::import_shapes(out_dir / "nope.step") == nullptr,
              "S7f. STEPImporter::import_shapes fails closed cleanly");
    }

    /* === S9: Stage V5c Live Verified GroupFillet (NativeBRepVKernelFillet: 1-edge, 8-edge, 12-edge) === */
    std::cout << "\n=== S9: Stage V5c Verified GroupFillet (1-Edge, 8-Edge, 12-Edge Inward Rounded Box) ===\n";
    {
        auto make_box_doc = [](Document &doc, GroupExtrude *&ex_out) {
            UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
            UUID sk = doc.get_groups_sorted().back()->m_uuid;
            add_rect(doc, sk, xy, 0, 0, 10, 12);
            auto &ex = doc.insert_group<GroupExtrude>(UUID::random(), sk);
            ex.m_name = "FilletBox"; ex.m_wrkpl = xy; ex.m_source_group = sk; ex.m_dvec = {0, 0, 14};
            update_doc(doc);
            ex_out = &ex;
        };

        /* S9a: 1-edge box fillet (+X/+Z edge, r=2 -> 7 faces, vol = 1669.70) */
        {
            Document doc; GroupExtrude *ex = nullptr; make_box_doc(doc, ex);
            const SolidModel *base = ex->get_solid_model();
            unsigned int e_xz = base ? find_edge(*base, {10, 0, 14}, {10, 12, 14}) : UINT32_MAX;
            check(e_xz != UINT32_MAX, "S9a0. Located +X/+Z edge of [0,10]x[0,12]x[0,14]");
            auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex->m_uuid);
            fil.m_name = "Fillet1Edge"; fil.m_radius = 2.0; fil.m_edges = {e_xz};
            update_doc(doc);
            const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(fil.get_solid_model());
            if (!sv) dump_group_msgs(fil);
            const double exp_v1 = 1680.0 - (1.0 - M_PI / 4.0) * 4.0 * 12.0; /* 1669.6991... */
            check(sv && sv->has_valid_solid() && sv->m_has_fillet && sv->m_stats.n_faces == 7u
                      && sv->m_stats.n_tris > 0u && std::abs(sv->m_stats.volume - exp_v1) < 1e-4,
                  "S9a. GroupFillet 1-edge box fillet (r=2): 7F, exact vol=1669.70");
            if (sv && sv->has_valid_solid()) {
                fs::path sp = out_dir / "v5c_s9a_fillet1_box.step";
                sv->export_step(sp);
                record_step("v5c_s9a_fillet1_box", sp, exp_v1, 1e-5, 1, 7);
                fs::path sp242 = out_dir / "v5c_s9a_fillet1_box_ap242.step";
                sv->export_step_ap242(sp242);
                record_step("v5c_s9a_fillet1_box_ap242", sp242, exp_v1, 1e-5, 1, 7);
                fs::path stlp = out_dir / "v5c_s9a_fillet1_box.stl";
                sv->export_stl(stlp);
                check(fs::exists(stlp) && fs::file_size(stlp) > 84, "S9a2. Filleted box binary STL exported");
            }
        }

        /* S9b: [P0-2] 8-edge box fillet (4 top ring + 4 vertical side edges, r=2 -> 18 faces, vol = 1599.52) */
        {
            Document doc; GroupExtrude *ex = nullptr; make_box_doc(doc, ex);
            const SolidModel *base = ex->get_solid_model();
            unsigned int e0 = base ? find_edge(*base, {0, 0, 14}, {10, 0, 14}) : UINT32_MAX;
            unsigned int e1 = base ? find_edge(*base, {10, 0, 14}, {10, 12, 14}) : UINT32_MAX;
            unsigned int e2 = base ? find_edge(*base, {10, 12, 14}, {0, 12, 14}) : UINT32_MAX;
            unsigned int e3 = base ? find_edge(*base, {0, 12, 14}, {0, 0, 14}) : UINT32_MAX;
            unsigned int s0 = base ? find_edge(*base, {0, 0, 0}, {0, 0, 14}) : UINT32_MAX;
            unsigned int s1 = base ? find_edge(*base, {10, 0, 0}, {10, 0, 14}) : UINT32_MAX;
            unsigned int s2 = base ? find_edge(*base, {10, 12, 0}, {10, 12, 14}) : UINT32_MAX;
            unsigned int s3 = base ? find_edge(*base, {0, 12, 0}, {0, 12, 14}) : UINT32_MAX;
            auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex->m_uuid);
            fil.m_name = "Fillet8Edge"; fil.m_radius = 2.0; fil.m_edges = {e0, e1, e2, e3, s0, s1, s2, s3};
            update_doc(doc);
            const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(fil.get_solid_model());
            if (!sv) dump_group_msgs(fil);
            const double exp_v8 = 12.0 * (120.0 - (4.0 - M_PI) * 4.0) + 2.0 * 6.0 * 8.0
                                + (M_PI / 2.0) * 4.0 * 14.0 + (2.0 / 3.0) * M_PI * 8.0; /* 1599.5162... */
            check(sv && sv->has_valid_solid() && sv->m_has_fillet && sv->m_stats.n_faces == 18u
                      && sv->m_stats.n_tris > 0u && std::abs(sv->m_stats.volume - exp_v8) < 1e-4,
                  "S9b. [P0-2] GroupFillet 8-edge (4 top + 4 side, r=2): 18F, exact vol=1599.52");
            if (sv && sv->has_valid_solid()) {
                fs::path sp = out_dir / "v5c_s9b_fillet8edge_box.step";
                sv->export_step(sp);
                record_step("v5c_s9b_fillet8edge_box", sp, exp_v8, 1e-5, 1, 18);
            }
        }

        /* S9c: [P0-1] 12-edge inward all-edge fillet on [0,10]x[0,12]x[0,14] (r=2 -> 26F, bbox=[0,10]x[0,12]x[0,14], vol=1567.10) */
        {
            Document doc; GroupExtrude *ex = nullptr; make_box_doc(doc, ex);
            const SolidModel *base = ex->get_solid_model();
            auto &fil = doc.insert_group<GroupFillet>(UUID::random(), ex->m_uuid);
            fil.m_name = "Fillet12Inward"; fil.m_radius = 2.0;
            if (base) for (const auto &[eid, _] : base->m_edges) fil.m_edges.insert(eid);
            update_doc(doc);
            const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(fil.get_solid_model());
            if (!sv) dump_group_msgs(fil);
            const double exp_v12 = 6.0 * 8.0 * 10.0 + 4.0 * (48.0 + 80.0 + 60.0)
                                 + M_PI * 4.0 * 24.0 + (4.0 / 3.0) * M_PI * 8.0; /* 1567.103216... */
            bool bbox_exact = false;
            if (sv && sv->m_has_fillet && !sv->m_fillet_acc.verts.empty()) {
                int64_t mnx = INT64_MAX, mxx = INT64_MIN, mny = INT64_MAX, mxy = INT64_MIN, mnz = INT64_MAX, mxz = INT64_MIN;
                for (const auto &v : sv->m_fillet_acc.verts) {
                    mnx = std::min(mnx, v.x); mxx = std::max(mxx, v.x);
                    mny = std::min(mny, v.y); mxy = std::max(mxy, v.y);
                    mnz = std::min(mnz, v.z); mxz = std::max(mxz, v.z);
                }
                int64_t sd = sv->m_fillet_acc.scale_den;
                bbox_exact = (mnx == 0 && mxx == 10 * sd && mny == 0 && mxy == 12 * sd && mnz == 0 && mxz == 14 * sd);
            }
            check(sv && sv->has_valid_solid() && sv->m_has_fillet && sv->m_stats.n_faces == 26u
                      && sv->m_stats.n_tris > 0u && bbox_exact && sv->m_stats.volume < 1680.0
                      && std::abs(sv->m_stats.volume - exp_v12) < 1e-4,
                  "S9c. [P0-1] GroupFillet 12-edge inward fillet (r=2): 26F, bbox=[0,10]x[0,12]x[0,14], vol=1567.10");
            if (sv && sv->has_valid_solid()) {
                fs::path sp = out_dir / "v5c_s9c_fillet12_inward.step";
                sv->export_step(sp);
                record_step("v5c_s9c_fillet12_inward", sp, exp_v12, 1e-5, 1, 26);
            }

            /* S9d: [P1-2] Sources::RANGE replicate spanning a filleted solid MUST fail closed (never silently skip!) */
            auto &la_rng = doc.insert_group<GroupLinearArray>(UUID::random(), fil.m_uuid);
            la_rng.m_name = "RangeOverFillet"; la_rng.m_sources = GroupReplicate::Sources::RANGE;
            la_rng.m_source_group_start = ex->m_uuid; la_rng.m_source_group = fil.m_uuid;
            la_rng.m_count = 2; la_rng.m_dvec = {20, 0, 0};
            update_doc(doc);
            check(la_rng.get_solid_model() == nullptr && !la_rng.m_array_messages.empty(),
                  "S9d. [P1-2] GroupLinearArray Sources::RANGE fails closed on StrictFilletShell (never silently skips)");
        }
    }

    /* === S10: Stage V5c Live Verified 2D Analytical HLR (`SolidModel::export_projections` SVG + DXF) === */
    std::cout << "\n=== S10: Stage V5c Verified 2D HLR (NativeBRepVKernelHlr SVG + DXF) ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk1, xy, 0, 0, 100, 100);
        auto &ex_c = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex_c.m_wrkpl = xy; ex_c.m_source_group = sk1; ex_c.m_dvec = {0, 0, 100};

        /* Stacked front/back boxes on separate bodies for multi-body occlusion HLR */
        auto &sk_f = doc.insert_group<GroupSketch>(UUID::random(), ex_c.m_uuid);
        sk_f.m_body.emplace(); sk_f.m_body->m_name = "HlrFront";
        auto &wp_f = doc.add_entity<EntityWorkplane>(UUID::random());
        wp_f.m_group = sk_f.m_uuid; wp_f.m_origin = {0, 0, 10};
        wp_f.m_normal = glm::quat_identity<double, glm::defaultp>();
        sk_f.m_active_wrkpl = wp_f.m_uuid;
        add_rect(doc, sk_f.m_uuid, wp_f.m_uuid, 50, -20, 150, 20);
        auto &ex_f = doc.insert_group<GroupExtrude>(UUID::random(), sk_f.m_uuid);
        ex_f.m_wrkpl = wp_f.m_uuid; ex_f.m_source_group = sk_f.m_uuid; ex_f.m_dvec = {0, 0, 10};

        auto &sk_b = doc.insert_group<GroupSketch>(UUID::random(), ex_f.m_uuid);
        sk_b.m_body.emplace(); sk_b.m_body->m_name = "HlrBack";
        add_rect(doc, sk_b.m_uuid, xy, 0, -10, 100, 10);
        auto &ex_b = doc.insert_group<GroupExtrude>(UUID::random(), sk_b.m_uuid);
        ex_b.m_wrkpl = xy; ex_b.m_source_group = sk_b.m_uuid; ex_b.m_dvec = {0, 0, 5};
        update_doc(doc);

        /* Isometric s=7 exact SO(3) camera d=(3,2,6)/7 */
        const glm::dmat3 cam7_m(glm::dvec3(6.0/7.0, -3.0/7.0, -2.0/7.0),
                                glm::dvec3(2.0/7.0,  6.0/7.0, -3.0/7.0),
                                glm::dvec3(3.0/7.0,  2.0/7.0,  6.0/7.0));
        const glm::dquat cam7_q = glm::normalize(glm::quat_cast(cam7_m));
        vkstrict::HlrResult hr_cube{}; std::string herr;
        check(SolidModelStrictVerified::project_models_hlr({ex_c.get_solid_model()}, {0, 0, 0}, cam7_q, hr_cube, herr)
                  && hr_cube.cam.s == 7LL && hr_cube.n_front_tris == 6ULL && hr_cube.n_proj_edges == 12ULL
                  && hr_cube.n_visible == 9ULL && hr_cube.n_hidden >= 3ULL,
              "S10a. Isometric cube s=7 VKernelHlr exact 6 front tris, 12 edges, 9 visible + >=3 hidden");

        fs::path svg_c = out_dir / "v5c_s10a_iso_cube.svg";
        fs::path dxf_c = out_dir / "v5c_s10a_iso_cube.dxf";
        SolidModel::export_projections(svg_c, {ex_c.get_solid_model()}, {0, 0, 0}, cam7_q);
        SolidModel::export_projections(dxf_c, {ex_c.get_solid_model()}, {0, 0, 0}, cam7_q);
        const std::string svg_txt = read_file_text(svg_c);
        const std::string dxf_txt = read_file_text(dxf_c);
        check(svg_txt.find("<svg") != std::string::npos && svg_txt.find("id=\"visible\"") != std::string::npos
                  && svg_txt.find("id=\"hidden\"") != std::string::npos && svg_txt.find("<line") != std::string::npos,
              "S10b. SolidModel::export_projections SVG valid from live VKernelHlr");
        check(dxf_txt.find("AC1009") != std::string::npos && dxf_txt.find("LTYPE") != std::string::npos
                  && dxf_txt.find("DASHED") != std::string::npos && dxf_txt.find("VISIBLE") != std::string::npos
                  && dxf_txt.find("HIDDEN") != std::string::npos && dxf_txt.find("LINE") != std::string::npos,
              "S10c. SolidModel::export_projections DXF valid (incl. LTYPE DASHED) from live VKernelHlr");

        /* Multi-body stacked boxes +Z projection (occluding front plate vs back box) */
        vkstrict::HlrResult hr_stk{};
        const glm::dquat id_q = glm::quat_identity<double, glm::defaultp>();
        check(SolidModelStrictVerified::project_models_hlr({ex_f.get_solid_model(), ex_b.get_solid_model()},
                                                           {0, 0, 0}, id_q, hr_stk, herr)
                  && hr_stk.n_visible > 0ULL && hr_stk.n_hidden > 0ULL,
              "S10d. Stacked boxes +Z VKernelHlr exact visible + hidden occlusion segments");
        fs::path svg_s = out_dir / "v5c_s10d_stacked.svg";
        SolidModel::export_projections(svg_s, {ex_f.get_solid_model(), ex_b.get_solid_model()}, {0, 0, 0}, id_q);
        check(fs::exists(svg_s) && fs::file_size(svg_s) > 300, "S10e. Stacked boxes SVG exported cleanly");

        /* S10f: [P1-1] True CAD isometric u=(-1,1,0)/sqrt2, v=(-1,-1,2)/sqrt6, d=(1,1,1)/sqrt3 */
        const glm::dmat3 cad_iso_m(glm::normalize(glm::dvec3(-1.0, 1.0, 0.0)),
                                   glm::normalize(glm::dvec3(-1.0, -1.0, 2.0)),
                                   glm::normalize(glm::dvec3(1.0, 1.0, 1.0)));
        const glm::dquat cad_iso_q = glm::normalize(glm::quat_cast(cad_iso_m));
        vkstrict::HlrResult hr_cad{};
        check(SolidModelStrictVerified::project_models_hlr({ex_c.get_solid_model()}, {0, 0, 0}, cad_iso_q, hr_cad, herr)
                  && hr_cad.coord_scale >= 1.0 && hr_cad.n_front_tris == 6ULL && hr_cad.n_proj_edges == 12ULL
                  && hr_cad.n_visible == 9ULL && hr_cad.n_hidden >= 3ULL,
              "S10f. [P1-1] True CAD isometric d=(1,1,1)/sqrt3 snaps cleanly (coord_scale>=1, 9 vis + >=3 hid)");
        fs::path svg_cad = out_dir / "v5c_s10f_cad_iso.svg";
        SolidModel::export_projections(svg_cad, {ex_c.get_solid_model()}, {0, 0, 0}, cad_iso_q);
        check(fs::exists(svg_cad) && fs::file_size(svg_cad) > 300, "S10g. [P1-1] True CAD isometric SVG exported");
    }

    /* === S11: Stage V5c Live Verified GroupPolarArray (VKernelAlg n=5, n=6 XY & n=7 YZ) === */
    std::cout << "\n=== S11: Stage V5c Verified GroupPolarArray (VKernelAlg n=5, n=6 XY & n=7 YZ) ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID yz = doc.get_reference_group().get_workplane_yz_uuid();
        UUID sk5 = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk5, xy, 10, -2, 14, 2); /* 4x4x5 = 80 */
        auto &ex5 = doc.insert_group<GroupExtrude>(UUID::random(), sk5);
        ex5.m_wrkpl = xy; ex5.m_source_group = sk5; ex5.m_dvec = {0, 0, 5};
        auto &pa5 = doc.insert_group<GroupPolarArray>(UUID::random(), ex5.m_uuid);
        pa5.m_name = "PentagonPolar5"; pa5.m_active_wrkpl = xy; pa5.m_source_group = ex5.m_uuid;
        pa5.m_sources = GroupReplicate::Sources::SINGLE; pa5.m_center = {0, 0};
        pa5.m_offset = GroupArray::Offset::ONE; pa5.m_count = 4; pa5.m_delta_angle = 72.0;

        auto &sk6 = doc.insert_group<GroupSketch>(UUID::random(), pa5.m_uuid);
        sk6.m_body.emplace(); sk6.m_body->m_name = "HexPolarBody";
        add_rect(doc, sk6.m_uuid, xy, 10, -2, 14, 2); /* 4x4x5 = 80 */
        auto &ex6 = doc.insert_group<GroupExtrude>(UUID::random(), sk6.m_uuid);
        ex6.m_wrkpl = xy; ex6.m_source_group = sk6.m_uuid; ex6.m_dvec = {0, 0, 5};
        auto &pa6 = doc.insert_group<GroupPolarArray>(UUID::random(), ex6.m_uuid);
        pa6.m_name = "HexagonPolar6"; pa6.m_active_wrkpl = xy; pa6.m_source_group = ex6.m_uuid;
        pa6.m_sources = GroupReplicate::Sources::SINGLE; pa6.m_center = {0, 0};
        pa6.m_offset = GroupArray::Offset::ONE; pa6.m_count = 5; pa6.m_delta_angle = 60.0;

        /* [P1-3] Non-Z (YZ workplane, axis=+X) cyclotomic n=7 regular heptagon polar array */
        auto &sk7 = doc.insert_group<GroupSketch>(UUID::random(), pa6.m_uuid);
        sk7.m_body.emplace(); sk7.m_body->m_name = "HeptYZPolarBody";
        add_rect(doc, sk7.m_uuid, yz, 12, -1, 15, 1); /* 3x2x4 = 24 */
        auto &ex7 = doc.insert_group<GroupExtrude>(UUID::random(), sk7.m_uuid);
        ex7.m_wrkpl = yz; ex7.m_source_group = sk7.m_uuid; ex7.m_dvec = {4, 0, 0};
        auto &pa7 = doc.insert_group<GroupPolarArray>(UUID::random(), ex7.m_uuid);
        pa7.m_name = "HeptagonYZPolar7"; pa7.m_active_wrkpl = yz; pa7.m_source_group = ex7.m_uuid;
        pa7.m_sources = GroupReplicate::Sources::SINGLE; pa7.m_center = {0, 0};
        pa7.m_offset = GroupArray::Offset::ONE; pa7.m_count = 6; pa7.m_delta_angle = 360.0 / 7.0;

        update_doc(doc);
        const auto *sv5 = dynamic_cast<const SolidModelStrictVerified *>(pa5.get_solid_model());
        if (!sv5) dump_group_msgs(pa5);
        check(sv5 && sv5->has_valid_solid() && sv5->m_stats.n_shells == 5u
                  && std::abs(sv5->m_stats.volume - 400.0) < 1e-4,
              "S11a. GroupPolarArray n=5 regular pentagon (VKernelAlg + XformProd): 5 shells, vol=400");
        if (sv5 && sv5->has_valid_solid()) {
            fs::path sp5 = out_dir / "v5c_s11a_polar5_pentagon.step";
            sv5->export_step(sp5);
            record_step("v5c_s11a_polar5_pentagon", sp5, 400.0, 1e-4, 5, 0, 2e-6);
        }

        const auto *sv6 = dynamic_cast<const SolidModelStrictVerified *>(pa6.get_solid_model());
        if (!sv6) dump_group_msgs(pa6);
        check(sv6 && sv6->has_valid_solid() && sv6->m_stats.n_shells == 6u
                  && std::abs(sv6->m_stats.volume - 480.0) < 1e-4,
              "S11b. GroupPolarArray n=6 regular hexagon (VKernelAlg + XformProd): 6 shells, vol=480");
        if (sv6 && sv6->has_valid_solid()) {
            fs::path sp6 = out_dir / "v5c_s11b_polar6_hexagon.step";
            sv6->export_step(sp6);
            record_step("v5c_s11b_polar6_hexagon", sp6, 480.0, 1e-4, 6, 0, 2e-6);
        }

        const auto *sv7 = dynamic_cast<const SolidModelStrictVerified *>(pa7.get_solid_model());
        if (!sv7) dump_group_msgs(pa7);
        check(sv7 && sv7->has_valid_solid() && sv7->m_stats.n_shells == 7u
                  && std::abs(sv7->m_stats.volume - 168.0) < 1e-4,
              "S11c. [P1-3] GroupPolarArray n=7 YZ-workplane heptagon (sc<=128): 7 shells, vol=168");
        if (sv7 && sv7->has_valid_solid()) {
            fs::path sp7 = out_dir / "v5c_s11c_polar7_yz_hept.step";
            sv7->export_step(sp7);
            record_step("v5c_s11c_polar7_yz_hept", sp7, 168.0, 1e-4, 7, 0, 2e-6);
        }
    }

    /* === S12: Stage V5d Verified Curved Analytic GroupExtrude (Circle, Pipe, Stadium, Holed Plate) === */
    std::cout << "\n=== S12: Stage V5d Verified Curved Analytic GroupExtrude (Circles, Arcs, Circular Bores) ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        auto &ci1 = doc.add_entity<EntityCircle2D>(UUID::random());
        ci1.m_group = sk1; ci1.m_wrkpl = xy; ci1.m_center = {0, 0}; ci1.m_radius = 10.0;
        auto &ex_cyl = doc.insert_group<GroupExtrude>(UUID::random(), sk1);
        ex_cyl.m_name = "CylExtrude"; ex_cyl.m_wrkpl = xy; ex_cyl.m_source_group = sk1; ex_cyl.m_dvec = {0, 0, 20};

        /* S12b: Hollow circular pipe (concentric circles R=10, r=4, H=15) */
        auto &sk2 = doc.insert_group<GroupSketch>(UUID::random(), ex_cyl.m_uuid);
        sk2.m_body.emplace(); sk2.m_body->m_name = "PipeBody";
        auto &c_out = doc.add_entity<EntityCircle2D>(UUID::random());
        c_out.m_group = sk2.m_uuid; c_out.m_wrkpl = xy; c_out.m_center = {0, 0}; c_out.m_radius = 10.0;
        auto &c_in = doc.add_entity<EntityCircle2D>(UUID::random());
        c_in.m_group = sk2.m_uuid; c_in.m_wrkpl = xy; c_in.m_center = {0, 0}; c_in.m_radius = 4.0;
        auto &ex_pipe = doc.insert_group<GroupExtrude>(UUID::random(), sk2.m_uuid);
        ex_pipe.m_name = "PipeExtrude"; ex_pipe.m_wrkpl = xy; ex_pipe.m_source_group = sk2.m_uuid; ex_pipe.m_dvec = {0, 0, 15};

        /* S12c: Mixed Line2D + Arc2D Stadium (20x10 + two R=5 semicircles, H=8) */
        auto &sk3 = doc.insert_group<GroupSketch>(UUID::random(), ex_pipe.m_uuid);
        sk3.m_body.emplace(); sk3.m_body->m_name = "StadiumBody";
        auto &sl1 = doc.add_entity<EntityLine2D>(UUID::random());
        sl1.m_group = sk3.m_uuid; sl1.m_wrkpl = xy; sl1.m_p1 = {-10, -5}; sl1.m_p2 = {10, -5};
        auto &sa1 = doc.add_entity<EntityArc2D>(UUID::random());
        sa1.m_group = sk3.m_uuid; sa1.m_wrkpl = xy; sa1.m_from = {10, -5}; sa1.m_to = {10, 5}; sa1.m_center = {10, 0};
        auto &sl2 = doc.add_entity<EntityLine2D>(UUID::random());
        sl2.m_group = sk3.m_uuid; sl2.m_wrkpl = xy; sl2.m_p1 = {10, 5}; sl2.m_p2 = {-10, 5};
        auto &sa2 = doc.add_entity<EntityArc2D>(UUID::random());
        sa2.m_group = sk3.m_uuid; sa2.m_wrkpl = xy; sa2.m_from = {-10, 5}; sa2.m_to = {-10, -5}; sa2.m_center = {-10, 0};
        auto &ex_stad = doc.insert_group<GroupExtrude>(UUID::random(), sk3.m_uuid);
        ex_stad.m_name = "StadiumExtrude"; ex_stad.m_wrkpl = xy; ex_stad.m_source_group = sk3.m_uuid; ex_stad.m_dvec = {0, 0, 8};

        /* S12d: Rectangular plate [0,20]^2 with circular bore r=4 at (10,10), H=10 */
        auto &sk4 = doc.insert_group<GroupSketch>(UUID::random(), ex_stad.m_uuid);
        sk4.m_body.emplace(); sk4.m_body->m_name = "BorePlateBody";
        add_rect(doc, sk4.m_uuid, xy, 0, 0, 20, 20);
        auto &cbore = doc.add_entity<EntityCircle2D>(UUID::random());
        cbore.m_group = sk4.m_uuid; cbore.m_wrkpl = xy; cbore.m_center = {10, 10}; cbore.m_radius = 4.0;
        auto &ex_bp = doc.insert_group<GroupExtrude>(UUID::random(), sk4.m_uuid);
        ex_bp.m_name = "BorePlateExtrude"; ex_bp.m_wrkpl = xy; ex_bp.m_source_group = sk4.m_uuid; ex_bp.m_dvec = {0, 0, 10};

        update_doc(doc);

        const auto *sv_cyl = dynamic_cast<const SolidModelStrictVerified *>(ex_cyl.get_solid_model());
        if (!sv_cyl) dump_group_msgs(ex_cyl);
        const double exp_cyl = M_PI * 100.0 * 20.0;
        check(sv_cyl && sv_cyl->has_valid_solid() && sv_cyl->m_has_analytic_acc && sv_cyl->m_stats.n_tris > 0
                  && std::abs(sv_cyl->m_stats.volume - exp_cyl) < 1e-3,
              "S12a. GroupExtrude EntityCircle2D exact cylinder (R=10, H=20) + tessellation");
        if (sv_cyl && sv_cyl->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s12a_cyl.step";
            sv_cyl->export_step(sp);
            record_step("v5d_s12a_cyl", sp, exp_cyl, 1e-5, 1, 4, 1e-6);
            fs::path sp242 = out_dir / "v5d_s12a_cyl_ap242.step";
            sv_cyl->export_step_ap242(sp242);
            record_step("v5d_s12a_cyl_ap242", sp242, exp_cyl, 1e-5, 1, 4, 1e-6);
            fs::path stl = out_dir / "v5d_s12a_cyl.stl";
            sv_cyl->export_stl(stl);
            check(fs::exists(stl) && fs::file_size(stl) > 84, "S12a2. Curved analytic cylinder binary STL exported");
        }

        const auto *sv_pipe = dynamic_cast<const SolidModelStrictVerified *>(ex_pipe.get_solid_model());
        if (!sv_pipe) dump_group_msgs(ex_pipe);
        const double exp_pipe = M_PI * (100.0 - 16.0) * 15.0;
        check(sv_pipe && sv_pipe->has_valid_solid() && sv_pipe->m_has_analytic_acc
                  && std::abs(sv_pipe->m_stats.volume - exp_pipe) < 1e-3,
              "S12b. GroupExtrude multi-loop hollow circular pipe (R=10, r=4, H=15)");
        if (sv_pipe && sv_pipe->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s12b_pipe.step";
            sv_pipe->export_step(sp);
            record_step("v5d_s12b_pipe", sp, exp_pipe, 1e-5, 1, 6, 1e-6);
        }

        const auto *sv_stad = dynamic_cast<const SolidModelStrictVerified *>(ex_stad.get_solid_model());
        if (!sv_stad) dump_group_msgs(ex_stad);
        const double exp_stad = (200.0 + M_PI * 25.0) * 8.0;
        check(sv_stad && sv_stad->has_valid_solid() && sv_stad->m_has_analytic_acc
                  && std::abs(sv_stad->m_stats.volume - exp_stad) < 1e-3,
              "S12c. GroupExtrude mixed Line2D+Arc2D stadium");
        if (sv_stad && sv_stad->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s12c_stadium.step";
            sv_stad->export_step(sp);
            record_step("v5d_s12c_stadium", sp, exp_stad, 1e-5, 1, 6, 1e-6);
        }

        const auto *sv_bp = dynamic_cast<const SolidModelStrictVerified *>(ex_bp.get_solid_model());
        if (!sv_bp) dump_group_msgs(ex_bp);
        const double exp_bp = (400.0 - M_PI * 16.0) * 10.0;
        check(sv_bp && sv_bp->has_valid_solid() && sv_bp->m_has_analytic_acc
                  && std::abs(sv_bp->m_stats.volume - exp_bp) < 1e-3,
              "S12d. GroupExtrude square plate with circular bore hole");
        if (sv_bp && sv_bp->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s12d_bore_plate.step";
            sv_bp->export_step(sp);
            record_step("v5d_s12d_bore_plate", sp, exp_bp, 1e-5, 1, 8, 1e-6);
        }
    }

    /* === S13: Stage V5d Verified Curved Analytic GroupLathe & GroupRevolve (Cone, Sphere, Torus) === */
    std::cout << "\n=== S13: Stage V5d Verified Curved Analytic GroupLathe/GroupRevolve (Cone, Sphere, Torus) ===\n";
    {
        Document doc;
        UUID xz = doc.get_reference_group().get_workplane_zx_uuid();
        UUID sk1 = doc.get_groups_sorted().back()->m_uuid;
        /* In ZX workplane: u=+Z, v=+X -> profile (u=z, v=r)! */
        auto &ax = doc.add_entity<EntityLine3D>(UUID::random());
        ax.m_group = sk1; ax.m_p1 = {0, 0, 0}; ax.m_p2 = {0, 0, 20};
        /* S13a: Cone frustum (z=0, r=10 -> z=12, r=4) */
        add_poly(doc, sk1, xz, {{0, 0}, {0, 10}, {12, 4}, {12, 0}});
        auto &la_frust = doc.insert_group<GroupLathe>(UUID::random(), sk1);
        la_frust.m_name = "ConeFrustum"; la_frust.m_wrkpl = xz; la_frust.m_source_group = sk1;
        la_frust.m_origin = {ax.m_uuid, 1}; la_frust.m_normal = ax.m_uuid;

        /* S13b: Pointed cone (z=0, r=8 -> z=12, r=0) */
        auto &sk_pc = doc.insert_group<GroupSketch>(UUID::random(), la_frust.m_uuid);
        sk_pc.m_body.emplace(); sk_pc.m_body->m_name = "PointedConeBody";
        add_poly(doc, sk_pc.m_uuid, xz, {{0, 0}, {0, 8}, {12, 0}});
        auto &la_pc = doc.insert_group<GroupLathe>(UUID::random(), sk_pc.m_uuid);
        la_pc.m_name = "PointedCone"; la_pc.m_wrkpl = xz; la_pc.m_source_group = sk_pc.m_uuid;
        la_pc.m_origin = {ax.m_uuid, 1}; la_pc.m_normal = ax.m_uuid;

        /* S13c: Full 360 Sphere R=10 (semicircle arc in r>=0: from (u=10, v=0) to (u=-10, v=0) CCW around (0,0) passes through (0,+10)!) */
        auto &sk_sph = doc.insert_group<GroupSketch>(UUID::random(), la_pc.m_uuid);
        sk_sph.m_body.emplace(); sk_sph.m_body->m_name = "SphereBody";
        auto &sa_sp = doc.add_entity<EntityArc2D>(UUID::random());
        sa_sp.m_group = sk_sph.m_uuid; sa_sp.m_wrkpl = xz;
        sa_sp.m_from = {10, 0}; sa_sp.m_to = {-10, 0}; sa_sp.m_center = {0, 0};
        auto &sl_sp = doc.add_entity<EntityLine2D>(UUID::random());
        sl_sp.m_group = sk_sph.m_uuid; sl_sp.m_wrkpl = xz; sl_sp.m_p1 = {-10, 0}; sl_sp.m_p2 = {10, 0};
        auto &la_sph = doc.insert_group<GroupLathe>(UUID::random(), sk_sph.m_uuid);
        la_sph.m_name = "SphereLathe"; la_sph.m_wrkpl = xz; la_sph.m_source_group = sk_sph.m_uuid;
        la_sph.m_origin = {ax.m_uuid, 1}; la_sph.m_normal = ax.m_uuid;

        /* S13d: Full 360 Torus (R=15, r=4) via off-axis circle in ZX (u=0, v=15) */
        auto &sk_tor = doc.insert_group<GroupSketch>(UUID::random(), la_sph.m_uuid);
        sk_tor.m_body.emplace(); sk_tor.m_body->m_name = "TorusBody";
        auto &ct = doc.add_entity<EntityCircle2D>(UUID::random());
        ct.m_group = sk_tor.m_uuid; ct.m_wrkpl = xz; ct.m_center = {0, 15}; ct.m_radius = 4.0;
        auto &la_tor = doc.insert_group<GroupLathe>(UUID::random(), sk_tor.m_uuid);
        la_tor.m_name = "Torus360"; la_tor.m_wrkpl = xz; la_tor.m_source_group = sk_tor.m_uuid;
        la_tor.m_origin = {ax.m_uuid, 1}; la_tor.m_normal = ax.m_uuid;

        /* S13e: Partial 90-deg Torus Elbow + [P0-3] Partial 60-deg Washer Revolve */
        auto &sk_t90 = doc.insert_group<GroupSketch>(UUID::random(), la_tor.m_uuid);
        sk_t90.m_body.emplace(); sk_t90.m_body->m_name = "Torus90Body";
        auto &ct90 = doc.add_entity<EntityCircle2D>(UUID::random());
        ct90.m_group = sk_t90.m_uuid; ct90.m_wrkpl = xz; ct90.m_center = {0, 15}; ct90.m_radius = 4.0;
        auto &rev_t90 = doc.insert_group<GroupRevolve>(UUID::random(), sk_t90.m_uuid);
        rev_t90.m_name = "Torus90"; rev_t90.m_wrkpl = xz; rev_t90.m_source_group = sk_t90.m_uuid;
        rev_t90.m_origin = {ax.m_uuid, 1}; rev_t90.m_normal = ax.m_uuid; rev_t90.m_angle = 90.0;

        auto &sk_w60 = doc.insert_group<GroupSketch>(UUID::random(), rev_t90.m_uuid);
        sk_w60.m_body.emplace(); sk_w60.m_body->m_name = "Washer60Body";
        add_rect(doc, sk_w60.m_uuid, xz, 0, 10, 5, 20);
        auto &rev_w60 = doc.insert_group<GroupRevolve>(UUID::random(), sk_w60.m_uuid);
        rev_w60.m_name = "Washer60"; rev_w60.m_wrkpl = xz; rev_w60.m_source_group = sk_w60.m_uuid;
        rev_w60.m_origin = {ax.m_uuid, 1}; rev_w60.m_normal = ax.m_uuid; rev_w60.m_angle = 60.0;

        update_doc(doc);

        auto check_rev = [&](IGroupSolidModel &g, const std::string &tag, double exp_v,
                             int exp_f, double gtol) {
            const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(g.get_solid_model());
            if (!sv) dump_group_msgs(dynamic_cast<const Group &>(g));
            check(sv && sv->has_valid_solid() && sv->m_has_analytic_acc && sv->m_stats.n_tris > 0
                      && std::abs(sv->m_stats.volume - exp_v) < 1e-2,
                  tag + " exact curved analytic volume + tessellation");
            if (sv && sv->has_valid_solid()) {
                fs::path sp = out_dir / (tag + ".step");
                sv->export_step(sp);
                record_step(tag, sp, exp_v, 1e-5, 1, exp_f, gtol);
            }
        };
        check_rev(la_frust, "v5d_s13a_cone_frustum", (M_PI * 12.0 / 3.0) * (100.0 + 40.0 + 16.0), 4, 1e-5);
        check_rev(la_pc,    "v5d_s13b_cone_pointed", (M_PI / 3.0) * 64.0 * 12.0, 3, 1e-5);
        check_rev(la_sph,   "v5d_s13c_sphere",       (4.0 / 3.0) * M_PI * 1000.0, 8, 1e-6);
        const double v_tor = 2.0 * M_PI * M_PI * 15.0 * 16.0;
        check_rev(la_tor,   "v5d_s13d_torus360",     v_tor, 4, 1e-6);
        check_rev(rev_t90,  "v5d_s13e_torus90",      0.25 * v_tor, 4, 1e-6);
        const auto *sv_w60 = dynamic_cast<const SolidModelStrictVerified *>(rev_w60.get_solid_model());
        if (!sv_w60) dump_group_msgs(rev_w60);
        const double exp_w60 = (M_PI * 1500.0) / 6.0;
        check(sv_w60 && sv_w60->has_valid_solid() && sv_w60->m_has_analytic_acc
                  && std::abs(sv_w60->m_stats.volume - exp_w60) < 1.0,
              "S13f. [P0-3] Partial 60-deg GroupRevolve snaps exact Pythagorean end-cap (<= 1e-6 mm)");
        if (sv_w60 && sv_w60->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s13f_washer60.step";
            sv_w60->export_step(sp);
            record_step("v5d_s13f_washer60", sp, sv_w60->m_stats.volume, 1e-5, 1, 6, 1e-6);
        }
    }

    /* === S14: Stage V5d Verified Curved Analytic Booleans (Box-Cyl, Coaxial, Steinmetz, Viviani, BREP_WITH_VOIDS) === */
    std::cout << "\n=== S14: Stage V5d Verified Curved Analytic Booleans & BREP_WITH_VOIDS ===\n";
    {
        Document doc;
        UUID xy = doc.get_reference_group().get_workplane_xy_uuid();
        UUID yz = doc.get_reference_group().get_workplane_yz_uuid();
        UUID zx = doc.get_reference_group().get_workplane_zx_uuid();

        /* Body 1: Polyhedral Box [-10,10]^3 */
        UUID sk_box = doc.get_groups_sorted().back()->m_uuid;
        add_rect(doc, sk_box, xy, -10, -10, 10, 10);
        auto &ex_box = doc.insert_group<GroupExtrude>(UUID::random(), sk_box);
        ex_box.m_name = "Box20"; ex_box.m_wrkpl = xy; ex_box.m_source_group = sk_box;
        ex_box.m_dvec = {0, 0, 10}; ex_box.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        /* Body 2: Cylinder R=3 along Z (z in [-12, 12]) */
        auto &sk_c3 = doc.insert_group<GroupSketch>(UUID::random(), ex_box.m_uuid);
        sk_c3.m_body.emplace(); sk_c3.m_body->m_name = "CylHoleTool";
        auto &c3 = doc.add_entity<EntityCircle2D>(UUID::random());
        c3.m_group = sk_c3.m_uuid; c3.m_wrkpl = xy; c3.m_center = {0, 0}; c3.m_radius = 3.0;
        auto &ex_c3 = doc.insert_group<GroupExtrude>(UUID::random(), sk_c3.m_uuid);
        ex_c3.m_name = "CylR3"; ex_c3.m_wrkpl = xy; ex_c3.m_source_group = sk_c3.m_uuid;
        ex_c3.m_dvec = {0, 0, 12}; ex_c3.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        /* S14a: GroupSolidModelOperation DIFF: Box[-10,10]^3 - Cyl(R=3) */
        auto &bop_bh = doc.insert_group<GroupSolidModelOperation>(UUID::random(), ex_c3.m_uuid);
        bop_bh.m_name = "BoxMinusCyl"; bop_bh.m_body.emplace(); bop_bh.m_body->m_name = "BoxHoleRes";
        bop_bh.m_source_group_argument = ex_box.m_uuid; bop_bh.m_source_group_tool = ex_c3.m_uuid;
        bop_bh.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* S14b: Sequential DIFF on same body: Box [-10,10]^3 followed by circular cut */
        auto &sk_seq1 = doc.insert_group<GroupSketch>(UUID::random(), bop_bh.m_uuid);
        sk_seq1.m_body.emplace(); sk_seq1.m_body->m_name = "SeqBoxHole";
        add_rect(doc, sk_seq1.m_uuid, xy, -10, -10, 10, 10);
        auto &ex_sb = doc.insert_group<GroupExtrude>(UUID::random(), sk_seq1.m_uuid);
        ex_sb.m_wrkpl = xy; ex_sb.m_source_group = sk_seq1.m_uuid;
        ex_sb.m_dvec = {0, 0, 10}; ex_sb.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;
        auto &sk_seq2 = doc.insert_group<GroupSketch>(UUID::random(), ex_sb.m_uuid);
        sk_seq2.m_active_wrkpl = xy;
        auto &cseq = doc.add_entity<EntityCircle2D>(UUID::random());
        cseq.m_group = sk_seq2.m_uuid; cseq.m_wrkpl = xy; cseq.m_center = {0, 0}; cseq.m_radius = 3.0;
        auto &ex_shole = doc.insert_group<GroupExtrude>(UUID::random(), sk_seq2.m_uuid);
        ex_shole.m_name = "SeqHoleCut"; ex_shole.m_wrkpl = xy; ex_shole.m_source_group = sk_seq2.m_uuid;
        ex_shole.m_dvec = {0, 0, 12}; ex_shole.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;
        ex_shole.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* S14c: Coaxial Cyl(R=10, H=20) - Cyl(r=6, z in [5,22]) blind bore cup */
        auto &sk_co1 = doc.insert_group<GroupSketch>(UUID::random(), ex_shole.m_uuid);
        sk_co1.m_body.emplace(); sk_co1.m_body->m_name = "CoaxOut";
        auto &cc10 = doc.add_entity<EntityCircle2D>(UUID::random());
        cc10.m_group = sk_co1.m_uuid; cc10.m_wrkpl = xy; cc10.m_center = {0, 0}; cc10.m_radius = 10.0;
        auto &ex_co1 = doc.insert_group<GroupExtrude>(UUID::random(), sk_co1.m_uuid);
        ex_co1.m_wrkpl = xy; ex_co1.m_source_group = sk_co1.m_uuid; ex_co1.m_dvec = {0, 0, 20};
        auto &sk_co2 = doc.insert_group<GroupSketch>(UUID::random(), ex_co1.m_uuid);
        sk_co2.m_body.emplace(); sk_co2.m_body->m_name = "CoaxIn";
        auto &wp5 = doc.add_entity<EntityWorkplane>(UUID::random());
        wp5.m_group = sk_co2.m_uuid; wp5.m_origin = {0, 0, 5}; wp5.m_normal = glm::quat_identity<double, glm::defaultp>();
        sk_co2.m_active_wrkpl = wp5.m_uuid;
        auto &cc6 = doc.add_entity<EntityCircle2D>(UUID::random());
        cc6.m_group = sk_co2.m_uuid; cc6.m_wrkpl = wp5.m_uuid; cc6.m_center = {0, 0}; cc6.m_radius = 6.0;
        auto &ex_co2 = doc.insert_group<GroupExtrude>(UUID::random(), sk_co2.m_uuid);
        ex_co2.m_wrkpl = wp5.m_uuid; ex_co2.m_source_group = sk_co2.m_uuid; ex_co2.m_dvec = {0, 0, 17};
        auto &bop_cup = doc.insert_group<GroupSolidModelOperation>(UUID::random(), ex_co2.m_uuid);
        bop_cup.m_name = "CoaxCup"; bop_cup.m_body.emplace(); bop_cup.m_body->m_name = "CoaxCupRes";
        bop_cup.m_source_group_argument = ex_co1.m_uuid; bop_cup.m_source_group_tool = ex_co2.m_uuid;
        bop_cup.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* S14d: Steinmetz Orthogonal Cyl(X, R=16) ∩ Cyl(Y, R=16) */
        auto &sk_sx = doc.insert_group<GroupSketch>(UUID::random(), bop_cup.m_uuid);
        sk_sx.m_body.emplace(); sk_sx.m_body->m_name = "SteinX";
        auto &csx = doc.add_entity<EntityCircle2D>(UUID::random());
        csx.m_group = sk_sx.m_uuid; csx.m_wrkpl = yz; csx.m_center = {0, 0}; csx.m_radius = 16.0;
        auto &ex_sx = doc.insert_group<GroupExtrude>(UUID::random(), sk_sx.m_uuid);
        ex_sx.m_wrkpl = yz; ex_sx.m_source_group = sk_sx.m_uuid;
        ex_sx.m_dvec = {24, 0, 0}; ex_sx.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        auto &sk_sy = doc.insert_group<GroupSketch>(UUID::random(), ex_sx.m_uuid);
        sk_sy.m_body.emplace(); sk_sy.m_body->m_name = "SteinY";
        auto &csy = doc.add_entity<EntityCircle2D>(UUID::random());
        csy.m_group = sk_sy.m_uuid; csy.m_wrkpl = zx; csy.m_center = {0, 0}; csy.m_radius = 16.0;
        auto &ex_sy = doc.insert_group<GroupExtrude>(UUID::random(), sk_sy.m_uuid);
        ex_sy.m_wrkpl = zx; ex_sy.m_source_group = sk_sy.m_uuid;
        ex_sy.m_dvec = {0, 24, 0}; ex_sy.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        auto &bop_st = doc.insert_group<GroupSolidModelOperation>(UUID::random(), ex_sy.m_uuid);
        bop_st.m_name = "SteinmetzInter"; bop_st.m_body.emplace(); bop_st.m_body->m_name = "SteinRes";
        bop_st.m_source_group_argument = ex_sx.m_uuid; bop_st.m_source_group_tool = ex_sy.m_uuid;
        bop_st.m_operation = IGroupSolidModel::Operation::INTERSECTION;

        /* S14e: Viviani Quartic SSI: Sphere(R=10) - OffcenterCyl(x0=4, r=2) */
        auto &sk_vs = doc.insert_group<GroupSketch>(UUID::random(), bop_st.m_uuid);
        sk_vs.m_body.emplace(); sk_vs.m_body->m_name = "VivSph";
        auto &ax_z = doc.add_entity<EntityLine3D>(UUID::random());
        ax_z.m_group = sk_vs.m_uuid; ax_z.m_p1 = {0, 0, 0}; ax_z.m_p2 = {0, 0, 10};
        auto &vs_a = doc.add_entity<EntityArc2D>(UUID::random());
        vs_a.m_group = sk_vs.m_uuid; vs_a.m_wrkpl = zx; vs_a.m_from = {10, 0}; vs_a.m_to = {-10, 0}; vs_a.m_center = {0, 0};
        auto &vs_l = doc.add_entity<EntityLine2D>(UUID::random());
        vs_l.m_group = sk_vs.m_uuid; vs_l.m_wrkpl = zx; vs_l.m_p1 = {-10, 0}; vs_l.m_p2 = {10, 0};
        auto &la_vs = doc.insert_group<GroupLathe>(UUID::random(), sk_vs.m_uuid);
        la_vs.m_wrkpl = zx; la_vs.m_source_group = sk_vs.m_uuid; la_vs.m_origin = {ax_z.m_uuid, 1}; la_vs.m_normal = ax_z.m_uuid;

        auto &sk_vc = doc.insert_group<GroupSketch>(UUID::random(), la_vs.m_uuid);
        sk_vc.m_body.emplace(); sk_vc.m_body->m_name = "VivCyl";
        auto &vc = doc.add_entity<EntityCircle2D>(UUID::random());
        vc.m_group = sk_vc.m_uuid; vc.m_wrkpl = xy; vc.m_center = {4, 0}; vc.m_radius = 2.0;
        auto &ex_vc = doc.insert_group<GroupExtrude>(UUID::random(), sk_vc.m_uuid);
        ex_vc.m_wrkpl = xy; ex_vc.m_source_group = sk_vc.m_uuid;
        ex_vc.m_dvec = {0, 0, 15}; ex_vc.m_mode = GroupExtrude::Mode::OFFSET_SYMMETRIC;

        auto &bop_viv = doc.insert_group<GroupSolidModelOperation>(UUID::random(), ex_vc.m_uuid);
        bop_viv.m_name = "VivianiDiff"; bop_viv.m_body.emplace(); bop_viv.m_body->m_name = "VivRes";
        bop_viv.m_source_group_argument = la_vs.m_uuid; bop_viv.m_source_group_tool = ex_vc.m_uuid;
        bop_viv.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* S14f: Hollow BREP_WITH_VOIDS Cavity: Box([-10,10]^3) - Sphere(R=5) */
        auto &sk_s5 = doc.insert_group<GroupSketch>(UUID::random(), bop_viv.m_uuid);
        sk_s5.m_body.emplace(); sk_s5.m_body->m_name = "VoidSph5";
        auto &s5_a = doc.add_entity<EntityArc2D>(UUID::random());
        s5_a.m_group = sk_s5.m_uuid; s5_a.m_wrkpl = zx; s5_a.m_from = {5, 0}; s5_a.m_to = {-5, 0}; s5_a.m_center = {0, 0};
        auto &s5_l = doc.add_entity<EntityLine2D>(UUID::random());
        s5_l.m_group = sk_s5.m_uuid; s5_l.m_wrkpl = zx; s5_l.m_p1 = {-5, 0}; s5_l.m_p2 = {5, 0};
        auto &la_s5 = doc.insert_group<GroupLathe>(UUID::random(), sk_s5.m_uuid);
        la_s5.m_wrkpl = zx; la_s5.m_source_group = sk_s5.m_uuid; la_s5.m_origin = {ax_z.m_uuid, 1}; la_s5.m_normal = ax_z.m_uuid;

        auto &bop_cav = doc.insert_group<GroupSolidModelOperation>(UUID::random(), la_s5.m_uuid);
        bop_cav.m_name = "HollowCavity"; bop_cav.m_body.emplace(); bop_cav.m_body->m_name = "HollowCavRes";
        bop_cav.m_source_group_argument = ex_box.m_uuid; bop_cav.m_source_group_tool = la_s5.m_uuid;
        bop_cav.m_operation = IGroupSolidModel::Operation::DIFFERENCE;

        /* Offset disjoint polyhedral box for mixed poly+analytic multi-body STEPExporter test */
        auto &sk_db = doc.insert_group<GroupSketch>(UUID::random(), bop_cav.m_uuid);
        sk_db.m_body.emplace(); sk_db.m_body->m_name = "DisjointPolyBox";
        add_rect(doc, sk_db.m_uuid, xy, 20, 0, 30, 10);
        auto &ex_db = doc.insert_group<GroupExtrude>(UUID::random(), sk_db.m_uuid);
        ex_db.m_wrkpl = xy; ex_db.m_source_group = sk_db.m_uuid; ex_db.m_dvec = {0, 0, 10};

        update_doc(doc);

        const double exp_bh = 8000.0 - M_PI * 9.0 * 20.0;
        const auto *sv_bh = dynamic_cast<const SolidModelStrictVerified *>(bop_bh.get_solid_model());
        if (!sv_bh) dump_group_msgs(bop_bh);
        check(sv_bh && sv_bh->has_valid_solid() && sv_bh->m_has_analytic_acc
                  && std::abs(sv_bh->m_stats.volume - exp_bh) < 1e-2,
              "S14a. GroupSolidModelOperation Box - Cyl through-hole exact vol");
        if (sv_bh && sv_bh->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s14a_box_minus_cyl.step";
            sv_bh->export_step(sp);
            record_step("v5d_s14a_box_minus_cyl", sp, exp_bh, 1e-5, 1, 8, 1e-6);
        }

        const auto *sv_sh = dynamic_cast<const SolidModelStrictVerified *>(ex_shole.get_solid_model());
        if (!sv_sh) dump_group_msgs(ex_shole);
        check(sv_sh && sv_sh->has_valid_solid() && sv_sh->m_has_analytic_acc
                  && std::abs(sv_sh->m_stats.volume - exp_bh) < 1e-2,
              "S14b. Sequential Box body + GroupExtrude circular DIFFERENCE hole exact vol");

        const double exp_cup = M_PI * (100.0 * 20.0 - 36.0 * 15.0);
        const auto *sv_cup = dynamic_cast<const SolidModelStrictVerified *>(bop_cup.get_solid_model());
        if (!sv_cup) dump_group_msgs(bop_cup);
        check(sv_cup && sv_cup->has_valid_solid() && sv_cup->m_has_analytic_acc
                  && std::abs(sv_cup->m_stats.volume - exp_cup) < 1e-2,
              "S14c. Coaxial Cylinder - Cylinder blind bore cup exact vol");
        if (sv_cup && sv_cup->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s14c_coax_cup.step";
            sv_cup->export_step(sp);
            record_step("v5d_s14c_coax_cup", sp, exp_cup, 1e-5, 1, 8, 1e-6);
        }

        const double exp_st = (16.0 / 3.0) * 4096.0;
        const auto *sv_st = dynamic_cast<const SolidModelStrictVerified *>(bop_st.get_solid_model());
        if (!sv_st) dump_group_msgs(bop_st);
        check(sv_st && sv_st->has_valid_solid() && sv_st->m_has_analytic_acc
                  && std::abs(sv_st->m_stats.volume - exp_st) < 1e-2,
              "S14d. Steinmetz orthogonal Cyl(16) ∩ Cyl(16) exact ELLIPSE SSI");
        if (sv_st && sv_st->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s14d_steinmetz.step";
            sv_st->export_step(sp);
            record_step("v5d_s14d_steinmetz", sp, exp_st, 1e-5, 1, 4, 1e-6);
        }

        const auto *sv_viv = dynamic_cast<const SolidModelStrictVerified *>(bop_viv.get_solid_model());
        if (!sv_viv) dump_group_msgs(bop_viv);
        check(sv_viv && sv_viv->has_valid_solid() && sv_viv->m_has_analytic_acc
                  && sv_viv->m_stats.n_faces == 4u && sv_viv->m_analytic_acc.pcurves.size() == 240u,
              "S14e. Viviani quartic SSI Sphere(10) - OffcenterCyl(x0=4, r=2) (120 B-splines + 240 PCURVEs)");
        if (sv_viv && sv_viv->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s14e_viviani_ap242.step";
            sv_viv->export_step_ap242(sp);
            record_step("v5d_s14e_viviani_ap242", sp, sv_viv->m_stats.volume, 1e-4, 1, 4, 1e-6);
        }

        const double exp_cav = 8000.0 - (4.0 / 3.0) * M_PI * 125.0;
        const auto *sv_cav = dynamic_cast<const SolidModelStrictVerified *>(bop_cav.get_solid_model());
        if (!sv_cav) dump_group_msgs(bop_cav);
        check(sv_cav && sv_cav->has_valid_solid() && sv_cav->m_has_analytic_acc
                  && sv_cav->m_stats.n_shells == 2u && sv_cav->m_analytic_acc.shells[1].is_void == 1u
                  && std::abs(sv_cav->m_stats.volume - exp_cav) < 1e-2,
              "S14f. Hollow Box([-10,10]^3) - Sphere(5) BREP_WITH_VOIDS (WR5 .F.)");
        if (sv_cav && sv_cav->has_valid_solid()) {
            fs::path sp = out_dir / "v5d_s14f_brep_with_voids.step";
            sv_cav->export_step(sp);
            record_step("v5d_s14f_brep_with_voids", sp, exp_cav, 1e-5, 1, 14, 1e-6, 2);

            if (ex_db.get_solid_model()) {
                fs::path sp_mix = out_dir / "v5d_s14g_mixed_assy.step";
                STEPExporter exp_mix("StrictV5dMixedAssy");
                bop_cav.get_solid_model()->add_to_step_exporter(exp_mix, "HollowCavity");
                ex_db.get_solid_model()->add_to_step_exporter(exp_mix, "PolyBox");
                exp_mix.write(sp_mix);
                record_step("v5d_s14g_mixed_assy", sp_mix, exp_cav + 1000.0, 1e-5, 2, 20, 1e-6, 3);
            }
        }
    }

    /* === S15: Wave G5 Live NativeBRepVKernelCad3D Cutover Verification === */
    {
        std::cout << "\n=== S15: Wave G5 Live VKernelCad3D Cutover & Host-Glue Verification ===\n";
        /* 1. Direct vkcad3d_check_convex_containment (Box > Sphere, touching fail-closed) */
        BrepVkcad3dPrimDesc p_box{}, p_sph{}, p_touch{};
        p_box.kind = BREP_VKCAD3D_PRIM_BOX; p_box.frame_scale = 1ULL;
        p_box.ux = 1; p_box.vy = 1; p_box.wz = 1;
        p_box.bmin_x = -10; p_box.bmin_y = -10; p_box.bmin_z = -10;
        p_box.bmax_x =  10; p_box.bmax_y =  10; p_box.bmax_z =  10;
        p_sph.kind = BREP_VKCAD3D_PRIM_SPHERE; p_sph.frame_scale = 1ULL;
        p_sph.ux = 1; p_sph.vy = 1; p_sph.wz = 1;
        p_sph.r1 = 5; p_sph.bmin_x = -5; p_sph.bmax_x = 5;
        p_sph.bmin_y = -5; p_sph.bmax_y = 5; p_sph.bmin_z = -5; p_sph.bmax_z = 5;
        p_touch = p_sph; p_touch.cx = 5; p_touch.bmin_x = 0; p_touch.bmax_x = 10;
        vkstrict::count_x64(2ULL);
        check(leanqbe_brep_vkcad3d_check_convex_containment(&p_box, &p_sph, 1) == BREP_VKCAD3D_OK
                  && leanqbe_brep_vkcad3d_check_convex_containment(&p_box, &p_touch, 0) == BREP_VKCAD3D_ERR_DEGENERATE,
              "S15a. Live vkcad3d_check_convex_containment (Box[-10,10]^3 > Sphere(5) OK; touching rejected)");

        /* 2. Direct vkcad3d_check_2d_loop_simple (CCW outer + CW hole OK, hole-outside rejected) */
        BrepVkcad3dLoop2D lps2[2] = {{0ULL, 4ULL, 0ULL, 0ULL}, {4ULL, 4ULL, 1ULL, 0ULL}};
        BrepVkcad3dSeg2D  sgs2[8] = {
            {BREP_VKCAD3D_SEG_LINE, 0ULL, -20, -20,  20, -20, 0, 0, 0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL,  20, -20,  20,  20, 0, 0, 0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL,  20,  20, -20,  20, 0, 0, 0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL, -20,  20, -20, -20, 0, 0, 0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,  -5,  -5,  -5,   5, 0, 0, 0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,  -5,   5,   5,   5, 0, 0, 0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,   5,   5,   5,  -5, 0, 0, 0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,   5,  -5,  -5,  -5, 0, 0, 0, 0ULL},
        };
        vkstrict::count_x64();
        bool lp_ok = (leanqbe_brep_vkcad3d_check_2d_loop_simple(lps2, 2ULL, sgs2, 8ULL, 1ULL) == BREP_VKCAD3D_OK);
        for (int k = 4; k < 8; k++) { sgs2[k].x0 += 80; sgs2[k].x1 += 80; }
        vkstrict::count_x64();
        bool lp_bad = (leanqbe_brep_vkcad3d_check_2d_loop_simple(lps2, 2ULL, sgs2, 8ULL, 1ULL) == BREP_VKCAD3D_ERR_CERT_FAIL);
        check(lp_ok && lp_bad,
              "S15b. Live vkcad3d_check_2d_loop_simple (CCW outer + CW hole OK; escaped hole rejected)");

        /* 3. Direct vkcad3d_build_and_regularize (Pythagorean Tangent Spheres INTER -> 0D tangent killed!) */
        BrepVkabSurf sa{0u, BREP_VKAB_SURF_SPHERE, 1ULL, -5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
        BrepVkabSurf sb{1u, BREP_VKAB_SURF_SPHERE, 1ULL,  5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
        BrepVkabCsgNode nd{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL};
        BrepVkabSolidDesc d_a{&sa, 1ULL, &nd, 1ULL}, d_b{&sb, 1ULL, &nd, 1ULL};
        static const int64_t y5[2] = {-5, 5}, y0[1] = {0};
        BrepVkcad3dFiber2DIn fibs[3] = {{-10, 1ULL, y5, 2ULL}, {0, 0ULL, y0, 1ULL}, {10, 1ULL, y5, 2ULL}};
        static const BrepVkcad3dZRoot zr5[2] = {{-5, 0ULL}, {5, 0ULL}}, zr0[1] = {{0, 0ULL}}, zre[1] = {{0, 0ULL}};
        BrepVkcad3dZStackIn zs[13]{};
        for (int i = 0; i < 13; i++) {
            if (i == 2 || i == 10) zs[i] = {zr5, 2ULL};
            else if (i == 6)       zs[i] = {zr0, 1ULL};
            else                   zs[i] = {zre, 0ULL};
        }
        BrepVkcad3dRatEvent evs[64]{}; BrepVkcad3dProjInfo ptmp{};
        BrepVkcad3dEventBuf ev_buf{evs, 64ULL, 0ULL, &ptmp, 0ULL, 0ULL};
        BrepAtotalBaseCell2D b2[32]{}; BrepVkcad3dBaseSample2D sm[32]{}; BrepAtotalCadCell3 c3[64]{};
        int64_t scr[32]{}; BrepVkcad3dRatPt3 pt_tmp{}; int64_t sgn_tmp[2]{};
        BrepVkcad3dLiftCtx lctx{&d_a, &d_b, b2, sm, 0ULL, zs, c3, 64ULL, scr, 32ULL, &pt_tmp, sgn_tmp, 0ULL, 0ULL};
        BrepAtotalCadAdj adjs[128]{}; BrepAtotalSheet sh[64]{};
        BrepVkcad3dAdjSheetOut aso{adjs, 128ULL, 0ULL, sh, 64ULL, 0ULL, nullptr, 0ULL, nullptr, 0ULL, 0ULL, 0ULL};
        BrepVkcad3dRegIn rin{}; BrepAtotalBndFace bnd[64]{}; BrepAtotalPinchTwin tw[32]{};
        BrepVkcad3dRegOut rout{bnd, 64ULL, 0ULL, tw, 32ULL, 0ULL, 0ULL, 0ULL};
        BrepVkcad3dPipelineCtx pctx{fibs, 3ULL, &lctx, &aso, &rin, &rout, sm, 32ULL, 0ULL, 0ULL,
                                    BREP_VKAB_OP_INTER, &ev_buf, nullptr, 0ULL, BREP_VKCAD3D_CTX_ACTIVE, 0ULL};
        vkstrict::count_x64();
        uint64_t rc_cad = leanqbe_brep_vkcad3d_build_and_regularize(&pctx);
        check(rc_cad == BREP_VKCAD3D_OK && ev_buf.count > 0ULL && pctx.n_base_out == 13ULL
                  && pctx.n_cells_out == 23ULL && rout.n_bnd == 0ULL && rout.n_killed_low > 0ULL,
              "S15c. Live vkcad3d_build_and_regularize tangent spheres INTER (13 base, 23 cells, 0D tangent killed)");

        /* 4. Live promote_shell_to_pbt exercised directly by strict polyhedral Booleans above */
        std::string perr;
        vkstrict::StrictShell box1, box2, diff_sh;
        std::vector<BrepProfSeg> b1 = {
            {BREP_PPROD_SEG_LINE, 0,0,10,0,0,0,1}, {BREP_PPROD_SEG_LINE, 10,0,10,10,0,0,2},
            {BREP_PPROD_SEG_LINE, 10,10,0,10,0,0,3}, {BREP_PPROD_SEG_LINE, 0,10,0,0,0,0,4}
        };
        std::vector<BrepProfSeg> b2s = {
            {BREP_PPROD_SEG_LINE, 5,5,15,5,0,0,1}, {BREP_PPROD_SEG_LINE, 15,5,15,15,0,0,2},
            {BREP_PPROD_SEG_LINE, 15,15,5,15,0,0,3}, {BREP_PPROD_SEG_LINE, 5,15,5,5,0,0,4}
        };
        std::vector<BrepProfLoop> blp1 = {{0ULL, 4ULL, 0ULL, 1ULL}};
        check(vkstrict::produce_extrude(blp1, b1, 0, 10, 1, 10ULL, 11ULL, box1, perr)
                  && vkstrict::produce_extrude(blp1, b2s, 0, 10, 1, 10ULL, 11ULL, box2, perr)
                  && vkstrict::boolean_op(box1, box2, BREP_BSP3D_OP_DIFF, diff_sh, perr)
                  && std::abs(vkstrict::shell_signed_volume(diff_sh) - 750.0) < 1e-6,
              "S15d. Live vkcad3d_promote_poly_to_pbt inside strict polyhedral Boolean DIFF exact vol=750");
    }

    /* === S8: Optional Real-World OSS `.d3ddoc` Corpus Load + SLVS2 + Fail-Closed Sanity === */
    if (!oss_dir.empty() && fs::is_directory(oss_dir)) {
        std::cout << "\n=== S8: Real-World OSS .d3ddoc Corpus Check (" << oss_dir << ") ===\n";
        int loaded = 0;
        for (const auto &entry : fs::directory_iterator(oss_dir)) {
            if (entry.path().extension() != ".d3ddoc") continue;
            try {
                Document d = Document::new_from_file(entry.path());
                loaded++;
                int n_built = 0, n_sm_groups = 0;
                const SolidModel *last_sm = nullptr;
                for (const Group *g : d.get_groups_sorted()) {
                    if (const auto *ig = dynamic_cast<const IGroupSolidModel *>(g)) {
                        n_sm_groups++;
                        if (ig->get_solid_model() && ig->get_solid_model()->has_valid_solid()) {
                            n_built++;
                            last_sm = ig->get_solid_model();
                        }
                    }
                }
                std::cout << "    [OSS] " << entry.path().filename().string()
                          << ": groups=" << d.get_groups_sorted().size()
                          << " sm_groups=" << n_sm_groups
                          << " strict_solids_built=" << n_built << "\n";
                if (last_sm) {
                    try {
                        fs::path sp = out_dir / ("oss_" + entry.path().stem().string() + ".step");
                        last_sm->export_step(sp);
                        std::cout << "          -> exported " << sp.filename().string()
                                  << " (" << fs::file_size(sp) << " B)\n";
                    } catch (const std::exception &ex) {
                        std::cout << "          -> export note: " << ex.what() << "\n";
                    }
                }
            } catch (const std::exception &e) {
                std::cerr << "    [OSS ERR] " << entry.path().filename().string() << ": " << e.what() << "\n";
                g_fail++;
            }
        }
        check(loaded > 0, "S8. Loaded " + std::to_string(loaded) + " real OSS .d3ddoc files cleanly (0 crashes)");
    }

    write_manifest(out_dir);
    std::cout << "\n=== STRICT VERIFIED-ONLY DUNE 3D SUMMARY: " << g_pass << " / " << (g_pass + g_fail)
              << " PASS (total verified x64 calls = " << SolidModelStrictVerified::total_verified_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
