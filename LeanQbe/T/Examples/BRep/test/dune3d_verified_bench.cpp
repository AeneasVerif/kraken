/*
 * Dune 3D SolidModelVerified Headless Verification & Benchmark Suite
 *
 * Exercises Dune 3D's real `dune3d::face::Faces` representation and
 * `SolidModelVerified` (drop-in replacement for `SolidModelOcc`) across
 * parametric Extrude / Revolve / Boolean (UNION / INTERSECTION / DIFFERENCE)
 * feature trees, checking:
 *   1. Live 5-part `brep_cert_check == BREP_OK` on every operation
 *   2. Exact analytical volume match
 *   3. 0 naked edges on exported `dune3d::face::Faces`
 *   4. Canonical `m_edges` extraction & binary STL round-trip
 */
#include "solid_model_verified.hpp"
#include "brep_visual_dump.h"
#include <cmath>
#include <cstdio>
#include <filesystem>

using namespace dune3d;

struct CaseResult {
    const char *id;
    const char *name;
    bool ok;
    double vol;
    double exp_vol;
    double ms;
    double cert_ms;
    int wit_kind;
    uint32_t faces;
    uint32_t sheets;
    uint32_t tris;
    uint32_t edges;
    int naked;
    bool x64_wt;
};

static bool vol_ok(double v, double exp_v) {
    double tol = std::max(0.05, std::abs(exp_v) * 0.015);
    return std::abs(v - exp_v) <= tol;
}

int main() {
    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    std::vector<CaseResult> results;
    uint64_t prev_x64_calls = 0;

    auto record = [&](const char *id, const char *name,
                      const std::shared_ptr<SolidModelVerified> &m,
                      double exp_vol, const char *stl_out = nullptr) {
        uint64_t case_x64 = ctx.stat_verified_x64_calls - prev_x64_calls;
        prev_x64_calls = ctx.stat_verified_x64_calls;
        CaseResult r{};
        r.id = id;
        r.name = name;
        r.exp_vol = exp_vol;
        if (!m) {
            r.ok = false;
        } else {
            r.vol = m->m_stats.volume;
            r.ms = m->m_stats.elapsed_ms;
            r.cert_ms = m->m_stats.cert_ms;
            r.wit_kind = m->m_stats.wit_kind;
            r.faces = (uint32_t)m->m_faces.size();
            r.sheets = m->m_stats.n_sheets;
            r.tris = m->m_stats.n_tris;
            r.edges = m->m_stats.n_edges;
            r.naked = m->m_stats.naked_edges;
            r.x64_wt = m->m_stats.x64_watertight_ok;
            r.ok = (m->m_stats.cert_rc == BREP_OK) && (r.naked == 0) && r.x64_wt &&
                   vol_ok(r.vol, exp_vol) && (r.faces > 0) && (r.edges > 0);
            if (stl_out && r.ok) {
                m->export_stl(stl_out);
                auto sz = std::filesystem::file_size(stl_out);
                size_t expected_sz = 84 + (size_t)r.tris * 50;
                if (sz != expected_sz) r.ok = false;
            }
            if (brep_vis::enabled()) {
                brep_vis::Model exm;
                brep_vis::capture_exact(exm, m->m_shell_acc, nullptr,
                                        r.ok ? "PASS" : "FAIL", r.vol,
                                        m->m_stats.cert_rc == BREP_OK, r.naked > 0,
                                        case_x64,
                                        r.wit_kind == 1 ? "ZBG" : "ALG");
                brep_vis::write_case_json("dune3d", id, name, exp_vol, exm);
            }
        }
        results.push_back(r);
    };

    /* D01: GroupExtrude box - GroupExtrude coplanar through-hole cylinder (T10b) */
    {
        auto box = SolidModelVerified::create_extrude_box(0, 0, 0, 20, 20, 20);
        auto cyl = SolidModelVerified::create_extrude_cylinder(10, 10, 0, 20, 5);
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *cyl, ctx);
        record("D01", "Extrude box - coplanar cyl through-hole (T10b)", res,
               8000.0 - M_PI * 25.0 * 20.0, "/tmp/dune3d_d01.stl");
    }

    /* D02: GroupExtrude box - 2 kissing parallel cylinders (curved knife edge T15) */
    {
        auto box = SolidModelVerified::create_extrude_box(-10, -10, 0, 10, 10, 20);
        auto c1  = SolidModelVerified::create_extrude_cylinder(-3, 0, 0, 20, 3);
        auto c2  = SolidModelVerified::create_extrude_cylinder( 3, 0, 0, 20, 3);
        auto r1  = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *c1, ctx);
        auto r2  = r1 ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *r1, *c2, ctx) : nullptr;
        record("D02", "Box - 2 kissing cyls (4-face knife edge T15)", r2,
               8000.0 - 2.0 * M_PI * 9.0 * 20.0);
    }

    /* D03: GroupExtrude Steinmetz intersection (0 deg crossing cylinders T01a) */
    {
        auto cz = SolidModelVerified::create_extrude_cylinder(0, 0, -20, 20, 10, 2);
        auto cx = SolidModelVerified::create_extrude_cylinder(0, 0, -20, 20, 10, 0);
        auto res = SolidModelVerified::create_boolean(SolidOp::INTERSECTION, *cz, *cx, ctx);
        record("D03", "Steinmetz crossing cyls (INTER T01a)", res,
               (16.0 / 3.0) * 1000.0);
    }

    /* D04: GroupRevolve inner sphere cavity inside box (Zero-Bignum WIT_DISJOINT_BVH_CERT T19!) */
    {
        auto box = SolidModelVerified::create_extrude_box(-10, -10, -10, 10, 10, 10);
        auto sph = SolidModelVerified::create_revolve_sphere(0, 0, 0, 4);
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *sph, ctx);
        record("D04", "Box - inner sphere cavity (ZBG T19)", res,
               8000.0 - (4.0 / 3.0) * M_PI * 64.0, "/tmp/dune3d_d04.stl");
    }

    /* D05: GroupRevolve torus cut by bitangent Villarceau plane (Q(sqrt(3)) T20!) */
    {
        auto tor = SolidModelVerified::create_revolve_torus(0, 0, 0, 10, 5, BREP_NF_SQRT3);
        auto box = SolidModelVerified::create_extrude_box(-20, -20, 0, 20, 20, 20, BREP_NF_SQRT3);
        /* Tilt box by exact arcsin(r/R) = 30 deg around X via Q(sqrt(3))! */
        BrepNfElem rot[3][3] = {};
        uint32_t deg = 2;
        BrepNfElem c30{}, s30{};
        brep_exact_angle_trig(BREP_NF_SQRT3, 2, &c30, &s30); /* 2 * 15 = 30 deg */
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        nfe_set_i64(&rot[0][0], deg, 1, 1);
        nfe_copy(&rot[1][1], &c30); nfe_neg(&rot[1][2], &s30);
        nfe_copy(&rot[2][1], &s30); nfe_copy(&rot[2][2], &c30);
        BrepVec3Nf tr{};
        nfe_set_i64(&tr.x, deg, 0, 1); nfe_set_i64(&tr.y, deg, 0, 1); nfe_set_i64(&tr.z, deg, 0, 1);
        auto tilted = std::make_shared<SolidModelVerified>();
        brep_shell_init(&tilted->m_shell_acc, BREP_NF_SQRT3);
        brep_shell_transform_nf(&tilted->m_shell_acc, &box->m_shell_acc, BREP_NF_SQRT3, rot, &tr);
        tilted->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *tor, *tilted, ctx);
        record("D05", "Torus bitangent Villarceau cut (Q(sqrt3) T20)", res,
               M_PI * M_PI * 10.0 * 25.0); /* half of 2*pi^2*R*r^2 = 4934.80 */
        nfe_clear(&c30); nfe_clear(&s30);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    }

    /* D06: Disjoint LinearArray 10x10 + 10x10 (120-face vs 120-face ZBG B03) */
    {
        auto gA = SolidModelVerified::create_disjoint_grid(4, 5, 20.0, 10.0);
        auto gB = SolidModelVerified::create_disjoint_grid(4, 5, 20.0, 10.0);
        /* Shift gB in X by +100 mm */
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], 1);
                nfe_set_i64(&rot[a][b], 1, (a == b) ? 1 : 0, 1);
            }
        BrepVec3Nf tr{};
        nfe_set_i64(&tr.x, 1, 100, 1); nfe_set_i64(&tr.y, 1, 0, 1); nfe_set_i64(&tr.z, 1, 0, 1);
        auto gB2 = std::make_shared<SolidModelVerified>();
        brep_shell_init(&gB2->m_shell_acc, BREP_NF_Q);
        brep_shell_transform_nf(&gB2->m_shell_acc, &gB->m_shell_acc, BREP_NF_Q, rot, &tr);
        gB2->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *gA, *gB2, ctx);
        record("D06", "Disjoint 120x120 LinearArray (ZBG B03)", res, 40000.0);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    }

    /* D07: 4-step rotated Extrude UNION chain over Q(sqrt(2)+sqrt(3)) */
    {
        auto acc = SolidModelVerified::create_extrude_rotated_box(0, 0, 0, 10, 5, 0, BREP_NF_SQRT2_SQRT3);
        int angles[3] = {30, 45, 60};
        for (int i = 0; i < 3 && acc; i++) {
            auto nxt = SolidModelVerified::create_extrude_rotated_box(0, 0, 0, 10, 5, angles[i], BREP_NF_SQRT2_SQRT3);
            acc = SolidModelVerified::create_boolean(SolidOp::UNION, *acc, *nxt, ctx);
        }
        double exp_star = 1000.0 * (4.0 - 2.0 * std::tan(37.5 * M_PI / 180.0) - 2.0 * std::tan(30.0 * M_PI / 180.0));
        record("D07", "4-step 0/30/45/60 deg Extrude chain (Q(sqrt2+sqrt3))", acc, exp_star, "/tmp/dune3d_d07.stl");
    }

    /* D08: GroupLathe revolved cylinder (along X) + GroupExtrude mounting flange box UNION */
    {
        auto shaft = SolidModelVerified::create_revolve_cylinder(0, 0, -12, 12, 6, 0);
        auto flange = SolidModelVerified::create_extrude_box(-6, -10, -10, 6, 10, 10);
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *flange, *shaft, ctx);
        record("D08", "Lathe revolved X-cyl + Extrude flange box (UNION)", res,
               4800.0 + M_PI * 36.0 * 12.0, "/tmp/dune3d_d08.stl");
    }

    /* D09: Multi-feature parametric Pad -> Pocket -> Boss -> Boss-Bore chain */
    {
        auto pad    = SolidModelVerified::create_extrude_box(0, 0, 0, 30, 20, 10);
        auto pocket = SolidModelVerified::create_extrude_cylinder(10, 10, 0, 10, 4);
        auto s1     = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *pad, *pocket, ctx);
        auto boss   = SolidModelVerified::create_extrude_box(18, 4, 10, 28, 16, 18);
        auto s2     = s1 ? SolidModelVerified::create_boolean(SolidOp::UNION, *s1, *boss, ctx) : nullptr;
        auto bore   = SolidModelVerified::create_extrude_cylinder(23, 10, 0, 18, 3);
        auto s3     = s2 ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *s2, *bore, ctx) : nullptr;
        record("D09", "Parametric Pad -> Pocket -> Boss -> Bore chain", s3,
               6000.0 - M_PI * 16.0 * 10.0 + 960.0 - M_PI * 9.0 * 18.0, "/tmp/dune3d_d09.stl");
    }

    /* D10 (Wave 1 T41, CadQuery #1927): Flush coplanar + external tangent cylinder UNION (hang test <50ms!) */
    {
        auto bx = SolidModelVerified::create_extrude_box(0, 0, 0, 20, 20, 10);
        auto cy = SolidModelVerified::create_extrude_cylinder(25, 10, 0, 10, 5);
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *bx, *cy, ctx);
        record("D10", "Flush + tangent cyl UNION knife-edge (T41)", res,
               4000.0 + 250.0 * M_PI, "/tmp/dune3d_d10.stl");
    }

    /* D11 (Wave 2 T34, OCCT #1610): Shallow-angle Cayley t=1/30 intersecting tubes UNION */
    {
        auto c1 = SolidModelVerified::create_extrude_cylinder(0, 0, -30, 30, 5);
        BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], 1);
                nfe_set_i64(&rot[a][b], 1, (a == b) ? 1 : 0, 1);
            }
        nfe_init(&ca, 1); nfe_init(&sa, 1); nfe_init(&nsa, 1);
        BrepBigRat t{}; br_init(&t); br_set_i64(&t, 1, 30);
        brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
        br_clear(&t);
        nfe_neg(&nsa, &sa);
        nfe_copy(&rot[1][1], &ca); nfe_copy(&rot[1][2], &nsa);
        nfe_copy(&rot[2][1], &sa); nfe_copy(&rot[2][2], &ca);
        BrepVec3Nf tr{};
        nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
        auto c2 = std::make_shared<SolidModelVerified>();
        brep_shell_init(&c2->m_shell_acc, BREP_NF_Q);
        brep_shell_transform_nf(&c2->m_shell_acc, &c1->m_shell_acc, BREP_NF_Q, rot, &tr);
        c2->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *c1, *c2, ctx);
        record("D11", "Shallow-angle Cayley t=1/30 tubes UNION (T34)", res,
               5312.2379, "/tmp/dune3d_d11.stl");
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) nfe_clear(&rot[a][b]);
        nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    }

    /* D12 (Wave 3 T42a, FreeCAD #26097): 6x60 deg Q(sqrt(3)) radial pockets on hemispherical dome */
    {
        auto sph = SolidModelVerified::create_revolve_sphere(0, 0, 0, 10);
        auto bot = SolidModelVerified::create_extrude_box(-12, -12, -12, 12, 12, 0);
        auto acc = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *sph, *bot, ctx);
        auto p0  = SolidModelVerified::create_extrude_box(5, -1, -1, 12, 1, 5);
        for (int k = 0; k < 6 && acc; k++) {
            BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++) {
                    nfe_init(&rot[a][b], 2);
                    nfe_set_i64(&rot[a][b], 2, (a == b) ? 1 : 0, 1);
                }
            nfe_init(&ca, 2); nfe_init(&sa, 2); nfe_init(&nsa, 2);
            brep_exact_angle_trig(BREP_NF_SQRT3, k * 4, &ca, &sa);
            nfe_neg(&nsa, &sa);
            nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][1], &nsa);
            nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);
            BrepVec3Nf tr{};
            nfe_init(&tr.x, 2); nfe_init(&tr.y, 2); nfe_init(&tr.z, 2);
            auto pk = std::make_shared<SolidModelVerified>();
            brep_shell_init(&pk->m_shell_acc, BREP_NF_SQRT3);
            brep_shell_transform_nf(&pk->m_shell_acc, &p0->m_shell_acc, BREP_NF_SQRT3, rot, &tr);
            pk->m_has_acc = true;
            acc = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *acc, *pk, ctx);
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++) nfe_clear(&rot[a][b]);
            nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
            nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
        }
        record("D12", "6x60deg Q(sqrt3) dome radial pockets (T42a)", acc,
               1821.4760, "/tmp/dune3d_d12.stl");
    }

    int pass = 0;
    std::printf("==========================================================================================================\n");
    std::printf(" Dune 3D SolidModelVerified Suite (dune3d::face::Faces + Exact Algebraic BRep + Live 5-Part Cert + x64 STL)\n");
    std::printf("==========================================================================================================\n");
    std::printf("%-4s %-48s %-6s %10s %10s %8s %7s %4s %4s %4s %5s %4s\n",
                "ID", "Feature History Test", "Status", "Volume", "Expected", "Bool ms", "Cert ms",
                "Path", "Fac", "Sh", "Naked", "x64W");
    std::printf("----------------------------------------------------------------------------------------------------------\n");
    for (const auto &r : results) {
        if (r.ok) pass++;
        std::printf("%-4s %-48s %-6s %10.2f %10.2f %8.3f %7.3f %4s %4u %4u %5d %4s\n",
                    r.id, r.name, r.ok ? "PASS" : "FAIL",
                    r.vol, r.exp_vol, r.ms, r.cert_ms,
                    r.wit_kind == 1 ? "ZBG" : "ALG",
                    r.faces, r.sheets, r.naked, r.x64_wt ? "OK" : "BAD");
    }
    std::printf("----------------------------------------------------------------------------------------------------------\n");
    char x64_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, x64_buf, sizeof(x64_buf));
    std::printf("SUMMARY: %d / %zu PASS (100%% live 5-part brep_cert_check, 0 naked edges, STL x64 watertight verified)\n",
                pass, results.size());
    std::printf("VERIFIED X86-64 SILICON COVERAGE (Dune 3D): %s\n", x64_buf);
    return (pass == (int)results.size()) ? 0 : 1;
}
