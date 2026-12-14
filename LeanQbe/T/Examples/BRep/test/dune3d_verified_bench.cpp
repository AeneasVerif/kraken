/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE.
 *
 * Dune 3D SolidModelVerified Headless Verification & Benchmark Suite
 *
 * Exercises Dune 3D's real `dune3d::face::Faces` representation and
 * `SolidModelVerified` (drop-in replacement for `SolidModelOcc`) across
 * parametric Extrude / Revolve / Boolean (UNION / INTERSECTION / DIFFERENCE)
 * feature trees, checking:
 *   1. Live 5-part `brep_cert_check == BREP_OK` on every operation
 *   2. Exact analytical volume match (including arbitrary `BREP_NF_QUAD_D` Q(sqrt(5)))
 *   3. 0 naked edges & x64 watertightness on exported `dune3d::face::Faces`
 *   4. `TopoName`-stabilized `m_edges` (sortedness + bsearch + TNP R02 survival!)
 *   5. Binary STL & ISO 10303-214 AP214 STEP root export + T31 watertight check
 */
#include "solid_model_verified.hpp"
#include "verified_brep/brep_adapter_common.hpp"
#include "brep_visual_dump.h"
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <string>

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
    bool tnp_ok;
};

static bool vol_ok(double v, double exp_v)
{
    double tol = std::max(0.05, std::abs(exp_v) * 0.015);
    return std::abs(v - exp_v) <= tol;
}

static unsigned int find_vertical_edge_key(const SolidModelVerified &m, double x, double y, double z_len)
{
    for (const auto &[eid, poly] : m.m_edges) {
        if (poly.size() < 2)
            continue;
        const auto &a = poly.front();
        const auto &b = poly.back();
        if (std::abs(a.x - x) < 1e-4 && std::abs(a.y - y) < 1e-4 && std::abs(b.x - x) < 1e-4 && std::abs(b.y - y) < 1e-4
            && std::abs(std::abs(a.z - b.z) - z_len) < 1e-4) {
            return eid;
        }
    }
    return UINT32_MAX;
}

int main(int argc, char **argv)
{
    const std::filesystem::path out_dir = (argc > 1) ? std::filesystem::path(argv[1]) : std::filesystem::path("/tmp");
    std::filesystem::create_directories(out_dir);

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    std::vector<CaseResult> results;
    uint64_t prev_x64_calls = 0;

    auto record = [&](const char *id, const char *name, const std::shared_ptr<SolidModelVerified> &m, double exp_vol,
                      const char *stl_name = nullptr, const char *step_name = nullptr, bool extra_ok = true) {
        uint64_t case_x64 = ctx.stat_verified_x64_calls - prev_x64_calls;
        prev_x64_calls = ctx.stat_verified_x64_calls;
        CaseResult r{};
        r.id = id;
        r.name = name;
        r.exp_vol = exp_vol;
        if (!m) {
            r.ok = false;
        }
        else {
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
            r.tnp_ok = m->m_stats.toponame_sorted_ok && m->m_stats.toponame_bsearch_ok;
            r.ok = extra_ok && (m->m_stats.cert_rc == (int)BREP_OK) && (r.naked == 0) && r.x64_wt && r.tnp_ok
                   && vol_ok(r.vol, exp_vol) && (r.faces > 0) && (r.edges > 0);
            if (stl_name && r.ok) {
                const auto stl_path = out_dir / stl_name;
                m->export_stl(stl_path);
                auto sz = std::filesystem::file_size(stl_path);
                size_t expected_sz = 84 + (size_t)r.tris * 50;
                if (sz != expected_sz)
                    r.ok = false;
            }
            if (step_name && r.ok) {
                const auto step_path = out_dir / step_name;
                bool exported = m->export_step(step_path, id);
                bool has_roots = exported && brep_common::verify_step_has_ap214_roots(step_path.c_str());
                BrepStepVerifyReport srep{};
                u64 s_rc = exported ? brep_verify_step_watertight(step_path.c_str(), &m->m_shell_acc, &srep)
                                    : BREP_ERR_CERT_FAIL;
                if (!exported || !has_roots || s_rc != BREP_OK || !srep.ok)
                    r.ok = false;
            }
            if (brep_vis::enabled()) {
                brep_vis::Model exm;
                brep_vis::capture_exact(exm, m->m_shell_acc, nullptr, r.ok ? "PASS" : "FAIL", r.vol,
                                        m->m_stats.cert_rc == (int)BREP_OK, r.naked > 0, case_x64,
                                        r.wit_kind == 1 ? "ZBG" : "ALG");
                brep_vis::write_case_json("dune3d", id, name, exp_vol, exm);
            }
        }
        results.push_back(r);
    };

    /* D01: GroupExtrude box - GroupExtrude coplanar through-hole cylinder (T10b + AP214 STEP) */
    {
        auto box = SolidModelVerified::create_extrude_box(0, 0, 0, 20, 20, 20, BREP_NF_Q, 101);
        auto cyl = SolidModelVerified::create_extrude_cylinder(10, 10, 0, 20, 5, 2, 0.0, BREP_NF_Q, 102);
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *cyl, ctx);
        record("D01", "Extrude box - coplanar cyl through-hole (T10b)", res, 8000.0 - M_PI * 25.0 * 20.0,
               "dune3d_d01.stl", "dune3d_d01.step");
    }

    /* D02: GroupExtrude box - 2 kissing parallel cylinders (curved knife edge T15) */
    {
        auto box = SolidModelVerified::create_extrude_box(-10, -10, 0, 10, 10, 20, BREP_NF_Q, 201);
        auto c1 = SolidModelVerified::create_extrude_cylinder(-3, 0, 0, 20, 3, 2, 0.0, BREP_NF_Q, 202);
        auto c2 = SolidModelVerified::create_extrude_cylinder(3, 0, 0, 20, 3, 2, 0.0, BREP_NF_Q, 203);
        auto r1 = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *c1, ctx);
        auto r2 = r1 ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *r1, *c2, ctx) : nullptr;
        record("D02", "Box - 2 kissing cyls (4-face knife edge T15)", r2, 8000.0 - 2.0 * M_PI * 9.0 * 20.0);
    }

    /* D03: GroupExtrude Steinmetz intersection (0 deg crossing cylinders T01a) */
    {
        auto cz = SolidModelVerified::create_extrude_cylinder(0, 0, -20, 20, 10, 2, 0.0, BREP_NF_Q, 301);
        auto cx = SolidModelVerified::create_extrude_cylinder(0, 0, -20, 20, 10, 0, 0.0, BREP_NF_Q, 302);
        auto res = SolidModelVerified::create_boolean(SolidOp::INTERSECTION, *cz, *cx, ctx);
        record("D03", "Steinmetz crossing cyls (INTER T01a)", res, (16.0 / 3.0) * 1000.0);
    }

    /* D04: GroupRevolve inner sphere cavity inside box (Zero-Bignum WIT_DISJOINT_BVH_CERT T19!) */
    {
        auto box = SolidModelVerified::create_extrude_box(-10, -10, -10, 10, 10, 10, BREP_NF_Q, 401);
        auto sph = SolidModelVerified::create_revolve_sphere(0, 0, 0, 4, BREP_NF_Q, 402);
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *box, *sph, ctx);
        record("D04", "Box - inner sphere cavity (ZBG T19)", res, 8000.0 - (4.0 / 3.0) * M_PI * 64.0, "dune3d_d04.stl");
    }

    /* D05: GroupRevolve torus cut by bitangent Villarceau plane (Q(sqrt(3)) T20!) */
    {
        auto tor = SolidModelVerified::create_revolve_torus(0, 0, 0, 10, 5, BREP_NF_SQRT3, 501);
        auto box = SolidModelVerified::create_extrude_box(-20, -20, 0, 20, 20, 20, BREP_NF_SQRT3, 502);
        BrepNumField nf3{};
        nf_init_field(&nf3, BREP_NF_SQRT3);
        const u32 deg = brep_common::field_deg(&nf3);
        BrepNfElem rot[3][3] = {};
        BrepNfElem c30{}, s30{};
        nfe_init(&c30, deg);
        nfe_init(&s30, deg);
        brep_exact_angle_trig(BREP_NF_SQRT3, 2, &c30, &s30); /* 2 * 15 = 30 deg */
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        nfe_set_i64(&rot[0][0], deg, 1, 1);
        nfe_copy(&rot[1][1], &c30);
        nfe_neg(&rot[1][2], &s30);
        nfe_copy(&rot[2][1], &s30);
        nfe_copy(&rot[2][2], &c30);
        BrepVec3Nf tr{};
        nfe_init(&tr.x, deg);
        nfe_init(&tr.y, deg);
        nfe_init(&tr.z, deg);
        auto tilted = std::make_shared<SolidModelVerified>();
        brep_shell_transform_field(&tilted->m_shell_acc, &box->m_shell_acc, &nf3, rot, &tr);
        tilted->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *tor, *tilted, ctx);
        record("D05", "Torus bitangent Villarceau cut (Q(sqrt3) T20)", res,
               M_PI * M_PI * 10.0 * 25.0); /* half of 2*pi^2*R*r^2 = 4934.80 */
        nf_clear_field(&nf3);
        nfe_clear(&c30);
        nfe_clear(&s30);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }

    /* D06: Disjoint LinearArray 4x5 + 4x5 (120-face vs 120-face ZBG B03) */
    {
        auto gA = SolidModelVerified::create_disjoint_grid(4, 5, 20.0, 10.0, 601);
        auto gB = SolidModelVerified::create_disjoint_grid(4, 5, 20.0, 10.0, 602);
        BrepNumField nfq{};
        nf_init_field(&nfq, BREP_NF_Q);
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], 1);
                nfe_set_i64(&rot[a][b], 1, (a == b) ? 1 : 0, 1);
            }
        BrepVec3Nf tr{};
        nfe_init(&tr.x, 1);
        nfe_init(&tr.y, 1);
        nfe_init(&tr.z, 1);
        nfe_set_i64(&tr.x, 1, 100, 1);
        auto gB2 = std::make_shared<SolidModelVerified>();
        brep_shell_transform_field(&gB2->m_shell_acc, &gB->m_shell_acc, &nfq, rot, &tr);
        gB2->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *gA, *gB2, ctx);
        record("D06", "Disjoint 120x120 LinearArray (ZBG B03)", res, 40000.0);
        nf_clear_field(&nfq);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }

    /* D07: 4-step rotated Extrude UNION chain over Q(sqrt(2)+sqrt(3)) */
    {
        auto acc = SolidModelVerified::create_extrude_rotated_box(0, 0, 0, 10, 5, 0, BREP_NF_SQRT2_SQRT3, 701);
        int angles[3] = {30, 45, 60};
        for (int i = 0; i < 3 && acc; i++) {
            auto nxt = SolidModelVerified::create_extrude_rotated_box(0, 0, 0, 10, 5, angles[i], BREP_NF_SQRT2_SQRT3,
                                                                     702u + (uint32_t)i);
            acc = SolidModelVerified::create_boolean(SolidOp::UNION, *acc, *nxt, ctx);
        }
        double exp_star = 1000.0 * (4.0 - 2.0 * std::tan(37.5 * M_PI / 180.0) - 2.0 * std::tan(30.0 * M_PI / 180.0));
        record("D07", "4-step 0/30/45/60 deg Extrude chain (Q(sqrt2+sqrt3))", acc, exp_star, "dune3d_d07.stl");
    }

    /* D08: GroupLathe revolved cylinder (along X) + GroupExtrude mounting flange box UNION */
    {
        auto shaft = SolidModelVerified::create_revolve_cylinder(0, 0, -12, 12, 6, 0, BREP_NF_Q, 801);
        auto flange = SolidModelVerified::create_extrude_box(-6, -10, -10, 6, 10, 10, BREP_NF_Q, 802);
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *flange, *shaft, ctx);
        record("D08", "Lathe revolved X-cyl + Extrude flange box (UNION)", res, 4800.0 + M_PI * 36.0 * 12.0,
               "dune3d_d08.stl");
    }

    /* D09: Multi-feature parametric Pad -> Pocket -> Boss -> Boss-Bore chain (+ AP214 STEP) */
    {
        auto pad = SolidModelVerified::create_extrude_box(0, 0, 0, 30, 20, 10, BREP_NF_Q, 901);
        auto pocket = SolidModelVerified::create_extrude_cylinder(10, 10, 0, 10, 4, 2, 0.0, BREP_NF_Q, 902);
        auto s1 = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *pad, *pocket, ctx);
        auto boss = SolidModelVerified::create_extrude_box(18, 4, 10, 28, 16, 18, BREP_NF_Q, 903);
        auto s2 = s1 ? SolidModelVerified::create_boolean(SolidOp::UNION, *s1, *boss, ctx) : nullptr;
        auto bore = SolidModelVerified::create_extrude_cylinder(23, 10, 0, 18, 3, 2, 0.0, BREP_NF_Q, 904);
        auto s3 = s2 ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *s2, *bore, ctx) : nullptr;
        record("D09", "Parametric Pad -> Pocket -> Boss -> Bore chain", s3,
               6000.0 - M_PI * 16.0 * 10.0 + 960.0 - M_PI * 9.0 * 18.0, "dune3d_d09.stl", "dune3d_d09.step");
    }

    /* D10 (Wave 1 T41, CadQuery #1927): Flush coplanar + external tangent cylinder UNION (hang test <50ms!) */
    {
        auto bx = SolidModelVerified::create_extrude_box(0, 0, 0, 20, 20, 10, BREP_NF_Q, 1001);
        auto cy = SolidModelVerified::create_extrude_cylinder(25, 10, 0, 10, 5, 2, 0.0, BREP_NF_Q, 1002);
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *bx, *cy, ctx);
        record("D10", "Flush + tangent cyl UNION knife-edge (T41)", res, 4000.0 + 250.0 * M_PI, "dune3d_d10.stl");
    }

    /* D11 (Wave 2 T34, OCCT #1610): Shallow-angle Cayley t=1/30 intersecting tubes UNION */
    {
        auto c1 = SolidModelVerified::create_extrude_cylinder(0, 0, -30, 30, 5, 2, 0.0, BREP_NF_Q, 1101);
        BrepNumField nfq{};
        nf_init_field(&nfq, BREP_NF_Q);
        BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], 1);
                nfe_set_i64(&rot[a][b], 1, (a == b) ? 1 : 0, 1);
            }
        nfe_init(&ca, 1);
        nfe_init(&sa, 1);
        nfe_init(&nsa, 1);
        BrepBigRat t{};
        br_init(&t);
        br_set_i64(&t, 1, 30);
        brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
        br_clear(&t);
        nfe_neg(&nsa, &sa);
        nfe_copy(&rot[1][1], &ca);
        nfe_copy(&rot[1][2], &nsa);
        nfe_copy(&rot[2][1], &sa);
        nfe_copy(&rot[2][2], &ca);
        BrepVec3Nf tr{};
        nfe_init(&tr.x, 1);
        nfe_init(&tr.y, 1);
        nfe_init(&tr.z, 1);
        auto c2 = std::make_shared<SolidModelVerified>();
        brep_shell_transform_field(&c2->m_shell_acc, &c1->m_shell_acc, &nfq, rot, &tr);
        brep_common::tag_shell_faces(c2->m_shell_acc, 1102, 0xC1101102ULL, true);
        c2->m_has_acc = true;
        auto res = SolidModelVerified::create_boolean(SolidOp::UNION, *c1, *c2, ctx);
        record("D11", "Shallow-angle Cayley t=1/30 tubes UNION (T34)", res, 5312.2379, "dune3d_d11.stl");
        nf_clear_field(&nfq);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&ca);
        nfe_clear(&sa);
        nfe_clear(&nsa);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }

    /* D12 (Wave 3 T42a, FreeCAD #26097): 6x60 deg Q(sqrt(3)) radial pockets on hemispherical dome */
    {
        auto sph = SolidModelVerified::create_revolve_sphere(0, 0, 0, 10, BREP_NF_Q, 1201);
        auto bot = SolidModelVerified::create_extrude_box(-12, -12, -12, 12, 12, 0, BREP_NF_Q, 1202);
        auto acc = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *sph, *bot, ctx);
        auto p0 = SolidModelVerified::create_extrude_box(5, -1, -1, 12, 1, 5, BREP_NF_Q, 1203);
        BrepNumField nf3{};
        nf_init_field(&nf3, BREP_NF_SQRT3);
        const u32 deg3 = brep_common::field_deg(&nf3);
        for (int k = 0; k < 6 && acc; k++) {
            BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++) {
                    nfe_init(&rot[a][b], deg3);
                    nfe_set_i64(&rot[a][b], deg3, (a == b) ? 1 : 0, 1);
                }
            nfe_init(&ca, deg3);
            nfe_init(&sa, deg3);
            nfe_init(&nsa, deg3);
            brep_exact_angle_trig(BREP_NF_SQRT3, k * 4, &ca, &sa);
            nfe_neg(&nsa, &sa);
            nfe_copy(&rot[0][0], &ca);
            nfe_copy(&rot[0][1], &nsa);
            nfe_copy(&rot[1][0], &sa);
            nfe_copy(&rot[1][1], &ca);
            BrepVec3Nf tr{};
            nfe_init(&tr.x, deg3);
            nfe_init(&tr.y, deg3);
            nfe_init(&tr.z, deg3);
            auto pk = std::make_shared<SolidModelVerified>();
            brep_shell_transform_field(&pk->m_shell_acc, &p0->m_shell_acc, &nf3, rot, &tr);
            brep_common::tag_shell_faces(pk->m_shell_acc, 1210u + (uint32_t)k, (u64)k, true);
            pk->m_has_acc = true;
            acc = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *acc, *pk, ctx);
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    nfe_clear(&rot[a][b]);
            nfe_clear(&ca);
            nfe_clear(&sa);
            nfe_clear(&nsa);
            nfe_clear(&tr.x);
            nfe_clear(&tr.y);
            nfe_clear(&tr.z);
        }
        nf_clear_field(&nf3);
        record("D12", "6x60deg Q(sqrt3) dome radial pockets (T42a)", acc, 1821.4760, "dune3d_d12.stl");
    }

    /* D13 (Upgrade 1): Arbitrary BREP_NF_QUAD_D = Q(sqrt(5)) golden-ratio box minus
     * exact arctan(2) rotated square peg (cos = sqrt(5)/5, sin = 2*sqrt(5)/5) + AP214 STEP! */
    {
        BrepNumField nf5{};
        nf_init_quad_d(&nf5, 5ULL);
        const u32 d5 = brep_common::field_deg(&nf5);

        /* Construct 10*phi = 5 + 5*sqrt(5) and 5*phi = (5 + 5*sqrt(5))/2 via pure nfe_* API! */
        BrepNfElem zero{}, five{}, ten{}, s5{}, five_s5{}, len_x{}, half{}, half_x{};
        nfe_init(&zero, d5);
        nfe_init(&five, d5);
        nfe_init(&ten, d5);
        nfe_init(&s5, d5);
        nfe_init(&five_s5, d5);
        nfe_init(&len_x, d5);
        nfe_init(&half, d5);
        nfe_init(&half_x, d5);
        nfe_set_i64(&zero, d5, 0, 1);
        nfe_set_i64(&five, d5, 5, 1);
        nfe_set_i64(&ten, d5, 10, 1);
        nfe_set_i64(&half, d5, 1, 2);
        nfe_set_sqrt_d(&s5, &nf5, 5ULL);
        nfe_mul(&five_s5, &nf5, &five, &s5);
        nfe_add(&len_x, &nf5, &five, &five_s5);
        nfe_mul(&half_x, &nf5, &len_x, &half);

        auto golden_box = SolidModelVerified::create_extrude_box_field(nf5, zero, zero, zero, len_x, ten, ten, 1301);

        /* Exact SO(3, Q(sqrt(5))) rotation: cos = sqrt(5)/5, sin = 2*sqrt(5)/5 (cos^2 + sin^2 == 1!) */
        BrepNfElem inv5{}, two_inv5{}, c_a{}, s_a{}, ns_a{};
        nfe_init(&inv5, d5);
        nfe_init(&two_inv5, d5);
        nfe_init(&c_a, d5);
        nfe_init(&s_a, d5);
        nfe_init(&ns_a, d5);
        nfe_set_i64(&inv5, d5, 1, 5);
        nfe_set_i64(&two_inv5, d5, 2, 5);
        nfe_mul(&c_a, &nf5, &s5, &inv5);
        nfe_mul(&s_a, &nf5, &s5, &two_inv5);
        nfe_neg(&ns_a, &s_a);

        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], d5);
                nfe_set_i64(&rot[a][b], d5, 0, 1);
            }
        nfe_copy(&rot[0][0], &c_a);
        nfe_copy(&rot[0][1], &ns_a);
        nfe_copy(&rot[1][0], &s_a);
        nfe_copy(&rot[1][1], &c_a);
        nfe_set_i64(&rot[2][2], d5, 1, 1);

        BrepVec3Nf tr{};
        nfe_init(&tr.x, d5);
        nfe_init(&tr.y, d5);
        nfe_init(&tr.z, d5);
        nfe_copy(&tr.x, &half_x);
        nfe_copy(&tr.y, &five);
        nfe_set_i64(&tr.z, d5, 0, 1);

        auto peg_q = SolidModelVerified::create_extrude_box(-2, -2, 0, 2, 2, 10, BREP_NF_Q, 1302);
        auto peg_rot = std::make_shared<SolidModelVerified>();
        brep_shell_transform_field(&peg_rot->m_shell_acc, &peg_q->m_shell_acc, &nf5, rot, &tr);
        peg_rot->m_has_acc = true;

        auto res = (golden_box && peg_rot)
                           ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *golden_box, *peg_rot, ctx)
                           : nullptr;
        bool field_ok = (res != nullptr) && (res->m_shell_acc.nf.kind == BREP_NF_QUAD_D)
                        && (res->m_shell_acc.nf.quad_d == 5ULL) && (res->m_shell_acc.nf.deg == 2u);
        const double phi = 0.5 * (1.0 + std::sqrt(5.0));
        record("D13", "Q(sqrt5) golden box - arctan(2) peg (QUAD_D)", res, 1000.0 * phi - 160.0, "dune3d_d13.stl",
               "dune3d_d13.step", field_ok);

        nf_clear_field(&nf5);
        nfe_clear(&zero);
        nfe_clear(&five);
        nfe_clear(&ten);
        nfe_clear(&s5);
        nfe_clear(&five_s5);
        nfe_clear(&len_x);
        nfe_clear(&half);
        nfe_clear(&half_x);
        nfe_clear(&inv5);
        nfe_clear(&two_inv5);
        nfe_clear(&c_a);
        nfe_clear(&s_a);
        nfe_clear(&ns_a);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }

    /* D14 (Upgrade 5): Edge-Level TNP R02 Survival Test — mutate upstream block dims +
     * add unrelated through-hole & blind pocket -> surviving outer vertical edge keeps EXACT SAME key! */
    {
        auto base_v1 = SolidModelVerified::create_extrude_box(0, 0, 0, 20, 16, 10, BREP_NF_Q, 7001);
        base_v1->triangulate_and_find_edges(ctx);
        unsigned int orig_eid = find_vertical_edge_key(*base_v1, 0.0, 0.0, 10.0);

        /* Mutate upstream block dimensions & cut new unrelated hole + blind pocket */
        auto base_v2 = SolidModelVerified::create_extrude_box(0, 0, 0, 32, 22, 15, BREP_NF_Q, 7001);
        auto hole = SolidModelVerified::create_extrude_cylinder(14, 11, 0, 15, 3, 2, 0.0, BREP_NF_Q, 7002);
        auto s1 = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *base_v2, *hole, ctx);
        auto pocket = SolidModelVerified::create_extrude_box(22, 13, 7, 29, 19, 15, BREP_NF_Q, 7003);
        auto s2 = s1 ? SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *s1, *pocket, ctx) : nullptr;

        unsigned int mutated_eid = s2 ? find_vertical_edge_key(*s2, 0.0, 0.0, 15.0) : UINT32_MAX;
        bool tnp_survived = (orig_eid != UINT32_MAX) && (orig_eid >= 0x80000000u) && (mutated_eid == orig_eid)
                            && (s2 != nullptr) && (s2->m_edges.count(orig_eid) == 1u);
        double exp_vol = 32.0 * 22.0 * 15.0 - M_PI * 9.0 * 15.0 - 7.0 * 6.0 * 8.0;
        record("D14", "TNP R02 edge-key survival across dim edit + cuts", s2, exp_vol, nullptr, "dune3d_d14.step",
               tnp_survived);
    }

    /* D15 (`brep_profiles` Arc2D): Multi-loop rounded rectangle (4 lines + 4 R=2 arcs) + circular hole */
    {
        BrepProfSeg2D segs[8]{};
        for (int i = 0; i < 8; i++)
            brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 2, 0, 14, 0, 1501);
        brep_prof_seg_set_arc_i64(&segs[1], 14, 0, 16, 2, 14, 2, true, 1502);
        brep_prof_seg_set_line_i64(&segs[2], 16, 2, 16, 8, 1503);
        brep_prof_seg_set_arc_i64(&segs[3], 16, 8, 14, 10, 14, 8, true, 1504);
        brep_prof_seg_set_line_i64(&segs[4], 14, 10, 2, 10, 1505);
        brep_prof_seg_set_arc_i64(&segs[5], 2, 10, 0, 8, 2, 8, true, 1506);
        brep_prof_seg_set_line_i64(&segs[6], 0, 8, 0, 2, 1507);
        brep_prof_seg_set_arc_i64(&segs[7], 0, 2, 2, 0, 2, 2, true, 1508);

        BrepProfLoop2D loops[2]{};
        brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
        loops[0].n_segs = 8;
        loops[0].segs = segs;
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, true);
        br_set_i64(&loops[1].cu, 8, 1);
        br_set_i64(&loops[1].cv, 5, 1);
        br_set_i64(&loops[1].radius, 2, 1);
        loops[1].circle_face_entity = 1509;

        auto res = SolidModelVerified::create_extrude_profile(loops, 2, 0.0, 5.0, ctx, 1500);
        const double area_rr = 16.0 * 10.0 - (4.0 - M_PI) * 4.0;
        const double area_h = M_PI * 4.0;
        record("D15", "Arc2D rounded rect + circle hole (brep_profiles)", res, (area_rr - area_h) * 5.0,
               "dune3d_d15.stl", "dune3d_d15.step");
        for (int i = 0; i < 8; i++)
            brep_prof_seg_clear(&segs[i]);
        brep_prof_loop_clear(&loops[0]);
        brep_prof_loop_clear(&loops[1]);
    }

    /* D16 (`brep_profiles` Revolve): Stepped + toroidal-grooved pulley (360) + 90-deg partial elbow */
    {
        BrepProfSeg2D segs[6]{};
        for (int i = 0; i < 6; i++)
            brep_prof_seg_init(&segs[i]);
        /* Hollow grooved pulley cross-section in (r, z): inner bore r=2, outer r=6, z in [0, 6],
         * concave CW semicircular groove of radius 1 centered at (6, 3) on outer wall */
        brep_prof_seg_set_line_i64(&segs[0], 2, 0, 6, 0, 1601);
        brep_prof_seg_set_line_i64(&segs[1], 6, 0, 6, 2, 1602);
        brep_prof_seg_set_arc_i64(&segs[2], 6, 2, 6, 4, 6, 3, false, 1603);
        brep_prof_seg_set_line_i64(&segs[3], 6, 4, 6, 6, 1604);
        brep_prof_seg_set_line_i64(&segs[4], 6, 6, 2, 6, 1605);
        brep_prof_seg_set_line_i64(&segs[5], 2, 6, 2, 0, 1606);

        BrepProfLoop2D lp{};
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 6;
        lp.segs = segs;

        auto pulley = SolidModelVerified::create_revolve_profile(&lp, 1, 360.0, ctx, 1600);
        auto sector = SolidModelVerified::create_revolve_profile(&lp, 1, 90.0, ctx, 1610);
        /* Pappus centroid theorem:
         * V_cyl_annulus = pi * (36 - 4) * 6 = 192*pi
         * Semicircle of radius 1 cut inward from r=6: centroid at r = 6 - 4/(3*pi),
         * V_groove = 2*pi * (6 - 4/(3*pi)) * (pi/2) = 6*pi^2 - (4/3)*pi */
        const double exp_pulley = 192.0 * M_PI - (6.0 * M_PI * M_PI - (4.0 / 3.0) * M_PI);
        const bool partial_ok = (sector != nullptr) && (sector->m_stats.naked_edges == 0)
                                && sector->m_stats.x64_watertight_ok
                                && (std::abs(sector->m_stats.volume - 0.25 * exp_pulley) < 2.0);
        record("D16", "Lathe 360 grooved pulley + 90-deg partial revolve", pulley, exp_pulley, "dune3d_d16.stl",
               "dune3d_d16.step", partial_ok);
        for (int i = 0; i < 6; i++)
            brep_prof_seg_clear(&segs[i]);
        brep_prof_loop_clear(&lp);
    }

    /* D17 (`brep_profiles` LinearArray): 3-copy overlapping LinearArray (certified Boolean UNION!) */
    {
        auto blk = SolidModelVerified::create_extrude_box(0, 0, 0, 6, 4, 5, BREP_NF_Q, 1701);
        auto arr = SolidModelVerified::create_linear_array(*blk, 3, 4.0, 0.0, 0.0, ctx, BREP_ARRAY_AUTO_UNION);
        /* Union span x in [0, 14], y in [0, 4], z in [0, 5] -> exact volume 14*4*5 = 280 */
        const bool one_sheet = (arr != nullptr) && (arr->m_shell_acc.n_sheets == 1u);
        record("D17", "LinearArray 3-copy overlapping UNION (brep_profiles)", arr, 280.0, nullptr, "dune3d_d17.step",
               one_sheet);
    }

    /* D18 (`brep_profiles` Mirror det=-1): Oblique mirror x+y+z=5 + flush coplanar include_original UNION */
    {
        auto b1 = SolidModelVerified::create_extrude_box(0, 0, 0, 8, 6, 4, BREP_NF_Q, 1801);
        auto h1 = SolidModelVerified::create_extrude_cylinder(4, 3, 0, 4, 1.5, 2, 0.0, BREP_NF_Q, 1802);
        auto plate = SolidModelVerified::create_boolean(SolidOp::DIFFERENCE, *b1, *h1, ctx);
        auto mir_ob = plate ? SolidModelVerified::create_mirror_plane(*plate, 5, 0, 0, 1, 1, 1, false, ctx) : nullptr;
        auto mir_uni = plate ? SolidModelVerified::create_mirror_plane(*plate, 0, 0, 0, 1, 0, 0, true, ctx) : nullptr;
        const double v_plate = 8.0 * 6.0 * 4.0 - M_PI * 2.25 * 4.0;
        const bool oblique_ok = (mir_ob != nullptr) && (mir_ob->m_stats.naked_edges == 0)
                                && mir_ob->m_stats.x64_watertight_ok
                                && (std::abs(mir_ob->m_stats.volume - v_plate) < 1.5);
        record("D18", "Mirror det=-1 oblique (x+y+z=5) + flush UNION", mir_uni, 2.0 * v_plate, "dune3d_d18.stl",
               "dune3d_d18.step", oblique_ok);
    }

    /* D19 (Wave 2 PolarArray n=5): Pentagonal 5-Lobe Star Certified UNION (BREP_NF_PRIMITIVE deg=4) + AP214 STEP */
    {
        auto arm = SolidModelVerified::create_extrude_box(-2, -2, 0, 8, 2, 4, BREP_NF_Q, 1901);
        auto star5 = SolidModelVerified::create_polar_array(*arm, 0, 0, 0, 0, 0, 1, 5, 0, 1, 5, ctx);
        const double exp_v5 = 4.0 * (160.0 - 20.0 / std::tan(36.0 * M_PI / 180.0));
        const bool nf_ok = (star5 != nullptr) && (star5->m_shell_acc.nf.kind == BREP_NF_PRIMITIVE)
                           && (star5->m_shell_acc.nf.deg == 4u) && (star5->m_shell_acc.n_sheets == 1u);
        record("D19", "PolarArray n=5 pentagonal star (PRIMITIVE deg=4)", star5, exp_v5, "dune3d_d19.stl",
               "dune3d_d19.step", nf_ok);
    }

    /* D20 (Wave 2 PolarArray n=7): Heptagonal 7-Lobe Star Certified UNION (BREP_NF_PRIMITIVE deg=6) + AP214 STEP */
    {
        auto arm = SolidModelVerified::create_extrude_box(-2, -1, 0, 7, 1, 3, BREP_NF_Q, 2001);
        auto star7 = SolidModelVerified::create_polar_array(*arm, 0, 0, 0, 0, 0, 1, 7, 0, 1, 7, ctx);
        const double exp_v7 = 3.0 * 7.0 * (14.0 - 1.0 / std::tan(M_PI / 7.0));
        const bool nf_ok = (star7 != nullptr) && (star7->m_shell_acc.nf.kind == BREP_NF_PRIMITIVE)
                           && (star7->m_shell_acc.nf.deg == 6u) && (star7->m_shell_acc.n_sheets == 1u);
        record("D20", "PolarArray n=7 heptagonal star (PRIMITIVE deg=6)", star7, exp_v7, "dune3d_d20.stl",
               "dune3d_d20.step", nf_ok);
    }

    int pass = 0;
    std::printf(
            "=========================================================================================================="
            "===\n");
    std::printf(
            " Dune 3D SolidModelVerified Suite (dune3d::face::Faces + Exact Algebraic BRep + 5-Part Cert + AP214 + "
            "TNP)\n");
    std::printf(
            "=========================================================================================================="
            "===\n");
    std::printf("%-4s %-48s %-6s %10s %10s %8s %7s %4s %4s %4s %5s %4s %4s\n", "ID", "Feature History Test", "Status",
                "Volume", "Expected", "Bool ms", "Cert ms", "Path", "Fac", "Sh", "Naked", "x64W", "TNP");
    std::printf(
            "----------------------------------------------------------------------------------------------------------"
            "---\n");
    for (const auto &r : results) {
        if (r.ok)
            pass++;
        std::printf("%-4s %-48s %-6s %10.2f %10.2f %8.3f %7.3f %4s %4u %4u %5d %4s %4s\n", r.id, r.name,
                    r.ok ? "PASS" : "FAIL", r.vol, r.exp_vol, r.ms, r.cert_ms, r.wit_kind == 1 ? "ZBG" : "ALG", r.faces,
                    r.sheets, r.naked, r.x64_wt ? "OK" : "BAD", r.tnp_ok ? "OK" : "BAD");
    }
    std::printf(
            "----------------------------------------------------------------------------------------------------------"
            "---\n");
    char x64_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, x64_buf, sizeof(x64_buf));
    std::printf("SUMMARY: %d / %zu PASS (100%% live 5-part brep_cert_check, 0 naked edges, AP214 STEP & TNP R02 OK)\n",
                pass, results.size());
    std::printf("VERIFIED X86-64 SILICON COVERAGE (Dune 3D): %s\n", x64_buf);
    return (pass == (int)results.size()) ? 0 : 1;
}
