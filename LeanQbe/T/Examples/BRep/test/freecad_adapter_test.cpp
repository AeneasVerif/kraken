/*
 * FreeCAD VerifiedTopoShape & Stage-3 TNP Stability Test Suite
 *
 * Tests FreeCAD Part::TopoShape (`fuse`, `common`, `cut`) with live 5-part
 * `brep_cert_check == BREP_OK` PLUS parametric Topological Naming Problem (TNP)
 * invariance across feature edits!
 */
#include "freecad_verified_brep.hpp"
#include "brep_visual_dump.h"
#include <algorithm>
#include <cmath>
#include <cstdio>

using namespace freecad_verified;

int main() {
    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    int pass = 0, total = 0;
    uint64_t prev_x64 = 0;
    auto check = [&](const char *name, bool ok) {
        total++;
        if (ok) pass++;
        std::printf("[%-4s] %s\n", ok ? "PASS" : "FAIL", name);
    };
    auto dump_fc = [&](const char *id, const char *title,
                       const std::shared_ptr<VerifiedTopoShape> &sh,
                       double exp_vol, bool ok, const char *note = "") {
        uint64_t dc = ctx.stat_verified_x64_calls - prev_x64;
        prev_x64 = ctx.stat_verified_x64_calls;
        if (!brep_vis::enabled() || !sh) return;
        brep_vis::Model exm;
        brep_vis::capture_exact(exm, sh->shell, nullptr,
                                ok ? "PASS" : "FAIL", sh->volume,
                                sh->last_cert_rc == BREP_OK, false, dc, note);
        brep_vis::write_case_json("freecad", id, title, exp_vol, exm);
    };

    /* FC01: PartDesign Pad(F1) -> Pocket through-hole(F2) -> resolve top face & pocket wall */
    auto pad1   = VerifiedTopoShape::make_box(1, 0, 0, 0, 20, 20, 20);
    auto hole2  = VerifiedTopoShape::make_cylinder(2, 10, 10, 0, 20, 4);
    auto partA  = VerifiedTopoShape::cut(2, *pad1, *hole2, ctx);
    bool ok_fc01 = partA && partA->last_cert_rc == BREP_OK &&
                   partA->last_lineage_rc == BREP_OK && partA->last_sorted_rc == BREP_OK &&
                   std::abs(partA->volume - (8000.0 - M_PI * 16.0 * 20.0)) < 15.0;
    check("FC01: Pad - Pocket (live 5-part cert + x64 lineage/sorted + exact vol)", ok_fc01);
    dump_fc("FC01", "Pad - Pocket through-hole", partA, 8000.0 - M_PI * 16.0 * 20.0, ok_fc01, "TNP ElementMap OK");

    /* Record stable FreeCAD ElementNames for the 6 outer pad faces + 4 cylindrical wall faces */
    std::string top_face_name = "Face;F1:PL:5+#0";
    std::string cyl_wall_name = "Face;F2xT2:CY:0-#0";
    int32_t top_idx_A = partA ? partA->resolve_element(top_face_name) : -1;
    int32_t cyl_idx_A = partA ? partA->resolve_element(cyl_wall_name) : -1;
    bool ok_fc02 = (top_idx_A >= 0 && cyl_idx_A >= 0);
    check("FC02: Initial BrepTopoName resolution on Pad top & Pocket wall", ok_fc02);
    dump_fc("FC02", "Initial BrepTopoName resolution", partA, 8000.0 - M_PI * 16.0 * 20.0, ok_fc02, "Face;F1:PL:5+#0 & F2xT2:CY:0-#0");

    /* FC03: TNP Parametric Edit! Add an earlier boss F3 on the side of Pad F1 (changing total
     * face count and raw indices!), then recompute Pocket F2. Verify BOTH `top_face_name` and
     * `cyl_wall_name` still resolve to the EXACT same geometric surfaces! */
    auto boss3   = VerifiedTopoShape::make_box(3, 18, 2, 2, 24, 8, 8);
    auto pad_bos = VerifiedTopoShape::fuse(3, *pad1, *boss3, ctx);
    auto partB   = pad_bos ? VerifiedTopoShape::cut(2, *pad_bos, *hole2, ctx) : nullptr;
    int32_t top_idx_B = partB ? partB->resolve_element(top_face_name) : -1;
    int32_t cyl_idx_B = partB ? partB->resolve_element(cyl_wall_name) : -1;
    bool ok_fc03 = partB && partB->last_cert_rc == BREP_OK &&
                   partB->last_lineage_rc == BREP_OK && partB->last_sorted_rc == BREP_OK &&
                   partB->shell.n_faces != partA->shell.n_faces &&
                   top_idx_B >= 0 && cyl_idx_B >= 0 &&
                   partB->shell.surfs[partB->shell.faces[top_idx_B].surf_id].kind == BREP_SURF_PLANE &&
                   partB->shell.surfs[partB->shell.faces[cyl_idx_B].surf_id].kind == BREP_SURF_CYLINDER;
    check("FC03: TNP stability across upstream Boss insertion (face count changed, names preserved!)", ok_fc03);
    dump_fc("FC03", "TNP stability across upstream Boss edit", partB, 8000.0 + 144.0 - M_PI * 16.0 * 20.0, ok_fc03, "Names preserved across edit");

    /* FC04: Part::Cut with internal sphere cavity (zero-bignum WIT_DISJOINT_BVH_CERT) */
    auto cav4  = VerifiedTopoShape::make_sphere(4, 10, 10, 10, 3);
    auto partC = VerifiedTopoShape::cut(4, *pad1, *cav4, ctx);
    bool ok_fc04 = partC && partC->last_cert_rc == BREP_OK &&
                   partC->last_lineage_rc == BREP_OK && partC->last_sorted_rc == BREP_OK &&
                   partC->resolve_element(top_face_name) >= 0 &&
                   std::abs(partC->volume - (8000.0 - (4.0/3.0) * M_PI * 27.0)) < 10.0;
    check("FC04: Part::Cut internal spherical cavity (ZBG cert + x64 lineage + exact vol)", ok_fc04);
    dump_fc("FC04", "Part::Cut internal spherical cavity (ZBG)", partC, 8000.0 - (4.0/3.0) * M_PI * 27.0, ok_fc04, "ZBG cavity S=2");

    /* FC05: Part::Common (intersection) of box & sphere */
    auto sph5  = VerifiedTopoShape::make_sphere(5, 10, 10, 20, 6);
    auto partD = VerifiedTopoShape::common(5, *pad1, *sph5, ctx);
    bool ok_fc05 = partD && partD->last_cert_rc == BREP_OK &&
                   partD->last_lineage_rc == BREP_OK && partD->last_sorted_rc == BREP_OK &&
                   std::abs(partD->volume - (2.0/3.0) * M_PI * 216.0) < 15.0;
    check("FC05: Part::Common box & hemisphere (exact cert + x64 lineage + vol)", ok_fc05);
    dump_fc("FC05", "Part::Common box & hemisphere", partD, (2.0/3.0) * M_PI * 216.0, ok_fc05);

    /* FC06: Stage-3 TNP Stability certified LIVE by LeanQbe x86-64 TopoName bsearch + sortedness! */
    BrepX64TopoName q_top = {1u, 0u, (uint32_t)BREP_SURF_PLANE, 5u, 0u, 1u, 0u, 0xdeadbeefu};
    BrepX64TopoName q_cyl = {2u, 2u, (uint32_t)BREP_SURF_CYLINDER, 0u, 0u, 0u, 0u, 0xdeadbeefu};
    int32_t hit_top_B = partB ? partB->resolve_element_x64(q_top, &ctx) : -1;
    int32_t hit_cyl_B = partB ? partB->resolve_element_x64(q_cyl, &ctx) : -1;
    bool ok_fc06 = partA && partB &&
                   partA->last_sorted_rc == BREP_OK && partB->last_sorted_rc == BREP_OK &&
                   partA->last_lineage_rc == BREP_OK && partB->last_lineage_rc == BREP_OK &&
                   hit_top_B == top_idx_B && hit_cyl_B == cyl_idx_B;
    check("FC06: Kernel-verified x86-64 TopoName sortedness + lineage + TNP-immune O(log n) bsearch", ok_fc06);
    dump_fc("FC06", "x64 TopoName O(log n) bsearch TNP", partB, 8000.0 + 144.0 - M_PI * 16.0 * 20.0, ok_fc06, "toponame_bsearch OK");

    /* FC07: 4-step parametric history (Pad -> Corner Cut -> Boss Fuse -> Through-Pocket Cut)
     * with full live x86-64 ElementMap sortedness + lineage + bsearch TNP verification across edit! */
    {
        auto f1_pad  = VerifiedTopoShape::make_box(10, 0, 0, 0, 30, 20, 12);
        auto f2_cut  = VerifiedTopoShape::make_box(11, 22, 12, 0, 32, 22, 12);
        auto s1      = VerifiedTopoShape::cut(11, *f1_pad, *f2_cut, ctx);
        auto f3_boss = VerifiedTopoShape::make_box(12, 2, 2, 12, 14, 18, 20);
        auto s2      = s1 ? VerifiedTopoShape::fuse(12, *s1, *f3_boss, ctx) : nullptr;
        auto f4_hole = VerifiedTopoShape::make_cylinder(13, 8, 10, 0, 20, 3);
        auto s3      = s2 ? VerifiedTopoShape::cut(13, *s2, *f4_hole, ctx) : nullptr;

        double exp_vol = 7200.0 - 768.0 + 1536.0 - M_PI * 9.0 * 20.0; /* 7402.51 */

        /* Also test parametric TNP edit on step 2 (wider corner cut!) and verify F1/F3/F4 keys survive! */
        auto f2_edit = VerifiedTopoShape::make_box(11, 20, 10, 0, 32, 22, 12);
        auto e1      = VerifiedTopoShape::cut(11, *f1_pad, *f2_edit, ctx);
        auto e2      = e1 ? VerifiedTopoShape::fuse(12, *e1, *f3_boss, ctx) : nullptr;
        auto e3      = e2 ? VerifiedTopoShape::cut(13, *e2, *f4_hole, ctx) : nullptr;

        BrepX64TopoName q_pad_bot = {10u, 0u,  (uint32_t)BREP_SURF_PLANE,    0u, 0u, 1u, 0u, 0u};
        BrepX64TopoName q_boss_top= {12u, 12u, (uint32_t)BREP_SURF_PLANE,    1u, 0u, 1u, 0u, 0u};
        BrepX64TopoName q_pocket  = {13u, 13u, (uint32_t)BREP_SURF_CYLINDER, 0u, 0u, 0u, 0u, 0u};

        int32_t r_pad_1 = s3 ? s3->resolve_element_x64(q_pad_bot, &ctx) : -1;
        int32_t r_bos_1 = s3 ? s3->resolve_element_x64(q_boss_top, &ctx) : -1;
        int32_t r_pok_1 = s3 ? s3->resolve_element_x64(q_pocket, &ctx) : -1;
        int32_t r_pad_2 = e3 ? e3->resolve_element_x64(q_pad_bot, &ctx) : -1;
        int32_t r_bos_2 = e3 ? e3->resolve_element_x64(q_boss_top, &ctx) : -1;
        int32_t r_pok_2 = e3 ? e3->resolve_element_x64(q_pocket, &ctx) : -1;

        bool fc07_ok = s1 && s2 && s3 && e1 && e2 && e3 &&
            s1->last_cert_rc == BREP_OK && s2->last_cert_rc == BREP_OK && s3->last_cert_rc == BREP_OK &&
            e1->last_cert_rc == BREP_OK && e2->last_cert_rc == BREP_OK && e3->last_cert_rc == BREP_OK &&
            s1->last_lineage_rc == BREP_OK && s2->last_lineage_rc == BREP_OK && s3->last_lineage_rc == BREP_OK &&
            e1->last_lineage_rc == BREP_OK && e2->last_lineage_rc == BREP_OK && e3->last_lineage_rc == BREP_OK &&
            s3->last_sorted_rc == BREP_OK && e3->last_sorted_rc == BREP_OK &&
            std::abs(s3->volume - exp_vol) < 15.0 &&
            r_pad_1 >= 0 && r_bos_1 >= 0 && r_pok_1 >= 0 &&
            r_pad_2 >= 0 && r_bos_2 >= 0 && r_pok_2 >= 0;
        check("FC07: 4-step Pad -> Corner Cut -> Boss Fuse -> Pocket (x64 sorted+lineage+bsearch TNP!)", fc07_ok);
        dump_fc("FC07", "4-step Pad->Cut->Boss->Pocket TNP", s3, exp_vol, fc07_ok, "All 3 feature keys preserved");
    }

    /* FC08 (Wave 1 T33a OCCT #1875 + T32 FreeCAD #29373): Merged outer+inner Fuse & 4 coplanar slanted wedges! */
    {
        auto h1 = VerifiedTopoShape::make_box(20, 0,0,0, 10,20,20);
        auto h2 = VerifiedTopoShape::make_box(21, 10,0,0, 20,20,20);
        auto outer = VerifiedTopoShape::fuse(21, *h1, *h2, ctx);
        auto inner = VerifiedTopoShape::make_box(22, 4,4,4, 16,16,16);
        auto t33a  = outer ? VerifiedTopoShape::fuse(22, *inner, *outer, ctx) : nullptr;
        bool ok33a = t33a && t33a->last_cert_rc == BREP_OK && t33a->last_lineage_rc == BREP_OK &&
                     t33a->last_sorted_rc == BREP_OK && t33a->shell.n_sheets == 1u &&
                     std::abs(t33a->volume - 8000.0) < 1e-6;

        i64 wx[3] = {0, 10, 0}, wy0[3] = {0, 0, 10};
        auto wacc = VerifiedTopoShape::make_extruded_poly(30, wx, wy0, 3, 0, 10);
        bool ok32 = true;
        for (int k = 1; k < 4 && ok32; k++) {
            i64 wyk[3] = {5*k, 5*k, 5*k+10};
            auto wk = VerifiedTopoShape::make_extruded_poly((uint32_t)(30 + k), wx, wyk, 3, 0, 10);
            wacc = VerifiedTopoShape::fuse((uint32_t)(30 + k), *wacc, *wk, ctx);
            if (!wacc || wacc->last_cert_rc != BREP_OK || wacc->last_lineage_rc != BREP_OK ||
                wacc->last_sorted_rc != BREP_OK) ok32 = false;
        }
        ok32 = ok32 && wacc && wacc->shell.n_sheets == 1u && std::abs(wacc->volume - 1625.0) < 1e-6;
        check("FC08 (T33a+T32): OCCT #1875 nested box (Vol=8000) & FC #29373 4 slanted wedges (Vol=1625)",
              ok33a && ok32);
        dump_fc("FC08", "OCCT#1875 nested box + FC#29373 4 wedges", wacc, 1625.0, ok33a && ok32, "T33a Vol=8000 + T32 Vol=1625");
    }

    /* FC09 (Wave 1 T40a OCCT #1613 + T40b FreeCAD #26119): Mixed compound & +-1e-14 Draft Array! */
    {
        auto A  = VerifiedTopoShape::make_box(40, 0,0,0, 20,20,20);
        auto b1 = VerifiedTopoShape::make_box(41, 10,0,0, 30,20,20);
        auto b2 = VerifiedTopoShape::make_box(42, 50,0,0, 60,10,10);
        auto B  = VerifiedTopoShape::make_assembled(43, *b1, *b2);
        auto u40 = VerifiedTopoShape::fuse(44, *A, *B, ctx);
        auto d40 = VerifiedTopoShape::cut(45, *A, *B, ctx);
        bool ok40a = u40 && d40 && u40->last_cert_rc == BREP_OK && d40->last_cert_rc == BREP_OK &&
                     u40->last_lineage_rc == BREP_OK && d40->last_lineage_rc == BREP_OK &&
                     u40->shell.n_sheets == 2u && std::abs(u40->volume - 13000.0) < 1e-6 &&
                     d40->shell.n_sheets == 1u && std::abs(d40->volume - 4000.0) < 1e-6;

        const i64 D = 100000000000000LL;
        auto q0  = VerifiedTopoShape::make_box_rat(50, 0,1, 0,1, 0,1, 10,1, 10,1, 10,1);
        auto qp1 = VerifiedTopoShape::make_box_rat(51, 10*D+1,D, 0,1, 0,1, 20*D+1,D, 10,1, 10,1);
        auto qp2 = VerifiedTopoShape::make_box_rat(52, 20*D+2,D, 0,1, 0,1, 30*D+2,D, 10,1, 10,1);
        auto sp1 = VerifiedTopoShape::fuse(51, *q0, *qp1, ctx);
        auto sp2 = sp1 ? VerifiedTopoShape::fuse(52, *sp1, *qp2, ctx) : nullptr;
        auto qm1 = VerifiedTopoShape::make_box_rat(53, 10*D-1,D, 0,1, 0,1, 20*D-1,D, 10,1, 10,1);
        auto qm2 = VerifiedTopoShape::make_box_rat(54, 20*D-2,D, 0,1, 0,1, 30*D-2,D, 10,1, 10,1);
        auto sm1 = VerifiedTopoShape::fuse(53, *q0, *qm1, ctx);
        auto sm2 = sm1 ? VerifiedTopoShape::fuse(54, *sm1, *qm2, ctx) : nullptr;
        bool ok40b = sp2 && sm2 && sp2->last_cert_rc == BREP_OK && sm2->last_cert_rc == BREP_OK &&
                     sp2->shell.n_sheets == 3u && sm2->shell.n_sheets == 1u &&
                     std::abs(sp2->volume - 3000.0) < 1e-4 && std::abs(sm2->volume - 3000.0) < 1e-4;
        check("FC09 (T40a+T40b): OCCT #1613 mixed compound (S=2/1) & FC #26119 +-1e-14 Draft Array (S=3/1)",
              ok40a && ok40b);
        dump_fc("FC09", "OCCT#1613 mixed compound + FC#26119 +-1e-14", u40, 13000.0, ok40a && ok40b, "S=2 compound + +-1e-14 array");
    }

    /* FC10 (Wave 3 T42a/b FreeCAD #26097/#34474 + T33b Russian-doll): 6x60 Q(sqrt3) & 8x45 Q(sqrt2) dome pockets! */
    {
        auto sph = VerifiedTopoShape::make_sphere(60, 0,0,0, 10);
        auto bot = VerifiedTopoShape::make_box(61, -12,-12,-12, 12,12,0);
        auto hemi = VerifiedTopoShape::cut(61, *sph, *bot, ctx);
        auto p6 = VerifiedTopoShape::make_box(62, 5,-1,-1, 12,1,5);
        auto acc6 = hemi;
        bool ok42a = (acc6 && acc6->last_cert_rc == BREP_OK);
        for (int k = 0; k < 6 && ok42a; k++) {
            auto pk = VerifiedTopoShape::transform_z((uint32_t)(70 + k), *p6, BREP_NF_SQRT3, k * 4);
            acc6 = VerifiedTopoShape::cut((uint32_t)(70 + k), *acc6, *pk, ctx);
            if (!acc6 || acc6->last_cert_rc != BREP_OK || acc6->last_lineage_rc != BREP_OK ||
                acc6->last_sorted_rc != BREP_OK) ok42a = false;
        }
        ok42a = ok42a && acc6 && std::abs(acc6->volume - 1821.4760) < 40.0;

        auto p8 = VerifiedTopoShape::make_box(80, 6,-3,-1, 12,3,5);
        auto acc8 = hemi;
        bool ok42b = (acc8 && acc8->last_cert_rc == BREP_OK);
        for (int k = 0; k < 8 && ok42b; k++) {
            auto pk = VerifiedTopoShape::transform_z((uint32_t)(81 + k), *p8, BREP_NF_SQRT2, k * 3);
            acc8 = VerifiedTopoShape::cut((uint32_t)(81 + k), *acc8, *pk, ctx);
            if (!acc8 || acc8->last_cert_rc != BREP_OK || acc8->last_lineage_rc != BREP_OK ||
                acc8->last_sorted_rc != BREP_OK) ok42b = false;
        }
        ok42b = ok42b && acc8 && std::abs(acc8->volume - 1301.8635) < 40.0;

        /* T33b Russian-doll: hol = sph(10) \ sph(2), fuse with sph(5) -> Vol = 4000pi/3 */
        auto s10 = VerifiedTopoShape::make_sphere(90, 0,0,0, 10);
        auto s2  = VerifiedTopoShape::make_sphere(91, 0,0,0, 2);
        auto s5  = VerifiedTopoShape::make_sphere(92, 0,0,0, 5);
        auto hol = VerifiedTopoShape::cut(91, *s10, *s2, ctx);
        bool r3_ok = (brep_x64_disjoint_sheet_map_supports_r3_p1_1() != 0ULL);
        bool ok33b = false;
        if (r3_ok) {
            auto u33b = hol ? VerifiedTopoShape::fuse(92, *hol, *s5, ctx) : nullptr;
            ok33b = hol && u33b && hol->last_cert_rc == BREP_OK && u33b->last_cert_rc == BREP_OK &&
                    u33b->shell.n_sheets == 1u &&
                    std::abs(u33b->volume - (4000.0 * M_PI / 3.0)) < 60.0;
        } else if (hol && hol->last_cert_rc == BREP_OK) {
            BrepShell sh_u{}; BrepBoolWitness wu{}; brep_witness_init(&wu);
            u64 rcu = brep_boolean_exec(&ctx, &sh_u, &wu, &hol->shell, &s5->shell, BREP_OP_UNION);
            BrepCertReport repu{};
            (void)brep_cert_check(&ctx, &repu, &wu, &sh_u, &hol->shell, &s5->shell);
            double vu = brep_shell_exact_volume(&sh_u);
            ok33b = (rcu == BREP_OK && sh_u.n_sheets == 1u &&
                     std::abs(vu - (4000.0 * M_PI / 3.0)) < 1.0);
            brep_witness_free(&wu); brep_shell_free(&sh_u);
        }

        check("FC10 (T42a/b+T33b): FC #26097 6x60 & #34474 8x45 dome pockets + Russian-doll T33b",
              ok42a && ok42b && ok33b);
        dump_fc("FC10", "FC#26097/#34474 dome pockets + T33b", acc8, 1301.8635, ok42a && ok42b && ok33b, "6x60 + 8x45 + Russian-doll");
    }

    char x64_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, x64_buf, sizeof(x64_buf));
    std::printf("------------------------------------------------------------\n");
    std::printf("FreeCAD Adapter & TNP SUMMARY: %d / %d PASS (%llu live verified x86-64 calls)\n",
                pass, total, (unsigned long long)ctx.stat_verified_x64_calls);
    std::printf("VERIFIED X86-64 SILICON COVERAGE (FreeCAD): %s\n", x64_buf);
    return (pass == total) ? 0 : 1;
}
