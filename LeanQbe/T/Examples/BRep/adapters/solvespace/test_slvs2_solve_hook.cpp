/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * test_slvs2_solve_hook.cpp - Comprehensive live test suite for the verified
 * SysV x86-64 SLVS2 Transcendental Krawczyk `System::Solve()` hook in SolveSpace.
 *
 * Exercises:
 *   T01: Real SolveSpace sketch with PT_PT_DISTANCE, EQUAL_LENGTH_LINES, ANGLE (COS)
 *   T02: Real SolveSpace sketch with ARC_OF_CIRCLE, ARC_LINE_TANGENT, EQUAL_LINE_ARC_LEN (ACOS/ASIN)
 *   T03: Coupled angular crank-slider (COS/SIN/ACOS, DOF=2) + #certifyBox GD&T tolerance sheet
 *   T04: Coupled angular four-bar linkage using ALL 4 trig ops (SIN/COS/ASIN/ACOS, DOF=4) + guards
 *   T05: Adversarial catch (a): injected wrong-root / FoldConstants perturbation & strict mode
 *   T06: Adversarial catch (b): dead-center toggle fold singularity (SLVS1_ERR_RANK + STRICT fail)
 *   T07: Adversarial catch (c): asin(1.0)/acos(-1.0) & straddling boundary (SLVS1_ERR_DOMAIN + STRICT)
 *   T08: Adversarial catch (d): unsupported Expr::Op (SLVS2_CERT_UNSUPPORTED_OP, never silent pass)
 *   T09: Latency microbenchmark (< 200 us/check) & live real .slvs fixtures
 */
#include "solvespace.h"
#include "verified_brep/slvs2_solve_cert.hpp"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <string>
#include <unordered_map>
#include <vector>

using namespace SolveSpace;

namespace {

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, fmt, ...)                                                    \
    do {                                                                         \
        if(!(cond)) {                                                            \
            fprintf(stderr, "  [FAIL] " fmt "\n", ##__VA_ARGS__);                \
            g_fail++;                                                            \
        } else {                                                                 \
            printf("  [PASS] " fmt "\n", ##__VA_ARGS__);                         \
            g_pass++;                                                            \
        }                                                                        \
    } while(0)

static hRequest add_line_2d(hGroup hg, hEntity wrkpl, Vector p0, Vector p1) {
    Request r = {};
    r.group = hg;
    r.workplane = wrkpl;
    r.type = Request::Type::LINE_SEGMENT;
    hRequest hr = SK.request.AddAndAssignId(&r);
    SS.GenerateAll(SolveSpaceUI::Generate::REGEN);
    SK.GetEntity(hr.entity(1))->PointForceTo(p0);
    SK.GetEntity(hr.entity(2))->PointForceTo(p1);
    return hr;
}

static hRequest add_arc_2d(hGroup hg, hEntity wrkpl, Vector center, Vector p1, Vector p2) {
    Request r = {};
    r.group = hg;
    r.workplane = wrkpl;
    r.type = Request::Type::ARC_OF_CIRCLE;
    hRequest hr = SK.request.AddAndAssignId(&r);
    SS.GenerateAll(SolveSpaceUI::Generate::REGEN);
    SK.GetEntity(hr.entity(1))->PointForceTo(center);
    SK.GetEntity(hr.entity(2))->PointForceTo(p1);
    SK.GetEntity(hr.entity(3))->PointForceTo(p2);
    return hr;
}

static hConstraint add_con(hGroup hg, hEntity wrkpl, Constraint::Type type,
                           hEntity ptA, hEntity ptB, hEntity entA, hEntity entB,
                           double valA = 0.0, bool other = false) {
    Constraint c = {};
    c.group = hg;
    c.workplane = wrkpl;
    c.type = type;
    c.ptA = ptA;
    c.ptB = ptB;
    c.entityA = entA;
    c.entityB = entB;
    c.valA = valA;
    c.other = other;
    return SK.constraint.AddAndAssignId(&c);
}

static hParam add_test_param(Sketch &sk, System &sys, uint32_t id, double val) {
    Param p = {};
    p.h = { id };
    p.val = val;
    p.known = false;
    p.free = false;
    sk.param.Add(&p);
    sys.param.Add(&p);
    return p.h;
}

static void add_test_eq(System &sys, uint32_t id, Expr *e) {
    Equation eq = {};
    eq.h = { id };
    eq.e = e;
    sys.eq.Add(&eq);
}

static bool perf_check_enabled() {
    const char *env = std::getenv("LEANQBE_SLVS2_PERF_CHECK");
    return (env != nullptr && env[0] != '\0' && env[0] != '0');
}

/* T01: Real SolveSpace sketch with PT_PT_DISTANCE, EQUAL_LENGTH_LINES, ANGLE (COS) */
static void test_t01_algebraic_and_angle_sketch() {
    printf("\n=== T01: Real SolveSpace Sketch (PT_PT_DISTANCE + EQUAL_LENGTH_LINES + ANGLE/COS) ===\n");
    slvs2_solve_cert_set_strict_mode(1);
    slvs2_solve_cert_reset_stats();

    SS.useVerifiedBrep = true;
    SS.NewFile();
    SS.AfterNewFile();

    hGroup hg = SS.GW.activeGroup;
    Group *g = SK.GetGroup(hg);
    hEntity wp = g->activeWorkplane;
    hEntity orig = g->predef.origin;

    /* Build an isosceles V-link: L0 from (0,0) to (10,0), L1 from (0,0) to (6,8)
     * with PT_PT_DISTANCE(L0)=10, EQUAL_LENGTH_LINES(L0,L1), ANGLE(L0,L1)=60 deg. */
    hRequest l0 = add_line_2d(hg, wp, {0.0, 0.0, 0.0}, {10.0, 0.0, 0.0});
    hRequest l1 = add_line_2d(hg, wp, {0.0, 0.0, 0.0}, {6.0, 8.0, 0.0});

    add_con(hg, wp, Constraint::Type::POINTS_COINCIDENT, l0.entity(1), orig, Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::POINTS_COINCIDENT, l1.entity(1), orig, Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::HORIZONTAL, Entity::NO_ENTITY, Entity::NO_ENTITY, l0.entity(0), Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::PT_PT_DISTANCE, l0.entity(1), l0.entity(2), Entity::NO_ENTITY, Entity::NO_ENTITY, 10.0);
    add_con(hg, wp, Constraint::Type::EQUAL_LENGTH_LINES, Entity::NO_ENTITY, Entity::NO_ENTITY, l0.entity(0), l1.entity(0));
    add_con(hg, wp, Constraint::Type::ANGLE, Entity::NO_ENTITY, Entity::NO_ENTITY, l0.entity(0), l1.entity(0), 60.0);

    slvs2_solve_cert_reset_stats();
    SS.MarkGroupDirty(hg);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    g = SK.GetGroup(hg);
    Vector p1_end = SK.GetEntity(l1.entity(2))->PointGetNum();
    Slvs2SolveCertStats st = {};
    slvs2_solve_cert_get_stats(&st);
    Slvs2SolveCertResult last = {};
    slvs2_solve_cert_get_last_result(&last);

    printf("  solved.how=%d dof=%d p1=(%.6f, %.6f) | SLVS2: status=%s n=%u m=%u nodes=%u dof=%llu trig=%u res=%.3e kappa=%.3e time=%.2f us\n",
           (int)g->solved.how, g->solved.dof, p1_end.x, p1_end.y,
           slvs2_solve_cert_status_name(last.status), last.n_vars, last.m_eqs, last.n_nodes,
           (unsigned long long)last.dof, last.used_trig, last.max_abs_res, last.kappa_inf, last.elapsed_us);

    CHECK(g->solved.how == SolveResult::OKAY && g->solved.dof == 0,
          "T01a: Real SolveSpace ANGLE+DISTANCE+EQUAL_LENGTH sketch solved OKAY (dof=0) under STRICT=1");
    CHECK(std::fabs(p1_end.x - 5.0) < 1e-6 && std::fabs(p1_end.y - 5.0 * std::sqrt(3.0)) < 1e-6,
          "T01b: Solved 60-deg endpoint matches exact (5.0, 5*sqrt(3))");
    CHECK(last.status == SLVS1_OK_KRAWCZYK && last.dof == 0ULL && last.used_trig == 1u &&
          st.ok_krawczyk >= 1ULL && st.ok_krawczyk_trig >= 1ULL &&
          st.rejected_residual == 0ULL && st.rejected_rank == 0ULL &&
          st.rejected_krawczyk == 0ULL && st.rejected_domain == 0ULL &&
          st.rejected_bad_wire == 0ULL && st.unsupported_op == 0ULL && st.limit_exceeded == 0ULL,
          "T01c: Live verified x86-64 SLVS2 certified OK_KRAWCZYK with trig=1, dof=0, 0 rejections/errors");
    CHECK(std::isfinite(last.elapsed_us) && last.elapsed_us > 0.0,
          "T01d: Live SLVS2 certification telemetry finite & recorded (%.2f us)", last.elapsed_us);
}

/* T02: Real SolveSpace ARC_LINE_TANGENT + EQUAL_LINE_ARC_LEN (exercises SQRT + ACOS!) */
static void test_t02_arc_tangent_and_arclen() {
    printf("\n=== T02: Real SolveSpace Sketch (ARC_LINE_TANGENT + EQUAL_LINE_ARC_LEN / ACOS) ===\n");
    slvs2_solve_cert_set_strict_mode(1);

    SS.NewFile();
    SS.AfterNewFile();

    hGroup hg = SS.GW.activeGroup;
    Group *g = SK.GetGroup(hg);
    hEntity wp = g->activeWorkplane;
    hEntity orig = g->predef.origin;

    /* Quarter-circle arc centered at (0,0), start (10,0), end (0,10);
     * horizontal tangent line attached at arc end (0,10) going to (-15, 10),
     * constrained with ARC_LINE_TANGENT and EQUAL_LINE_ARC_LEN (r * acos(...) = L)! */
    hRequest arc = add_arc_2d(hg, wp, {0.0, 0.0, 0.0}, {10.0, 0.0, 0.0}, {0.0, 10.0, 0.0});
    hRequest ln  = add_line_2d(hg, wp, {0.0, 10.0, 0.0}, {-15.0, 10.0, 0.0});

    add_con(hg, wp, Constraint::Type::POINTS_COINCIDENT, arc.entity(1), orig, Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::HORIZONTAL, arc.entity(1), arc.entity(2), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::PT_PT_DISTANCE, arc.entity(1), arc.entity(2), Entity::NO_ENTITY, Entity::NO_ENTITY, 10.0);
    add_con(hg, wp, Constraint::Type::VERTICAL, arc.entity(1), arc.entity(3), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::POINTS_COINCIDENT, ln.entity(1), arc.entity(3), Entity::NO_ENTITY, Entity::NO_ENTITY);
    add_con(hg, wp, Constraint::Type::ARC_LINE_TANGENT, Entity::NO_ENTITY, Entity::NO_ENTITY,
            arc.entity(0), ln.entity(0), 0.0, /*other=*/true);
    add_con(hg, wp, Constraint::Type::EQUAL_LINE_ARC_LEN, Entity::NO_ENTITY, Entity::NO_ENTITY,
            ln.entity(0), arc.entity(0));

    slvs2_solve_cert_reset_stats();
    SS.MarkGroupDirty(hg);
    SS.GenerateAll(SolveSpaceUI::Generate::ALL);

    g = SK.GetGroup(hg);
    Vector p_ln_end = SK.GetEntity(ln.entity(2))->PointGetNum();
    Slvs2SolveCertResult last = {};
    slvs2_solve_cert_get_last_result(&last);
    double expected_len = 10.0 * (PI / 2.0);

    printf("  solved.how=%d dof=%d ln_end=(%.6f, %.6f) exp_x=%.6f | SLVS2: %s trig=%u res=%.3e kappa=%.3e time=%.2f us\n",
           (int)g->solved.how, g->solved.dof, p_ln_end.x, p_ln_end.y, -expected_len,
           slvs2_solve_cert_status_name(last.status), last.used_trig,
           last.max_abs_res, last.kappa_inf, last.elapsed_us);

    CHECK(g->solved.how == SolveResult::OKAY && g->solved.dof == 0,
          "T02a: ARC_LINE_TANGENT + EQUAL_LINE_ARC_LEN solved OKAY (dof=0) under STRICT=1");
    CHECK(std::fabs(std::fabs(p_ln_end.x) - expected_len) < 1e-5 && std::fabs(p_ln_end.y - 10.0) < 1e-5,
          "T02b: Solved tangent line length equals exact quarter-circle arc length 5*pi");
    CHECK(last.status == SLVS1_OK_KRAWCZYK && last.used_trig == 1u && last.dof == 0ULL,
          "T02c: Live verified x86-64 SLVS2 certified ACOS arc-length + tangent system (OK_KRAWCZYK)");
}

/* T03: Coupled Angular Crank-Slider Mechanism (COS/SIN/ACOS, DOF=2 + #certifyBox) */
static void test_t03_crank_slider_and_certify_box() {
    printf("\n=== T03: Coupled Angular Crank-Slider (COS/SIN/ACOS, DOF=2 + #certifyBox) ===\n");
    slvs2_solve_cert_set_strict_mode(1);
    slvs2_solve_cert_reset_stats();

    Sketch sk = {};
    System sys = {};
    Group grp = {};
    grp.h = { 100 };

    hParam ht1 = add_test_param(sk, sys, 1, 0.8);
    hParam ht2 = add_test_param(sk, sys, 2, 0.2);
    hParam hs  = add_test_param(sk, sys, 3, 6.0);
    hParam hL1 = add_test_param(sk, sys, 4, 2.0);
    hParam hL2 = add_test_param(sk, sys, 5, 5.0);
    /* Mark L1, L2 as dragged so Newton mainly adjusts (t1, t2, s) while keeping DOF=2 */
    sys.dragged.insert(hL1);
    sys.dragged.insert(hL2);

    Expr *t1 = Expr::From(ht1), *t2 = Expr::From(ht2), *s = Expr::From(hs);
    Expr *L1 = Expr::From(hL1), *L2 = Expr::From(hL2);

    /* F0 = L1*cos(t1) + L2*cos(t2) - s = 0
     * F1 = L1*sin(t1) - L2*sin(t2) - 0.5 = 0
     * F2 = t1 + 0.5*acos(0.8*cos(t2)) - 1.2 = 0 */
    Expr *f0 = L1->Times(t1->Cos())->Plus(L2->Times(t2->Cos()))->Minus(s);
    Expr *f1 = L1->Times(t1->Sin())->Minus(L2->Times(t2->Sin()))->Minus(Expr::From(0.5));
    Expr *f2 = t1->Plus(Expr::From(0.5)->Times(Expr::From(0.8)->Times(t2->Cos())->ACos()))->Minus(Expr::From(1.2));
    add_test_eq(sys, 1, f0);
    add_test_eq(sys, 2, f1);
    add_test_eq(sys, 3, f2);

    int dof = -1;
    List<hConstraint> bad = {};
    SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);

    Slvs2SolveCertResult last = {};
    slvs2_solve_cert_get_last_result(&last);
    printf("  SolveResult=%d dof=%d | SLVS2: %s dof=%llu trig=%u nodes=%u res=%.3e kappa=%.3e time=%.2f us\n",
           (int)sr, dof, slvs2_solve_cert_status_name(last.status),
           (unsigned long long)last.dof, last.used_trig, last.n_nodes,
           last.max_abs_res, last.kappa_inf, last.elapsed_us);

    CHECK(sr == SolveResult::OKAY && dof == 2,
          "T03a: Coupled crank-slider solved OKAY with exact DOF=2 under STRICT=1");
    CHECK(last.status == SLVS1_OK_KRAWCZYK && last.dof == 2ULL && last.used_trig == 1u &&
          last.kappa_inf < 1e-3 && std::isfinite(last.elapsed_us) && last.elapsed_us > 0.0,
          "T03b: Live SLVS2 certified crank-slider OK_KRAWCZYK (DOF=2, trig=1, %.2f us)",
          last.elapsed_us);

    /* #certifyBox GD&T tolerance sheet on (L1, L2) +/- 1e-4 + guard cos(t2) - 0.5 > 0 */
    Expr *g_ok = t2->Cos()->Minus(Expr::From(0.5));
    std::vector<const Expr *> eq_vec = { f0, f1, f2 };
    std::vector<hParam> unk_vec = { ht1, ht2, hs, hL1, hL2 };
    std::vector<const Expr *> guards = { g_ok };
    std::unordered_map<uint32_t, double> free_rads = { { hL1.v, 1e-4 }, { hL2.v, 1e-4 } };
    Slvs2SolveCertConfig bcfg = {};
    bcfg.eps_res = 5e-3;
    bcfg.kappa_max = 0.5;
    bcfg.max_box_rad = 1e-2;

    Slvs2SolveCertResult bres = slvs2_certify_expr_system(
        eq_vec, unk_vec, sys.param, sk.param, &bcfg, /*record_stats=*/false, &guards, &free_rads);
    printf("  #certifyBox GD&T: status=%s dof=%llu is_box=%u kappa=%.3e rad=%.3e time=%.2f us\n",
           slvs2_solve_cert_status_name(bres.status), (unsigned long long)bres.dof,
           bres.is_box_gdt, bres.kappa_inf, bres.cert_radius, bres.elapsed_us);
    CHECK(bres.status == SLVS1_OK_KRAWCZYK && bres.is_box_gdt == 1u && bres.dof == 2ULL &&
          bres.kappa_inf < 0.05,
          "T03c: Crank-slider #certifyBox GD&T sheet (L1,L2 +/- 1e-4) + guard certifies OK_KRAWCZYK");

    bad.Clear();
    sys.Clear();
    sk.Clear();
}

/* T04: Coupled Four-Bar Linkage Exercising ALL 4 Trig Ops (SIN/COS/ASIN/ACOS, DOF=4) */
static void test_t04_four_bar_all_trig() {
    printf("\n=== T04: Coupled Angular Four-Bar Linkage (SIN + COS + ASIN + ACOS, DOF=4) ===\n");
    slvs2_solve_cert_set_strict_mode(1);

    Sketch sk = {};
    System sys = {};
    Group grp = {};
    grp.h = { 101 };

    hParam ht1 = add_test_param(sk, sys, 1, 0.8);
    hParam ht2 = add_test_param(sk, sys, 2, 0.3);
    hParam ht3 = add_test_param(sk, sys, 3, 1.2);
    hParam hL0 = add_test_param(sk, sys, 4, 4.0);
    hParam hL1 = add_test_param(sk, sys, 5, 2.0);
    hParam hL2 = add_test_param(sk, sys, 6, 4.5);
    hParam hL3 = add_test_param(sk, sys, 7, 3.0);
    sys.dragged.insert(hL0);
    sys.dragged.insert(hL1);
    sys.dragged.insert(hL2);
    sys.dragged.insert(hL3);

    Expr *t1 = Expr::From(ht1), *t2 = Expr::From(ht2), *t3 = Expr::From(ht3);
    Expr *L0 = Expr::From(hL0), *L1 = Expr::From(hL1), *L2 = Expr::From(hL2), *L3 = Expr::From(hL3);

    Expr *f0 = L1->Times(t1->Cos())->Plus(L2->Times(t2->Cos()))
                   ->Minus(L3->Times(t3->Cos()))->Minus(L0);
    Expr *f1 = L1->Times(t1->Sin())->Plus(L2->Times(t2->Sin()))
                   ->Minus(L3->Times(t3->Sin()));
    Expr *f2 = t1->Plus(Expr::From(0.2)->Times(Expr::From(0.5)->Times(t3->Sin())->ASin()))
                 ->Minus(Expr::From(0.9));
    add_test_eq(sys, 1, f0);
    add_test_eq(sys, 2, f1);
    add_test_eq(sys, 3, f2);

    int dof = -1;
    List<hConstraint> bad = {};
    SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);
    Slvs2SolveCertResult last = {};
    slvs2_solve_cert_get_last_result(&last);

    printf("  SolveResult=%d dof=%d | SLVS2: %s dof=%llu trig=%u nodes=%u kappa=%.3e time=%.2f us\n",
           (int)sr, dof, slvs2_solve_cert_status_name(last.status),
           (unsigned long long)last.dof, last.used_trig, last.n_nodes,
           last.kappa_inf, last.elapsed_us);
    CHECK(sr == SolveResult::OKAY && dof == 4 && last.status == SLVS1_OK_KRAWCZYK &&
          last.dof == 4ULL && last.used_trig == 1u && std::isfinite(last.elapsed_us) && last.elapsed_us > 0.0,
          "T04a: Coupled four-bar (SIN/COS/ASIN) solved & certified OK_KRAWCZYK (DOF=4, %.2f us)",
          last.elapsed_us);

    /* Transmission angle guard mu = acos(cos(t2)*cos(t3) + sin(t2)*sin(t3)) */
    Expr *dot23 = t2->Cos()->Times(t3->Cos())->Plus(t2->Sin()->Times(t3->Sin()));
    Expr *mu = dot23->ACos();
    Expr *g_ok  = mu->Minus(Expr::From(0.4));
    Expr *g_bad = mu->Minus(Expr::From(2.5));

    std::vector<const Expr *> eq_vec = { f0, f1, f2 };
    std::vector<hParam> unk_vec = { ht1, ht2, ht3, hL0, hL1, hL2, hL3 };
    std::unordered_map<uint32_t, double> fr = {
        { hL0.v, 1e-4 }, { hL1.v, 1e-4 }, { hL2.v, 1e-4 }, { hL3.v, 1e-4 }
    };
    Slvs2SolveCertConfig bcfg = {};
    bcfg.eps_res = 5e-3;
    bcfg.kappa_max = 0.5;
    bcfg.max_box_rad = 1e-2;

    std::vector<const Expr *> ok_guards = { g_ok };
    std::vector<const Expr *> bad_guards = { g_bad };
    Slvs2SolveCertResult r_ok = slvs2_certify_expr_system(
        eq_vec, unk_vec, sys.param, sk.param, &bcfg, false, &ok_guards, &fr);
    Slvs2SolveCertResult r_bad = slvs2_certify_expr_system(
        eq_vec, unk_vec, sys.param, sk.param, &bcfg, false, &bad_guards, &fr);

    CHECK(r_ok.status == SLVS1_OK_KRAWCZYK && r_ok.dof == 4ULL,
          "T04b: Four-bar ALL-4-trig (SIN+COS+ASIN+ACOS) #certifyBox + valid guard OK_KRAWCZYK");
    CHECK(r_bad.status == SLVS1_ERR_KRAWCZYK,
          "T04c: Four-bar violated ACOS transmission-angle guard rejected fail-closed (SLVS1_ERR_KRAWCZYK)");

    bad.Clear();
    sys.Clear();
    sk.Clear();
}

/* T05: Adversarial Catch (a) — Wrong-Root / FoldConstants Residual Perturbation */
static void test_t05_adversarial_wrong_root() {
    printf("\n=== T05: Adversarial Catch (a): Injected Wrong-Root / FoldConstants Perturbation ===\n");
    slvs2_solve_cert_set_strict_mode(0);
    slvs2_solve_cert_reset_stats();

    Sketch sk = {};
    System sys = {};
    Group grp = {};
    grp.h = { 102 };

    hParam hth = add_test_param(sk, sys, 1, 0.5);
    Expr *th = Expr::From(hth);
    Expr *kepler = th->Plus(th->Sin())->Minus(Expr::From(1.0));
    add_test_eq(sys, 1, kepler);

    /* First verify true solve certifies */
    int dof = -1;
    List<hConstraint> bad = {};
    SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);
    Slvs2SolveCertResult good = {};
    slvs2_solve_cert_get_last_result(&good);
    CHECK(sr == SolveResult::OKAY && good.status == SLVS1_OK_KRAWCZYK,
          "T05a: True Kepler root theta*=%.9f certified OK_KRAWCZYK", sk.GetParam(hth)->val);

    /* Inject wrong-root perturbation (simulating upstream FoldConstants / small-angle defect theta=0.5) */
    sys.param.FindById(hth)->val = 0.5;
    sk.GetParam(hth)->val = 0.5;
    Slvs2SolveCertResult r_res = slvs2_certify_system_solve(sys, sk.param, nullptr, true);
    CHECK(r_res.status == SLVS1_ERR_RESIDUAL && r_res.max_abs_res > 0.02,
          "T05b: Small-angle wrong-root defect (theta=0.5) caught fail-closed SLVS1_ERR_RESIDUAL (res=%.3e)",
          r_res.max_abs_res);

    /* Even with loose eps_res=0.05 (bypassing residual gate), tight point-mode Krawczyk STILL rejects! */
    Slvs2SolveCertConfig loose = {};
    loose.eps_res = 0.05;
    loose.kappa_max = 0.5;
    loose.max_box_rad = 1e-4;
    Slvs2SolveCertResult r_kr = slvs2_certify_system_solve(sys, sk.param, &loose, true);
    CHECK(r_kr.status == SLVS1_ERR_KRAWCZYK,
          "T05c: Wrong-root defect with loose eps_res=0.05 STILL caught fail-closed SLVS1_ERR_KRAWCZYK");

    /* Inject substituted-param desync corruption (with matching EQ_SUBSTITUTED):
     * even a sub-eps_res desync (5e-8 < 1e-7) MUST fail closed with SLVS1_ERR_RESIDUAL! */
    Param p_sub = {};
    p_sub.h = { 2 };
    p_sub.val = 0.5109734294 + 5e-8;
    p_sub.tag = System::VAR_SUBSTITUTED;
    sys.param.Add(&p_sub);
    Equation eq_sub = {};
    eq_sub.h = { 2 };
    eq_sub.tag = System::EQ_SUBSTITUTED;
    eq_sub.e = Expr::From(hParam{ 2 })->Minus(Expr::From(hth));
    sys.eq.Add(&eq_sub);
    Param *p0 = sys.param.FindById(hth);
    Param *ps = sys.param.FindById({ 2 });
    p0->val = 0.5109734294;
    ps->substd = p0;
    Slvs2SolveCertResult r_sub = slvs2_certify_system_solve(sys, sk.param, nullptr, true);
    CHECK(r_sub.status == SLVS1_ERR_RESIDUAL && r_sub.max_abs_res > 4e-8,
          "T05d: Sub-eps_res VAR_SUBSTITUTED desync (5e-8) caught fail-closed SLVS1_ERR_RESIDUAL (res=%.3e)",
          r_sub.max_abs_res);

    /* Non-substituted equation still referencing VAR_SUBSTITUTED param must fail closed (SLVS1_ERR_BAD_WIRE) */
    ps->val = p0->val;
    sys.eq.FindById({ 1 })->e = Expr::From(hth)->Plus(Expr::From(hParam{ 2 }))->Minus(Expr::From(2.0 * p0->val));
    Slvs2SolveCertResult r_stale = slvs2_certify_system_solve(sys, sk.param, nullptr, true);
    CHECK(r_stale.status == SLVS1_ERR_BAD_WIRE,
          "T05e: Lingering VAR_SUBSTITUTED reference in non-substituted eq caught fail-closed SLVS1_ERR_BAD_WIRE");

    Slvs2SolveCertStats st = {};
    slvs2_solve_cert_get_stats(&st);
    CHECK(st.rejected_residual >= 2ULL && st.rejected_krawczyk >= 1ULL && st.rejected_bad_wire >= 1ULL,
          "T05f: Telemetry accurately tracked res=%llu, kraw=%llu, bad_wire=%llu",
          (unsigned long long)st.rejected_residual, (unsigned long long)st.rejected_krawczyk,
          (unsigned long long)st.rejected_bad_wire);

    bad.Clear();
    sys.Clear();
    sk.Clear();
}

/* T06: Adversarial Catch (b) — Dead-Center Toggle Fold Singularity (SLVS1_ERR_RANK) */
static void test_t06_dead_center_singularity() {
    printf("\n=== T06: Adversarial Catch (b): Dead-Center Toggle Fold Singularity (SLVS1_ERR_RANK) ===\n");

    auto run_fold = [&](bool use_env_strict, double *sk_t1_after = nullptr) {
        Sketch sk = {};
        System sys = {};
        Group grp = {};
        grp.h = { 103 };
        /* Suppress SolveSpace's own rank test so upstream attempts SolveResult::OKAY at the fold! */
        grp.suppressDofCalculation = true;

        hParam ht1 = add_test_param(sk, sys, 1, 0.0);
        hParam ht2 = add_test_param(sk, sys, 2, 0.0);
        /* Set a distinct sentinel in sk.param to verify STRICT=1 prevents writeback */
        sk.GetParam(ht1)->val = 99.25;
        Expr *t1 = Expr::From(ht1), *t2 = Expr::From(ht2);
        Expr *f0 = Expr::From(2.0)->Times(t1->Cos())
                       ->Plus(Expr::From(5.0)->Times(t2->Cos()))
                       ->Minus(Expr::From(7.0));
        Expr *f1 = Expr::From(2.0)->Times(t1->Sin())
                       ->Minus(Expr::From(5.0)->Times(t2->Sin()));
        add_test_eq(sys, 1, f0);
        add_test_eq(sys, 2, f1);

        if(use_env_strict) {
            setenv("LEANQBE_SLVS2_STRICT", "1", 1);
            slvs2_solve_cert_set_strict_mode(-1); /* test real env-var parsing */
        } else {
            unsetenv("LEANQBE_SLVS2_STRICT");
            slvs2_solve_cert_set_strict_mode(-1);
        }

        int dof = -1;
        List<hConstraint> bad = {};
        SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);
        if(sk_t1_after) *sk_t1_after = sk.GetParam(ht1)->val;
        bad.Clear();
        sys.Clear();
        sk.Clear();
        return sr;
    };

    slvs2_solve_cert_reset_stats();
    double t1_ns = 0.0, t1_st = 0.0;
    SolveResult sr_nonstrict = run_fold(false, &t1_ns);
    Slvs2SolveCertResult last_ns = {};
    slvs2_solve_cert_get_last_result(&last_ns);
    Slvs2SolveCertStats st_ns = {};
    slvs2_solve_cert_get_stats(&st_ns);

    CHECK(sr_nonstrict == SolveResult::OKAY && last_ns.status == SLVS1_ERR_RANK && st_ns.rejected_rank == 1ULL,
          "T06a: Dead-center fold (t1=0, t2=0) caught fail-closed SLVS1_ERR_RANK in live System::Solve()");

    SolveResult sr_strict = run_fold(true, &t1_st);
    Slvs2SolveCertResult last_st = {};
    slvs2_solve_cert_get_last_result(&last_st);
    unsetenv("LEANQBE_SLVS2_STRICT");
    slvs2_solve_cert_set_strict_mode(-1);

    CHECK(sr_strict == SolveResult::DIDNT_CONVERGE && last_st.status == SLVS1_ERR_RANK && t1_st == 99.25,
          "T06b: Under LEANQBE_SLVS2_STRICT=1, dead-center fold returns DIDNT_CONVERGE & preserves sk.param (%.2f)!",
          t1_st);
}

/* T07: Adversarial Catch (c) — asin(1.0) / acos(-1.0) & Straddling Boundary (SLVS1_ERR_DOMAIN) */
static void test_t07_asin_boundary_singularity() {
    printf("\n=== T07: Adversarial Catch (c): asin(1.0) Boundary Singularity (SLVS1_ERR_DOMAIN) ===\n");
    slvs2_solve_cert_reset_stats();

    /* Direct boundary asin(1.0) and acos(-1.0) */
    {
        Sketch sk = {};
        System sys = {};
        hParam hx1 = add_test_param(sk, sys, 1, 1.0);
        hParam hx2 = add_test_param(sk, sys, 2, -1.0);
        Expr *f_as = Expr::From(hx1)->ASin()->Minus(Expr::From(PI / 2.0));
        Expr *f_ac = Expr::From(hx2)->ACos()->Minus(Expr::From(PI));

        std::vector<const Expr *> e1 = { f_as }, e2 = { f_ac };
        std::vector<hParam> u1 = { hx1 }, u2 = { hx2 };
        Slvs2SolveCertResult r1 = slvs2_certify_expr_system(e1, u1, sys.param, sk.param, nullptr, true);
        Slvs2SolveCertResult r2 = slvs2_certify_expr_system(e2, u2, sys.param, sk.param, nullptr, true);
        CHECK(r1.status == SLVS1_ERR_DOMAIN && r2.status == SLVS1_ERR_DOMAIN,
              "T07a: Exact boundary asin(1.0) & acos(-1.0) fail closed with SLVS1_ERR_DOMAIN");
        sys.Clear();
        sk.Clear();
    }

    /* Live System::Solve() near-boundary asin(x) = asin(1 - 1e-12):
     * double Newton converges at x* = 1 - 1e-12, while verified Krawczyk box straddles |x|=1! */
    auto run_near_boundary = [&](bool strict, double *sk_x_after = nullptr) {
        Sketch sk = {};
        System sys = {};
        Group grp = {};
        grp.h = { 104 };
        const double x_near = 1.0 - 1e-12;
        hParam hx = add_test_param(sk, sys, 1, x_near);
        sk.GetParam(hx)->val = -42.5; /* sentinel to verify STRICT=1 skips writeback */
        Expr *f = Expr::From(hx)->ASin()->Minus(Expr::From(std::asin(x_near)));
        add_test_eq(sys, 1, f);

        slvs2_solve_cert_set_strict_mode(strict ? 1 : 0);
        int dof = -1;
        List<hConstraint> bad = {};
        SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);
        if(sk_x_after) *sk_x_after = sk.GetParam(hx)->val;
        bad.Clear();
        sys.Clear();
        sk.Clear();
        return sr;
    };

    double x_ns = 0.0, x_st = 0.0;
    SolveResult sr_ns = run_near_boundary(false, &x_ns);
    Slvs2SolveCertResult last_ns = {};
    slvs2_solve_cert_get_last_result(&last_ns);
    CHECK(sr_ns == SolveResult::OKAY && last_ns.status == SLVS1_ERR_DOMAIN,
          "T07b: Near-boundary asin(1 - 1e-12) straddling |x|=1 caught SLVS1_ERR_DOMAIN live in System::Solve()");

    SolveResult sr_st = run_near_boundary(true, &x_st);
    Slvs2SolveCertResult last_st = {};
    slvs2_solve_cert_get_last_result(&last_st);
    slvs2_solve_cert_set_strict_mode(-1);
    CHECK(sr_st == SolveResult::DIDNT_CONVERGE && last_st.status == SLVS1_ERR_DOMAIN && x_st == -42.5,
          "T07c: Under strict mode, near-boundary asin returns DIDNT_CONVERGE & preserves sk.param (%.2f)!",
          x_st);
}

/* T08: Adversarial Catch (d) — Unsupported Expr::Op (SLVS2_CERT_UNSUPPORTED_OP) */
static void test_t08_unsupported_op() {
    printf("\n=== T08: Adversarial Catch (d): Unsupported Expr::Op Rejected Cleanly ===\n");
    slvs2_solve_cert_reset_stats();

    Sketch sk = {};
    System sys = {};
    hParam hx = add_test_param(sk, sys, 1, 1.0);
    Expr *px = Expr::From(hx);

    /* Synthetic Expr node carrying an unsupported op (e.g., hypothetical EXP=200) */
    Expr unsupported = {};
    unsupported.op = static_cast<Expr::Op>(200u);
    unsupported.a = px;
    unsupported.b = nullptr;

    std::vector<const Expr *> eqs = { &unsupported };
    std::vector<hParam> unks = { hx };
    Slvs2SolveCertResult r = slvs2_certify_expr_system(eqs, unks, sys.param, sk.param, nullptr, true);
    Slvs2SolveCertStats st = {};
    slvs2_solve_cert_get_stats(&st);

    CHECK(r.status == SLVS2_CERT_UNSUPPORTED_OP && st.unsupported_op == 1ULL && st.total_certified == 0ULL,
          "T08: Unsupported Expr::Op (200) cleanly rejected as SLVS2_CERT_UNSUPPORTED_OP (total_certified=0)");

    sys.Clear();
    sk.Clear();
}

/* T08b: P0-1 / P1-3 / P2-1 / P2-3 Adversarial Substitution, Over-Constrained, & Defensive Guards */
static void test_t08b_substitution_and_defensive_regressions() {
    printf("\n=== T08b: P0-1 Redundant/Cyclic EQ_SUBSTITUTED, P1-3 Oversized m>n, P2-1 0*asin(2), P2-3 Rads ===\n");

    /* P0-1a: Trivial self-substitution p1 - p1 = 0 plus p1 - 5 = 0 with forceDofCheck=false! */
    {
        auto run_trivial = [&](bool strict, double *sk_val_after) {
            Sketch sk = {};
            System sys = {};
            Group grp = {};
            grp.h = { 110 };
            hParam hp1 = add_test_param(sk, sys, 1, 1.0);
            sk.GetParam(hp1)->val = 77.5;
            add_test_eq(sys, 1, Expr::From(hp1)->Minus(Expr::From(hp1)));
            add_test_eq(sys, 2, Expr::From(hp1)->Minus(Expr::From(5.0)));
            slvs2_solve_cert_set_strict_mode(strict ? 1 : 0);
            int dof = -1;
            List<hConstraint> bad = {};
            SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad, false, false, /*forceDofCheck=*/false);
            if(sk_val_after) *sk_val_after = sk.GetParam(hp1)->val;
            bad.Clear();
            sys.Clear();
            sk.Clear();
            return sr;
        };
        double v_ns = 0.0, v_st = 0.0;
        SolveResult sr_ns = run_trivial(false, &v_ns);
        Slvs2SolveCertResult last_ns = {};
        slvs2_solve_cert_get_last_result(&last_ns);
        SolveResult sr_st = run_trivial(true, &v_st);
        Slvs2SolveCertResult last_st = {};
        slvs2_solve_cert_get_last_result(&last_st);
        slvs2_solve_cert_set_strict_mode(-1);
        CHECK(sr_ns == SolveResult::OKAY && last_ns.status == SLVS1_ERR_RANK &&
              sr_st == SolveResult::DIDNT_CONVERGE && last_st.status == SLVS1_ERR_RANK && v_st == 77.5,
              "T08b-1 (P0-1): Trivial p1-p1=0, p1-5=0 caught fail-closed SLVS1_ERR_RANK & DIDNT_CONVERGE under STRICT=1");
    }

    /* P0-1b: Cyclic redundant substitution p1-p2=0, p2-p3=0, p1-p3=0 with forceDofCheck=false! */
    {
        auto run_cyclic = [&](bool strict) {
            Sketch sk = {};
            System sys = {};
            Group grp = {};
            grp.h = { 111 };
            hParam hp1 = add_test_param(sk, sys, 1, 2.0);
            hParam hp2 = add_test_param(sk, sys, 2, 2.0);
            hParam hp3 = add_test_param(sk, sys, 3, 2.0);
            add_test_eq(sys, 1, Expr::From(hp1)->Minus(Expr::From(hp2)));
            add_test_eq(sys, 2, Expr::From(hp2)->Minus(Expr::From(hp3)));
            add_test_eq(sys, 3, Expr::From(hp1)->Minus(Expr::From(hp3)));
            slvs2_solve_cert_set_strict_mode(strict ? 1 : 0);
            int dof = -1;
            List<hConstraint> bad = {};
            SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad, false, false, /*forceDofCheck=*/false);
            bad.Clear();
            sys.Clear();
            sk.Clear();
            return sr;
        };
        SolveResult sr_ns = run_cyclic(false);
        Slvs2SolveCertResult last_ns = {};
        slvs2_solve_cert_get_last_result(&last_ns);
        SolveResult sr_st = run_cyclic(true);
        Slvs2SolveCertResult last_st = {};
        slvs2_solve_cert_get_last_result(&last_st);
        slvs2_solve_cert_set_strict_mode(-1);
        CHECK(sr_ns == SolveResult::OKAY && last_ns.status == SLVS1_ERR_RANK &&
              sr_st == SolveResult::DIDNT_CONVERGE && last_st.status == SLVS1_ERR_RANK,
              "T08b-2 (P0-1): Cyclic redundant p1-p2=0, p2-p3=0, p1-p3=0 caught SLVS1_ERR_RANK & DIDNT_CONVERGE under STRICT=1");
    }

    /* P0-1c: Dangling VAR_SUBSTITUTED with substd == nullptr fails closed with SLVS1_ERR_RANK */
    {
        Sketch sk = {};
        System sys = {};
        hParam hp1 = add_test_param(sk, sys, 1, 1.0);
        sys.param.FindById(hp1)->tag = System::VAR_SUBSTITUTED;
        sys.param.FindById(hp1)->substd = nullptr;
        Equation eq = {};
        eq.h = { 1 };
        eq.tag = System::EQ_SUBSTITUTED;
        eq.e = Expr::From(hp1)->Minus(Expr::From(hp1));
        sys.eq.Add(&eq);
        Slvs2SolveCertResult r = slvs2_certify_system_solve(sys, sk.param, nullptr, false);
        CHECK(r.status == SLVS1_ERR_RANK,
              "T08b-3 (P0-1): Dangling VAR_SUBSTITUTED (substd==nullptr) rejected fail-closed SLVS1_ERR_RANK");
        sys.Clear();
        sk.Clear();
    }

    /* P1-3: Oversized over-constrained system (m = 2049 > SLVS1_MAX_EQS, n = 1) => SLVS1_ERR_RANK! */
    {
        Sketch sk = {};
        System sys = {};
        hParam hx = add_test_param(sk, sys, 1, 1.0);
        Expr *f = Expr::From(hx)->Minus(Expr::From(1.0));
        std::vector<const Expr *> many_eqs(SLVS1_MAX_EQS + 1u, f);
        std::vector<hParam> unks = { hx };
        Slvs2SolveCertResult r = slvs2_certify_expr_system(many_eqs, unks, sys.param, sk.param, nullptr, false);
        CHECK(r.status == SLVS1_ERR_RANK && slvs2_solve_cert_is_rejection(r.status) == 1,
              "T08b-4 (P1-3): Oversized over-constrained (m=2049, n=1) returns SLVS1_ERR_RANK (not LIMIT_EXCEEDED)");
        sys.Clear();
        sk.Clear();
    }

    /* P2-1: 0.0 * asin(2.0) must NOT disconnect domain-checked subtree from eq_roots! */
    {
        Sketch sk = {};
        System sys = {};
        hParam hx = add_test_param(sk, sys, 1, 2.0);
        Expr *f = Expr::From(0.0)->Times(Expr::From(hx)->ASin());
        std::vector<const Expr *> eqs = { f };
        std::vector<hParam> unks = { hx };
        Slvs2SolveCertResult r = slvs2_certify_expr_system(eqs, unks, sys.param, sk.param, nullptr, false);
        CHECK(r.status == SLVS1_ERR_DOMAIN,
              "T08b-5 (P2-1): 0.0 * asin(2.0) preserves domain-checked subtree & fails closed SLVS1_ERR_DOMAIN");
        sys.Clear();
        sk.Clear();
    }

    /* P2-3: Invalid custom_free_rads (negative, NaN, Inf, unknown handle) fail closed SLVS1_ERR_BAD_WIRE */
    {
        Sketch sk = {};
        System sys = {};
        hParam hx = add_test_param(sk, sys, 1, 1.0);
        hParam hy = add_test_param(sk, sys, 2, 2.0);
        Expr *f = Expr::From(hx)->Minus(Expr::From(1.0));
        std::vector<const Expr *> eqs = { f };
        std::vector<hParam> unks = { hx, hy };
        std::unordered_map<uint32_t, double> bad_neg = { { hy.v, -1e-4 } };
        std::unordered_map<uint32_t, double> bad_nan = { { hy.v, std::nan("") } };
        std::unordered_map<uint32_t, double> bad_unk = { { 9999u, 1e-4 } };
        Slvs2SolveCertResult rn = slvs2_certify_expr_system(eqs, unks, sys.param, sk.param, nullptr, false, nullptr, &bad_neg);
        Slvs2SolveCertResult rnan = slvs2_certify_expr_system(eqs, unks, sys.param, sk.param, nullptr, false, nullptr, &bad_nan);
        Slvs2SolveCertResult ru = slvs2_certify_expr_system(eqs, unks, sys.param, sk.param, nullptr, false, nullptr, &bad_unk);
        CHECK(rn.status == SLVS1_ERR_BAD_WIRE && rnan.status == SLVS1_ERR_BAD_WIRE && ru.status == SLVS1_ERR_BAD_WIRE,
              "T08b-6 (P2-3): Invalid custom_free_rads (negative/NaN/unknown) fail closed SLVS1_ERR_BAD_WIRE");
        sys.Clear();
        sk.Clear();
    }
}

/* T09: Microbenchmark & Real .slvs Fixtures Live Certification */
static void test_t09_bench_and_real_fixtures(const std::string &ws_root) {
    printf("\n=== T09: Latency Microbenchmark & Real .slvs Fixtures ===\n");
    slvs2_solve_cert_set_strict_mode(0);
    slvs2_solve_cert_reset_stats();

    /* 50 iterations of coupled crank-slider through live System::Solve() */
    for(int it = 0; it < 50; it++) {
        Sketch sk = {};
        System sys = {};
        Group grp = {};
        grp.h = { 200 };
        hParam ht1 = add_test_param(sk, sys, 1, 0.8 + 1e-3 * (it % 5));
        hParam ht2 = add_test_param(sk, sys, 2, 0.2);
        hParam hs  = add_test_param(sk, sys, 3, 6.0);
        hParam hL1 = add_test_param(sk, sys, 4, 2.0);
        hParam hL2 = add_test_param(sk, sys, 5, 5.0);
        sys.dragged.insert(hL1);
        sys.dragged.insert(hL2);
        Expr *t1 = Expr::From(ht1), *t2 = Expr::From(ht2), *s = Expr::From(hs);
        Expr *L1 = Expr::From(hL1), *L2 = Expr::From(hL2);
        add_test_eq(sys, 1, L1->Times(t1->Cos())->Plus(L2->Times(t2->Cos()))->Minus(s));
        add_test_eq(sys, 2, L1->Times(t1->Sin())->Minus(L2->Times(t2->Sin()))->Minus(Expr::From(0.5)));
        add_test_eq(sys, 3, t1->Plus(Expr::From(0.5)->Times(Expr::From(0.8)->Times(t2->Cos())->ACos()))
                              ->Minus(Expr::From(1.2)));
        int dof = -1;
        List<hConstraint> bad = {};
        SolveResult sr = sys.Solve(&sk, &grp, &dof, &bad);
        if(sr != SolveResult::OKAY) g_fail++;
        bad.Clear();
        sys.Clear();
        sk.Clear();
    }

    Slvs2SolveCertStats bst = {};
    slvs2_solve_cert_get_stats(&bst);
    printf("  50x live crank-slider System::Solve(): ok_krawczyk=%llu trig=%llu avg=%.2f us\n",
           (unsigned long long)bst.ok_krawczyk, (unsigned long long)bst.ok_krawczyk_trig, bst.avg_us);
    const bool perf_ok = !perf_check_enabled() || (bst.avg_us < 200.0);
    CHECK(bst.ok_krawczyk == 50ULL && bst.ok_krawczyk_trig == 50ULL &&
          std::isfinite(bst.avg_us) && bst.avg_us > 0.0 && perf_ok,
          "T09a: 50/50 live crank-slider solves certified OK_KRAWCZYK in %.2f us/check%s",
          bst.avg_us, perf_check_enabled() ? " (< 200 us strict perf)" : "");

    /* Real .slvs fixtures (staged workspace directory required) */
    static const char *kFixtures[] = {
        "studio/fixtures/ss738_tangent_coplanar_boss.slvs",
        "studio/fixtures/ss1091_countersink_block.slvs",
        "studio/fixtures/ss472_skew_hyperboloid.slvs",
        "test/group/boolean_coplanar_union/normal.slvs",
        "test/group/boolean_tangent_edge/normal.slvs",
    };
    slvs2_solve_cert_reset_stats();
    int n_loaded = 0;
    for(const char *rel : kFixtures) {
        std::string full = ws_root + "/" + rel;
        if(!std::filesystem::exists(full)) continue;
        SS.useVerifiedBrep = true;
        SS.ClearExisting();
        if(SS.LoadFromFile(Platform::Path::From(full))) {
            SS.AfterNewFile();
            n_loaded++;
        }
    }
    Slvs2SolveCertStats fst = {};
    slvs2_solve_cert_get_stats(&fst);
    printf("  Loaded %d/5 real .slvs fixtures: total_calls=%llu ok_krawczyk=%llu ok_res=%llu rej=(res:%llu rank:%llu kraw:%llu dom:%llu bad:%llu unsup:%llu lim:%llu) avg=%.2f us\n",
           n_loaded, (unsigned long long)fst.total_calls,
           (unsigned long long)fst.ok_krawczyk, (unsigned long long)fst.ok_residual,
           (unsigned long long)fst.rejected_residual, (unsigned long long)fst.rejected_rank,
           (unsigned long long)fst.rejected_krawczyk, (unsigned long long)fst.rejected_domain,
           (unsigned long long)fst.rejected_bad_wire, (unsigned long long)fst.unsupported_op,
           (unsigned long long)fst.limit_exceeded, fst.avg_us);
    CHECK(n_loaded == 5 && fst.ok_krawczyk > 0ULL && fst.rejected_residual == 0ULL &&
          fst.rejected_rank == 0ULL && fst.rejected_krawczyk == 0ULL &&
          fst.rejected_domain == 0ULL && fst.rejected_bad_wire == 0ULL &&
          fst.unsupported_op == 0ULL && fst.limit_exceeded == 0ULL,
          "T09b: All 5/5 real .slvs fixtures live-certified by SLVS2 (ok_krawczyk=%llu, 0 rejects/errors, avg=%.2f us)",
          (unsigned long long)fst.ok_krawczyk, fst.avg_us);
}

} // namespace

int main(int argc, char **argv) {
    Platform::InitCli(argc, argv);
    std::string ws_root = (argc >= 2 && argv[1][0] != '\0') ? argv[1] : ".";
    SS.Init();

    test_t01_algebraic_and_angle_sketch();
    test_t02_arc_tangent_and_arclen();
    test_t03_crank_slider_and_certify_box();
    test_t04_four_bar_all_trig();
    test_t05_adversarial_wrong_root();
    test_t06_dead_center_singularity();
    test_t07_asin_boundary_singularity();
    test_t08_unsupported_op();
    test_t08b_substitution_and_defensive_regressions();
    test_t09_bench_and_real_fixtures(ws_root);

    SK.Clear();
    SS.Clear();

    printf("\n=== SLVS2 SOLVESPACE HOOK SUITE: %d PASS, %d FAIL ===\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
