// Suite 3 — Inductive & Mutual/Nested Inductive Grammar + Mutation Fuzzer
// Target: >= 600 declarations (positive grammar + 5-flag/7-flag matrix + mutual + nested +
// adversarial mutations) tested via `diff_add_decl` against live upstream 4.38.0 `libleanshared.so`
// checking verdict + ALL ConstantInfo fields/flags + exact Kernel.Exception tag + live_objs == 0!

#include "diff_fuzz_438_common.hpp"

namespace {

static std::string mk_id(const char* prefix, uint32_t& ctr) {
  return std::string(prefix) + "_" + std::to_string(++ctr);
}

} // namespace

SuiteStats run_suite3_inductive(FkPool& pool, const LObj& init_env, uint64_t seed) {
  SuiteStats st;
  st.name = "Suite3_Inductive";
  double t0 = mono_sec();
  Rng rng(seed ^ 0x3333444455556666ULL);
  uint32_t uid = 0;

  LObj kenv = kenv_of_env(init_env);
  LObj natT = L::cnst("Nat");
  LObj boolT = L::cnst("Bool");
  LObj prop = L::prop();
  LObj type0 = L::type0();
  LObj type1 = L::type1();
  LObj lu = L::lvl_param("u");
  LObj lv = L::lvl_param("v");
  LObj typeU = L::sort(L::lvl_succ(lu));
  LObj sortU = L::sort(lu);
  LObj sortV = L::sort(lv);

  // Add a custom container `FuzzBox (A : Type u) : Type u` into a scratch kenv for nested tests
  LObj kenv_box = kenv;
  {
    LObj it = L::mk_ind_type(
        "FuzzBox",
        L::pi("A", typeU, typeU),
        {L::mk_ctor("FuzzBox.mk",
                    L::pi("A", typeU, L::pi("a", L::bvar(0),
                      L::app(L::cnst("FuzzBox", {lu}), L::bvar(1)))))},
        false, false, true, true, true);
    bool ok = false;
    LObj next = diff_add_decl(pool, st, "S3_setup_FuzzBox", kenv_box,
                              L::decl_induct({L::nm("u")}, 1, {it}), 0, 1024, nullptr, &ok);
    if (ok && next.get()) kenv_box = next;
  }

  // ---- Part 1: Full 32-combination 5-flag InductiveType matrix across 7 canonical shapes (224 cases!) ----
  // Tests exact upstream 4.38.0 validation/computation of (isImpredicative, isK, hasProjections,
  // hasEta, hasLargeElim) and resulting 7-flag InductiveVal parity!
  for (int shape = 0; shape < 7; shape++) {
    for (uint32_t mask = 0; mask < 32; mask++) {
      bool f_imp = (mask & 1u) != 0;
      bool f_k   = (mask & 2u) != 0;
      bool f_prj = (mask & 4u) != 0;
      bool f_eta = (mask & 8u) != 0;
      bool f_le  = (mask & 16u) != 0;
      std::string nm = mk_id("S3Flag", uid);
      LObj d;
      if (shape == 0) {
        // 0-ctor Type (Empty-like)
        d = L::decl_induct({}, 0, {L::mk_ind_type(nm, type0, {}, f_imp, f_k, f_prj, f_eta, f_le)});
      } else if (shape == 1) {
        // 1-ctor 0-field Type (Unit-like)
        d = L::decl_induct({}, 0, {L::mk_ind_type(
            nm, type0, {L::mk_ctor(nm + ".mk", L::cnst_s(nm))}, f_imp, f_k, f_prj, f_eta, f_le)});
      } else if (shape == 2) {
        // 1-ctor 2-field Type (Structure-like)
        d = L::decl_induct({}, 0, {L::mk_ind_type(
            nm, type0,
            {L::mk_ctor(nm + ".mk", L::pi("a", natT, L::pi("b", boolT, L::cnst_s(nm))))},
            f_imp, f_k, f_prj, f_eta, f_le)});
      } else if (shape == 3) {
        // 1-ctor 0-field indexed Prop (K-like Eq)
        d = L::decl_induct({}, 1, {L::mk_ind_type(
            nm, L::pi("a", natT, L::pi("b", natT, prop)),
            {L::mk_ctor(nm + ".refl", L::pi("a", natT, L::appn(L::cnst_s(nm), {L::bvar(0), L::bvar(0)})))},
            f_imp, f_k, f_prj, f_eta, f_le)});
      } else if (shape == 4) {
        // 1-ctor 2-Prop-field Prop (And-like)
        d = L::decl_induct({}, 2, {L::mk_ind_type(
            nm, L::pi("P", prop, L::pi("Q", prop, prop)),
            {L::mk_ctor(nm + ".mk", L::pi("P", prop, L::pi("Q", prop,
              L::pi("p", L::bvar(1), L::pi("q", L::bvar(1),
                L::appn(L::cnst_s(nm), {L::bvar(3), L::bvar(2)}))))))},
            f_imp, f_k, f_prj, f_eta, f_le)});
      } else if (shape == 5) {
        // 2-ctor Prop (Or-like: no large elim, no projections, no eta)
        d = L::decl_induct({}, 2, {L::mk_ind_type(
            nm, L::pi("P", prop, L::pi("Q", prop, prop)),
            {L::mk_ctor(nm + ".inl", L::pi("P", prop, L::pi("Q", prop,
               L::pi("p", L::bvar(1), L::appn(L::cnst_s(nm), {L::bvar(2), L::bvar(1)}))))),
             L::mk_ctor(nm + ".inr", L::pi("P", prop, L::pi("Q", prop,
               L::pi("q", L::bvar(0), L::appn(L::cnst_s(nm), {L::bvar(2), L::bvar(1)})))))},
            f_imp, f_k, f_prj, f_eta, f_le)});
      } else {
        // Recursive 2-ctor Type (Nat-like)
        d = L::decl_induct({}, 0, {L::mk_ind_type(
            nm, type0,
            {L::mk_ctor(nm + ".z", L::cnst_s(nm)),
             L::mk_ctor(nm + ".s", L::arrow(L::cnst_s(nm), L::cnst_s(nm)))},
            f_imp, f_k, f_prj, f_eta, f_le)});
      }
      diff_add_decl(pool, st, "S3_flag_s" + std::to_string(shape) + "_m" + std::to_string(mask), kenv, d);
    }
  }

  // ---- Part 2: Diverse Positive Grammar (Simple, Reflexive, Indexed, Non-Uniform, Poly, Mutual, Nested, Unsafe) ----
  // 2a. Reflexive inductives (`isReflexive = true`, `(Nat -> T) -> T` and `(A -> T) -> T`)
  for (int i = 0; i < 6; i++) {
    std::string nm = mk_id("S3Refl", uid);
    LObj d;
    if (i % 2 == 0) {
      d = L::decl_induct({}, 0, {L::mk_ind_type(
          nm, type0,
          {L::mk_ctor(nm + ".leaf", L::cnst_s(nm)),
           L::mk_ctor(nm + ".sup", L::arrow(L::arrow(natT, L::cnst_s(nm)), L::cnst_s(nm)))},
          false, false, false, false, true)});
    } else {
      d = L::decl_induct({L::nm("u")}, 1, {L::mk_ind_type(
          nm, L::pi("A", sortU, typeU),
          {L::mk_ctor(nm + ".base", L::pi("A", sortU, L::app(L::cnst_s(nm, {lu}), L::bvar(0)))),
           L::mk_ctor(nm + ".lim", L::pi("A", sortU,
             L::arrow(L::arrow(L::bvar(0), L::app(L::cnst_s(nm, {lu}), L::bvar(1))),
                      L::app(L::cnst_s(nm, {lu}), L::bvar(1)))))},
          false, false, false, false, true)});
    }
    diff_add_decl(pool, st, "S3_refl_" + std::to_string(i), kenv, d);
  }

  // 2b. Indexed inductives (Vec-like, Fin-like, Acc-like Prop, non-K indexed Prop, multi-index)
  {
    // Vec (A : Type u) : Nat -> Type u
    std::string nm = mk_id("S3Vec", uid);
    LObj c = L::cnst_s(nm, {lu});
    LObj it = L::mk_ind_type(
        nm, L::pi("A", typeU, L::arrow(natT, typeU)),
        {L::mk_ctor(nm + ".nil", L::pi("A", typeU, L::appn(c, {L::bvar(0), L::lit_nat_u64(0)}))),
         L::mk_ctor(nm + ".cons", L::pi("A", typeU, L::pi("n", natT,
           L::arrow(L::bvar(1), L::arrow(L::appn(c, {L::bvar(2), L::bvar(1)}),
             L::appn(c, {L::bvar(3), L::app(L::cnst("Nat.succ"), L::bvar(2))}))))))},
        false, false, false, false, true);
    diff_add_decl(pool, st, "S3_idx_Vec", kenv, L::decl_induct({L::nm("u")}, 1, {it}));

    // Indexed Prop with 1 ctor having a Type field -> NOT large elim, NOT K!
    std::string nm2 = mk_id("S3IdxPropNoK", uid);
    LObj c2 = L::cnst_s(nm2);
    LObj it2 = L::mk_ind_type(
        nm2, L::arrow(natT, prop),
        {L::mk_ctor(nm2 + ".mk", L::pi("n", natT, L::app(c2, L::bvar(0))))},
        true, false, false, false, false);
    diff_add_decl(pool, st, "S3_idx_PropNoK", kenv, L::decl_induct({}, 0, {it2}));

    // 0-ctor indexed Prop -> large elim IS allowed!
    std::string nm3 = mk_id("S3EmptyIdxProp", uid);
    LObj it3 = L::mk_ind_type(nm3, L::arrow(natT, prop), {}, true, false, false, false, true);
    diff_add_decl(pool, st, "S3_idx_EmptyProp", kenv, L::decl_induct({}, 0, {it3}));

    // Valid non-uniform parameter (nparams = 0, type : Type -> Type 1)
    std::string nm4 = mk_id("S3NonUnifOk", uid);
    LObj c4 = L::cnst_s(nm4);
    LObj it4 = L::mk_ind_type(
        nm4, L::pi("A", type0, type1),
        {L::mk_ctor(nm4 + ".nil", L::pi("A", type0, L::app(c4, L::bvar(0)))),
         L::mk_ctor(nm4 + ".nest", L::pi("A", type0,
           L::arrow(L::bvar(0),
                    L::arrow(L::app(c4, L::appn(L::cnst("Prod", {L::lvl_zero(), L::lvl_zero()}),
                                                {L::bvar(1), L::bvar(1)})),
                             L::app(c4, L::bvar(2))))))},
        false, false, false, false, true);
    diff_add_decl(pool, st, "S3_nonunif_valid", kenv, L::decl_induct({}, 0, {it4}));
  }

  // 2c. Universe-polymorphic inductives (`[u, v]` with `max u v`, `imax u v`, `Type (max u v)`)
  for (int i = 0; i < 8; i++) {
    std::string nm = mk_id("S3Poly", uid);
    LObj lres = (i % 4 == 0) ? L::lvl_max(lu, lv)
              : (i % 4 == 1) ? L::lvl_imax(lu, lv)
              : (i % 4 == 2) ? L::lvl_succ(L::lvl_max(lu, lv))
              : L::lvl_max(L::lvl_succ(lu), L::lvl_succ(lv));
    LObj c = L::cnst_s(nm, {lu, lv});
    LObj it = L::mk_ind_type(
        nm, L::pi("A", sortU, L::pi("B", sortV, L::sort(lres))),
        {L::mk_ctor(nm + ".mk", L::pi("A", sortU, L::pi("B", sortV,
          L::pi("a", L::bvar(1), L::pi("b", L::bvar(1), L::appn(c, {L::bvar(3), L::bvar(2)}))))))},
        false, false, true, true, true);
    diff_add_decl(pool, st, "S3_poly_" + std::to_string(i), kenv,
                  L::decl_induct({L::nm("u"), L::nm("v")}, 2, {it}));
  }

  // 2d. Mutual inductives (2-way Even/Odd, 3-way A/B/C, mutual with params, mutual with indices, mutual non-rec, mutual Prop!)
  {
    // 2-way Even/Odd indexed over Nat in Prop & Type
    for (int in_prop = 0; in_prop <= 1; in_prop++) {
      std::string ev = mk_id("S3Ev", uid), od = mk_id("S3Od", uid);
      LObj s = in_prop ? prop : type0;
      LObj evC = L::cnst_s(ev), odC = L::cnst_s(od);
      LObj itEv = L::mk_ind_type(
          ev, L::arrow(natT, s),
          {L::mk_ctor(ev + ".z", L::app(evC, L::lit_nat_u64(0))),
           L::mk_ctor(ev + ".s", L::pi("n", natT,
             L::arrow(L::app(odC, L::bvar(0)), L::app(evC, L::app(L::cnst("Nat.succ"), L::bvar(1))))))},
          in_prop != 0, false, false, false, in_prop == 0);
      LObj itOd = L::mk_ind_type(
          od, L::arrow(natT, s),
          {L::mk_ctor(od + ".s", L::pi("n", natT,
             L::arrow(L::app(evC, L::bvar(0)), L::app(odC, L::app(L::cnst("Nat.succ"), L::bvar(1))))))},
          in_prop != 0, false, false, false, in_prop == 0);
      diff_add_decl(pool, st, "S3_mut_evenodd_p" + std::to_string(in_prop), kenv,
                    L::decl_induct({}, 0, {itEv, itOd}));
    }

    // 3-way mutual A/B/C with 1 uniform parameter
    {
      std::string a = mk_id("S3MutA", uid), b = mk_id("S3MutB", uid), c = mk_id("S3MutC", uid);
      LObj aC = L::cnst_s(a), bC = L::cnst_s(b), cC = L::cnst_s(c);
      LObj tTy = L::pi("X", type0, type0);
      LObj itA = L::mk_ind_type(a, tTy,
          {L::mk_ctor(a + ".leaf", L::pi("X", type0, L::arrow(L::bvar(0), L::app(aC, L::bvar(1))))),
           L::mk_ctor(a + ".toB", L::pi("X", type0, L::arrow(L::app(bC, L::bvar(0)), L::app(aC, L::bvar(1)))))},
          false, false, false, false, true);
      LObj itB = L::mk_ind_type(b, tTy,
          {L::mk_ctor(b + ".toC", L::pi("X", type0, L::arrow(L::app(cC, L::bvar(0)), L::app(bC, L::bvar(1)))))},
          false, false, false, false, true);
      LObj itC = L::mk_ind_type(c, tTy,
          {L::mk_ctor(c + ".toA", L::pi("X", type0, L::arrow(L::app(aC, L::bvar(0)), L::app(cC, L::bvar(1)))))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_mut_3way_param", kenv, L::decl_induct({}, 1, {itA, itB, itC}));
    }

    // Mutual non-recursive (A references B, B has no recursion!)
    {
      std::string a = mk_id("S3MutNR1", uid), b = mk_id("S3MutNR2", uid);
      LObj itA = L::mk_ind_type(a, type0,
          {L::mk_ctor(a + ".mk", L::arrow(L::cnst_s(b), L::cnst_s(a)))},
          false, false, true, true, true);
      LObj itB = L::mk_ind_type(b, type0,
          {L::mk_ctor(b + ".mk", L::arrow(natT, L::cnst_s(b)))},
          false, false, true, true, true);
      diff_add_decl(pool, st, "S3_mut_nonrec", kenv, L::decl_induct({}, 0, {itA, itB}));
    }
  }

  // 2e. Nested inductives (List, Option, Prod, custom FuzzBox, nested Option(List T), nested inside mutual!)
  {
    LObj l0 = L::lvl_zero();
    // Rose tree via List
    {
      std::string nm = mk_id("S3RoseList", uid);
      LObj c = L::cnst_s(nm);
      LObj it = L::mk_ind_type(nm, type0,
          {L::mk_ctor(nm + ".mk", L::pi("v", natT,
             L::pi("cs", L::app(L::cnst("List", {l0}), c), c)))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_List", kenv_box, L::decl_induct({}, 0, {it}));
    }
    // Nested via Option
    {
      std::string nm = mk_id("S3NestOpt", uid);
      LObj c = L::cnst_s(nm);
      LObj it = L::mk_ind_type(nm, type0,
          {L::mk_ctor(nm + ".mk", L::arrow(L::app(L::cnst("Option", {l0}), c), c))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_Option", kenv_box, L::decl_induct({}, 0, {it}));
    }
    // Nested via Prod T T
    {
      std::string nm = mk_id("S3NestProd", uid);
      LObj c = L::cnst_s(nm);
      LObj it = L::mk_ind_type(nm, type0,
          {L::mk_ctor(nm + ".leaf", c),
           L::mk_ctor(nm + ".node", L::arrow(L::appn(L::cnst("Prod", {l0, l0}), {c, c}), c))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_Prod", kenv_box, L::decl_induct({}, 0, {it}));
    }
    // Nested via custom FuzzBox
    {
      std::string nm = mk_id("S3NestBox", uid);
      LObj c = L::cnst_s(nm);
      LObj it = L::mk_ind_type(nm, type0,
          {L::mk_ctor(nm + ".leaf", c),
           L::mk_ctor(nm + ".box", L::arrow(L::app(L::cnst("FuzzBox", {l0}), c), c))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_FuzzBox", kenv_box, L::decl_induct({}, 0, {it}));
    }
    // Double nested: Option (List T)
    {
      std::string nm = mk_id("S3NestOptList", uid);
      LObj c = L::cnst_s(nm);
      LObj it = L::mk_ind_type(nm, type0,
          {L::mk_ctor(nm + ".mk",
             L::arrow(L::app(L::cnst("Option", {l0}), L::app(L::cnst("List", {l0}), c)), c))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_OptList", kenv_box, L::decl_induct({}, 0, {it}));
    }
    // Nested inside Mutual (A uses List B, B uses Option A)
    {
      std::string a = mk_id("S3NestMutA", uid), b = mk_id("S3NestMutB", uid);
      LObj aC = L::cnst_s(a), bC = L::cnst_s(b);
      LObj itA = L::mk_ind_type(a, type0,
          {L::mk_ctor(a + ".mk", L::arrow(L::app(L::cnst("List", {l0}), bC), aC))},
          false, false, false, false, true);
      LObj itB = L::mk_ind_type(b, type0,
          {L::mk_ctor(b + ".mk", L::arrow(L::app(L::cnst("Option", {l0}), aC), bC))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_mutual", kenv_box, L::decl_induct({}, 0, {itA, itB}));
    }
    // Parametric nested (List (T A)) with uniform param A : Type u
    {
      std::string nm = mk_id("S3ParamRose", uid);
      LObj c = L::cnst_s(nm, {lu});
      LObj it = L::mk_ind_type(nm, L::pi("A", typeU, typeU),
          {L::mk_ctor(nm + ".mk", L::pi("A", typeU,
             L::arrow(L::bvar(0),
                      L::arrow(L::app(L::cnst("List", {lu}), L::app(c, L::bvar(1))),
                               L::app(c, L::bvar(2))))))},
          false, false, false, false, true);
      diff_add_decl(pool, st, "S3_nested_param_poly", kenv_box, L::decl_induct({L::nm("u")}, 1, {it}));
    }
  }

  // 2f. Unsafe inductive with negative occurrence (valid when isUnsafe = true, rejected when false!)
  for (int uns = 0; uns <= 1; uns++) {
    std::string nm = mk_id("S3NegUns", uid);
    LObj c = L::cnst_s(nm);
    LObj it = L::mk_ind_type(nm, type0,
        {L::mk_ctor(nm + ".mk", L::arrow(L::arrow(c, natT), c))},
        false, false, false, false, true);
    diff_add_decl(pool, st, "S3_neg_unsafe_" + std::to_string(uns), kenv,
                  L::decl_induct({}, 0, {it}, uns != 0));
  }

  // ---- Part 3: Adversarial & Mutated Inductive Suite (~380 cases: positivity, #2125, universe, params, dups, random) ----
  // 3a. Targeted adversarial positivity / #2125 / universe / param / dup cases
  {
    // Direct negative, double negative, nested-in-List negative, #2125 index negative, mutual negative
    std::string nm = mk_id("S3AdvPos1", uid);
    LObj c = L::cnst_s(nm);
    diff_add_decl(pool, st, "S3_adv_double_neg", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm, type0, {L::mk_ctor(nm + ".mk", L::arrow(L::arrow(L::arrow(c, natT), natT), c))})}));

    std::string nm2 = mk_id("S3Adv2125", uid);
    LObj c2 = L::cnst_s(nm2);
    LObj natToType = L::arrow(natT, type0);
    diff_add_decl(pool, st, "S3_adv_2125", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm2, L::arrow(natToType, type0),
        {L::mk_ctor(nm2 + ".mk", L::pi("f", natToType,
          L::arrow(L::app(c2, L::lam("n", natT, L::app(c2, L::bvar(1)))),
                   L::app(c2, L::bvar(1)))))})}));

    std::string nm3 = mk_id("S3AdvNestNeg", uid);
    LObj c3 = L::cnst_s(nm3);
    diff_add_decl(pool, st, "S3_adv_nested_neg", kenv_box, L::decl_induct({}, 0, {L::mk_ind_type(
        nm3, type0, {L::mk_ctor(nm3 + ".mk",
          L::arrow(L::app(L::cnst("List", {L::lvl_zero()}), L::arrow(c3, natT)), c3))})}));

    // Universe level mismatch: Type 1 field in Type 0 inductive
    std::string nm4 = mk_id("S3AdvUniv", uid);
    diff_add_decl(pool, st, "S3_adv_univ_too_big", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm4, type0, {L::mk_ctor(nm4 + ".mk", L::arrow(type0, L::cnst_s(nm4)))})}));

    // Universe level mismatch: Type (u+1) field in Type u inductive
    std::string nm5 = mk_id("S3AdvUnivPoly", uid);
    diff_add_decl(pool, st, "S3_adv_univ_poly_big", kenv, L::decl_induct({L::nm("u")}, 0, {L::mk_ind_type(
        nm5, typeU, {L::mk_ctor(nm5 + ".mk", L::arrow(typeU, L::cnst_s(nm5, {lu})))})}));

    // Bad numParams: > arity, non-uniform claimed uniform
    std::string nm6 = mk_id("S3AdvBadNP", uid);
    diff_add_decl(pool, st, "S3_adv_nparams_oob", kenv, L::decl_induct({}, 2, {L::mk_ind_type(
        nm6, L::arrow(natT, type0), {L::mk_ctor(nm6 + ".mk", L::pi("n", natT, L::app(L::cnst_s(nm6), L::bvar(0))))})}));

    std::string nm7 = mk_id("S3AdvNonUnif", uid);
    LObj c7 = L::cnst_s(nm7);
    diff_add_decl(pool, st, "S3_adv_nonunif_claimed", kenv, L::decl_induct({}, 1, {L::mk_ind_type(
        nm7, L::arrow(natT, type0),
        {L::mk_ctor(nm7 + ".mk", L::pi("n", natT,
          L::arrow(L::app(c7, L::app(L::cnst("Nat.succ"), L::bvar(0))), L::app(c7, L::bvar(1)))))})}));

    // Duplicate ctor names
    std::string nm8 = mk_id("S3AdvDupCtor", uid);
    diff_add_decl(pool, st, "S3_adv_dup_ctor", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm8, type0, {L::mk_ctor(nm8 + ".c", L::cnst_s(nm8)), L::mk_ctor(nm8 + ".c", L::cnst_s(nm8))})}));

    // Duplicate inductive names
    std::string nm9 = mk_id("S3AdvDupInd", uid);
    diff_add_decl(pool, st, "S3_adv_dup_ind", kenv, L::decl_induct({}, 0, {
        L::mk_ind_type(nm9, type0, {L::mk_ctor(nm9 + ".a", L::cnst_s(nm9))}),
        L::mk_ind_type(nm9, type0, {L::mk_ctor(nm9 + ".b", L::cnst_s(nm9))})}));

    // Ctor name == inductive name
    std::string nm10 = mk_id("S3AdvCtorEqInd", uid);
    diff_add_decl(pool, st, "S3_adv_ctor_eq_ind", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm10, type0, {L::mk_ctor(nm10, L::cnst_s(nm10))})}));

    // Already declared name ("Nat")
    diff_add_decl(pool, st, "S3_adv_already_decl", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        "Nat", type0, {L::mk_ctor("Nat.myCtor", natT)})}));

    // Empty types list
    diff_add_decl(pool, st, "S3_adv_empty_types", kenv, L::decl_induct({}, 0, {}));

    // Reserved `_nested` name
    diff_add_decl(pool, st, "S3_adv_nested_name", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        "_nested.S3Bad", type0, {})}));

    // Duplicate lparams
    std::string nm11 = mk_id("S3AdvDupLP", uid);
    diff_add_decl(pool, st, "S3_adv_dup_lparams", kenv, L::decl_induct({L::nm("u"), L::nm("u")}, 0, {
        L::mk_ind_type(nm11, typeU, {})}));

    // Ctor returning wrong type (`Nat` instead of inductive!)
    std::string nm12 = mk_id("S3AdvWrongRet", uid);
    diff_add_decl(pool, st, "S3_adv_wrong_ret", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm12, type0, {L::mk_ctor(nm12 + ".mk", natT)})}));

    // Inductive type is not a Sort (`Nat` instead of `Type`)
    std::string nm13 = mk_id("S3AdvNotSort", uid);
    diff_add_decl(pool, st, "S3_adv_not_sort", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm13, natT, {})}));

    // Mutual negative occurrence
    std::string m1 = mk_id("S3MutNegA", uid), m2 = mk_id("S3MutNegB", uid);
    diff_add_decl(pool, st, "S3_adv_mut_neg", kenv, L::decl_induct({}, 0, {
        L::mk_ind_type(m1, type0, {L::mk_ctor(m1 + ".mk", L::arrow(L::cnst_s(m2), L::cnst_s(m1)))}),
        L::mk_ind_type(m2, type0, {L::mk_ctor(m2 + ".mk", L::arrow(L::arrow(L::cnst_s(m1), natT), L::cnst_s(m2)))})}));

    // Loose bvar / mvar / fvar inside inductive type & ctor
    std::string nm14 = mk_id("S3AdvBV", uid);
    diff_add_decl(pool, st, "S3_adv_loose_bv", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm14, L::bvar(0), {})}));
    std::string nm15 = mk_id("S3AdvMV", uid);
    diff_add_decl(pool, st, "S3_adv_mvar", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm15, type0, {L::mk_ctor(nm15 + ".mk", L::arrow(L::mvar("m0"), L::cnst_s(nm15)))})}));
    std::string nm16 = mk_id("S3AdvFV", uid);
    diff_add_decl(pool, st, "S3_adv_fvar", kenv, L::decl_induct({}, 0, {L::mk_ind_type(
        nm16, type0, {L::mk_ctor(nm16 + ".mk", L::arrow(L::fvar("f0"), L::cnst_s(nm16)))})}));
  }

  // 3b. 360 Randomized Grammar + Mutation Inductives (positive + mutated negative mix!)
  for (uint32_t i = 0; i < 360; i++) {
    std::string nm = mk_id("S3Rand", uid);
    bool in_prop = rng.coin(1, 3);
    uint32_t nparams = rng.next_u32(3); // 0..2
    uint32_t nindices = rng.next_u32(2); // 0..1
    uint32_t nctors = rng.next_u32(4); // 0..3
    bool allow_rec = rng.coin(1, 2);
    bool allow_nest = rng.coin(1, 4) && !in_prop && nindices == 0 && nparams == 0;
    bool inject_bug = rng.coin(45, 100);
    uint32_t bug_kind = inject_bug ? (1 + rng.next_u32(10)) : 0;

    // Build inductive type: (p0 : Type) ... -> (idx0 : Nat) ... -> Sort
    LObj ind_ty = in_prop ? prop : type0;
    for (uint32_t k = 0; k < nindices; k++) ind_ty = L::pi("i", natT, ind_ty);
    for (uint32_t k = 0; k < nparams; k++) ind_ty = L::pi("P", in_prop ? prop : type0, ind_ty);
    if (bug_kind == 1) ind_ty = natT; // non-sort type!

    std::vector<LObj> ctors;
    bool is_rec_used = false;
    bool has_type_field = false;
    uint32_t total_fields_single = 0;
    for (uint32_t c_i = 0; c_i < nctors; c_i++) {
      uint32_t nfields = rng.next_u32(3); // 0..2
      if (nctors == 1) total_fields_single = nfields;
      // Result expression: applied to all params (bvar depth = nfields + nparams - 1 - p) and index 0
      std::vector<LObj> ret_args;
      for (uint32_t p = 0; p < nparams; p++) {
        ret_args.push_back(L::bvar(nfields + (nparams - 1 - p)));
      }
      for (uint32_t ix = 0; ix < nindices; ix++) {
        ret_args.push_back(L::lit_nat_u64(c_i));
      }
      LObj ret = L::appn(L::cnst_s(nm), ret_args);
      if (bug_kind == 2 && c_i == 0) ret = natT; // wrong return type!

      LObj cty = ret;
      for (int f = (int)nfields - 1; f >= 0; f--) {
        // Choose field type at bvar offset (nparams + f)
        uint32_t fk = rng.next_u32(6);
        LObj fty;
        if (bug_kind == 3 && c_i == 0 && f == 0) {
          // Negative occurrence!
          std::vector<LObj> rec_args;
          for (uint32_t p = 0; p < nparams; p++) rec_args.push_back(L::bvar((uint64_t)f + (nparams - 1 - p)));
          for (uint32_t ix = 0; ix < nindices; ix++) rec_args.push_back(L::lit_nat_u64(0));
          fty = L::arrow(L::appn(L::cnst_s(nm), rec_args), natT);
          is_rec_used = true;
        } else if (bug_kind == 4 && c_i == 0 && f == 0 && !in_prop) {
          fty = type0; // universe too large for Type 0!
        } else if (bug_kind == 5 && c_i == 0 && f == 0) {
          fty = L::mvar("m_rand");
        } else if (bug_kind == 6 && c_i == 0 && f == 0) {
          fty = L::fvar("f_rand");
        } else if (bug_kind == 7 && c_i == 0 && f == 0) {
          fty = L::bvar(99); // loose bvar
        } else if (allow_nest && fk == 0) {
          fty = L::app(L::cnst(rng.coin() ? "List" : "Option", {L::lvl_zero()}), L::cnst_s(nm));
          is_rec_used = true;
          has_type_field = true;
        } else if (allow_rec && fk == 1) {
          std::vector<LObj> rec_args;
          for (uint32_t p = 0; p < nparams; p++) rec_args.push_back(L::bvar((uint64_t)f + (nparams - 1 - p)));
          for (uint32_t ix = 0; ix < nindices; ix++) rec_args.push_back(L::lit_nat_u64(0));
          fty = L::appn(L::cnst_s(nm), rec_args);
          is_rec_used = true;
        } else if (nparams > 0 && fk == 2) {
          uint32_t p = rng.next_u32(nparams);
          fty = L::bvar((uint64_t)f + (nparams - 1 - p));
          if (!in_prop) has_type_field = true;
        } else if (in_prop && fk == 3) {
          fty = L::cnst("True");
        } else {
          fty = (fk % 2 == 0) ? natT : boolT;
          has_type_field = true;
        }
        cty = L::pi("x", fty, cty);
      }
      for (uint32_t p = 0; p < nparams; p++) {
        cty = L::pi("P", in_prop ? prop : type0, cty);
      }
      std::string cnm = nm + ".c" + std::to_string((bug_kind == 8 && c_i > 0) ? 0 : c_i);
      ctors.push_back(L::mk_ctor(cnm, cty));
    }

    uint64_t decl_np = nparams;
    if (bug_kind == 9) decl_np = nparams + nindices + 1;

    // Pick plausible 5 flags (or intentionally corrupt on bug_kind == 10!)
    bool f_imp = in_prop;
    bool f_k = in_prop && nctors == 1 && total_fields_single == 0 && nindices > 0;
    bool f_eta = !is_rec_used && nctors == 1 && nindices == 0 && (!in_prop || !has_type_field);
    bool f_prj = f_eta && total_fields_single > 0;
    bool f_le = !in_prop || nctors == 0 || (nctors == 1 && !has_type_field);
    if (bug_kind == 10) {
      f_imp = !f_imp; f_eta = !f_eta; f_le = !f_le;
    }

    LObj it = L::mk_ind_type(nm, ind_ty, ctors, f_imp, f_k, f_prj, f_eta, f_le);
    LObj d = L::decl_induct({}, decl_np, {it}, false);
    diff_add_decl(pool, st, "S3_rand_" + std::to_string(i) + "_b" + std::to_string(bug_kind), kenv_box, d);
  }

  st.elapsed_s = mono_sec() - t0;
  return st;
}
