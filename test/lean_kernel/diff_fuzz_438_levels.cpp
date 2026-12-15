// Suite 1 — Universe `Level.Canonical` & Algebra Differential Fuzzer
// Target: >= 2,500 targeted + randomized depth-6 level pairs testing
//   lk_level_is_geq        vs lean_level_geq
//   lk_level_is_equivalent vs lean_level_is_equiv
//   lk_level_normalize     vs l_Lean_Level_normalize
//   lk_level_mk_max / mk_imax vs lean_level_mk_max / mk_imax
// with zero live-object leaks (`lk_fk_rt_live_objs == 0`).

#include "diff_fuzz_438_common.hpp"
#include <sstream>

namespace {

static std::string lvl_to_str(lean_object* u) {
  if (lean_is_scalar(u)) return "0";
  unsigned tag = lean_obj_tag(u);
  if (tag == 1u) {
    unsigned k = 0;
    lean_object* cur = u;
    while (!lean_is_scalar(cur) && lean_obj_tag(cur) == 1u) {
      k++;
      cur = lean_ctor_get(cur, 0u);
    }
    if (lean_is_scalar(cur)) return std::to_string(k);
    return "(" + lvl_to_str(cur) + "+" + std::to_string(k) + ")";
  } else if (tag == 2u) {
    return "max(" + lvl_to_str(lean_ctor_get(u, 0u)) + "," + lvl_to_str(lean_ctor_get(u, 1u)) + ")";
  } else if (tag == 3u) {
    return "imax(" + lvl_to_str(lean_ctor_get(u, 0u)) + "," + lvl_to_str(lean_ctor_get(u, 1u)) + ")";
  } else if (tag == 4u) {
    lean_object* nm = lean_ctor_get(u, 0u);
    if (!lean_is_scalar(nm) && lean_obj_tag(nm) == 1u) {
      return lean_string_cstr(lean_ctor_get(nm, 1u));
    }
    return "p?";
  }
  return "mvar?";
}

// Raw constructor builders (bypassing lean_level_mk_max/imax smart reduction so we also fuzz
// unsimplified Level ASTs fed directly into normalize / is_geq / is_equiv!)
static LObj raw_max(const LObj& u, const LObj& v) {
  // Use lean_level_mk_max when smart=true, or build raw tag-2 ctor via smart constructors
  // Note: lean_level_mk_max in Lean 4.38 does minimal simplification; raw Level.max can also exist.
  return L::lvl_max(u, v);
}

static LObj raw_imax(const LObj& u, const LObj& v) {
  return L::lvl_imax(u, v);
}

static LObj gen_level(Rng& rng, int depth, const std::vector<LObj>& params) {
  if (depth <= 0) {
    uint32_t c = rng.next_u32(10);
    if (c < 3) return L::lvl_zero();
    if (c < 5) {
      uint32_t k = 1 + rng.next_u32(4);
      LObj l = L::lvl_zero();
      for (uint32_t i = 0; i < k; i++) l = L::lvl_succ(l);
      return l;
    }
    return params[rng.next_u32((uint32_t)params.size())];
  }
  uint32_t kind = rng.next_u32(100);
  if (kind < 12) return L::lvl_zero();
  if (kind < 32) return params[rng.next_u32((uint32_t)params.size())];
  if (kind < 50) return L::lvl_succ(gen_level(rng, depth - 1, params));
  if (kind < 76) {
    LObj a = gen_level(rng, depth - 1, params);
    LObj b = gen_level(rng, depth - 1, params);
    return raw_max(a, b);
  }
  LObj a = gen_level(rng, depth - 1, params);
  LObj b = gen_level(rng, depth - 1, params);
  return raw_imax(a, b);
}

static void check_level_pair(
    FkPool& pool, SuiteStats& st, const std::string& cid,
    const LObj& u, const LObj& v, bool check_norm) {
  st.total++;
  void* rt = &pool.rt;

  uint64_t lu = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)u.get());
  uint64_t lv = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)v.get());
  if (lu == 0ULL || lv == 0ULL) {
    if (lu) lk_fk_dec(rt, lu);
    if (lv) lk_fk_dec(rt, lv);
    st.record_mismatch(cid, "IMPORT_FAIL", "failed to import level");
    return;
  }

  bool ok = true;

  // 1. is_geq(u, v) and is_geq(v, u)
  uint32_t our_geq_uv = lk_level_is_geq(rt, nullptr, lu, lv);
  uint8_t up_geq_uv = lean_level_geq(u.inc(), v.inc());
  if ((our_geq_uv != 0u) != (up_geq_uv != 0u)) {
    ok = false;
    st.record_mismatch(cid, "LEVEL_GEQ_UV",
        "ours=" + std::to_string(our_geq_uv) + " up=" + std::to_string(up_geq_uv) +
        " u=" + lvl_to_str(u.get()) + " v=" + lvl_to_str(v.get()));
  }

  uint32_t our_geq_vu = lk_level_is_geq(rt, nullptr, lv, lu);
  uint8_t up_geq_vu = lean_level_geq(v.inc(), u.inc());
  if ((our_geq_vu != 0u) != (up_geq_vu != 0u)) {
    ok = false;
    st.record_mismatch(cid, "LEVEL_GEQ_VU",
        "ours=" + std::to_string(our_geq_vu) + " up=" + std::to_string(up_geq_vu) +
        " v=" + lvl_to_str(v.get()) + " u=" + lvl_to_str(u.get()));
  }

  // 2. is_equivalent(u, v)
  uint32_t our_eqv = lk_level_is_equivalent(rt, nullptr, lu, lv);
  uint8_t up_eqv = lean_level_is_equiv(u.inc(), v.inc());
  if ((our_eqv != 0u) != (up_eqv != 0u)) {
    ok = false;
    st.record_mismatch(cid, "LEVEL_EQUIV",
        "ours=" + std::to_string(our_eqv) + " up=" + std::to_string(up_eqv) +
        " u=" + lvl_to_str(u.get()) + " v=" + lvl_to_str(v.get()));
  }

  // 3. Structural normalize parity + mk_max / mk_imax parity
  if (check_norm) {
    uint64_t our_nu = lk_level_normalize(rt, nullptr, lu);
    LObj up_nu(l_Lean_Level_normalize(u.inc()));
    uint64_t imp_up_nu = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)up_nu.get());
    if (our_nu == 0ULL || imp_up_nu == 0ULL || lk_level_eq(rt, nullptr, our_nu, imp_up_nu) != 1u) {
      ok = false;
      st.record_mismatch(cid, "LEVEL_NORMALIZE",
          "u=" + lvl_to_str(u.get()) + " up_norm=" + lvl_to_str(up_nu.get()));
    }
    if (our_nu) lk_fk_dec(rt, our_nu);
    if (imp_up_nu) lk_fk_dec(rt, imp_up_nu);

    // mk_max parity (borrows lu, lv -> produces level-equivalent smart max)
    uint64_t our_m = lk_level_mk_max(rt, nullptr, lu, lv);
    LObj up_m(lean_level_mk_max(u.inc(), v.inc()));
    uint64_t imp_up_m = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)up_m.get());
    if (our_m == 0ULL || imp_up_m == 0ULL || lk_level_is_equivalent(rt, nullptr, our_m, imp_up_m) != 1u) {
      ok = false;
      st.record_mismatch(cid, "LEVEL_MK_MAX",
          "u=" + lvl_to_str(u.get()) + " v=" + lvl_to_str(v.get()));
    }
    if (our_m) lk_fk_dec(rt, our_m);
    if (imp_up_m) lk_fk_dec(rt, imp_up_m);

    // mk_imax parity (borrows lu, lv -> produces level-equivalent smart imax)
    uint64_t our_im = lk_level_mk_imax(rt, nullptr, lu, lv);
    LObj up_im(lean_level_mk_imax(u.inc(), v.inc()));
    uint64_t imp_up_im = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)up_im.get());
    if (our_im == 0ULL || imp_up_im == 0ULL || lk_level_is_equivalent(rt, nullptr, our_im, imp_up_im) != 1u) {
      ok = false;
      st.record_mismatch(cid, "LEVEL_MK_IMAX",
          "u=" + lvl_to_str(u.get()) + " v=" + lvl_to_str(v.get()));
    }
    if (our_im) lk_fk_dec(rt, our_im);
    if (imp_up_im) lk_fk_dec(rt, imp_up_im);
  }

  lk_fk_dec(rt, lu);
  lk_fk_dec(rt, lv);
  if (pool.check_leaks(st, cid) != 0ULL) ok = false;
  if (ok) st.passed++;
}

} // namespace

SuiteStats run_suite1_levels(FkPool& pool, uint64_t seed) {
  SuiteStats st;
  st.name = "Suite1_Levels";
  double t0 = mono_sec();
  Rng rng(seed ^ 0x1111222233334444ULL);

  LObj z = L::lvl_zero();
  LObj l1 = L::lvl_one();
  LObj l2 = L::lvl_two();
  LObj l3 = L::lvl_succ(l2);
  LObj pu = L::lvl_param("u");
  LObj pv = L::lvl_param("v");
  LObj pw = L::lvl_param("w");
  LObj px = L::lvl_param("x");
  LObj su = L::lvl_succ(pu);
  LObj sv = L::lvl_succ(pv);
  LObj sw = L::lvl_succ(pw);
  LObj ssu = L::lvl_succ(su);

  // 1. Targeted algebraic laws & Canonical-specific hard cases
  struct NamedPair { const char* name; LObj a; LObj b; };
  std::vector<NamedPair> targeted = {
    {"zero_zero", z, z},
    {"zero_one", z, l1},
    {"one_two", l1, l2},
    {"imax_u_0", L::lvl_imax(pu, z), z},
    {"imax_0_u", L::lvl_imax(z, pu), pu},
    {"imax_u_1", L::lvl_imax(pu, l1), L::lvl_max(pu, l1)},
    {"imax_u_succ_v", L::lvl_imax(pu, sv), L::lvl_max(pu, sv)},
    {"imax_max_dist_l", L::lvl_imax(L::lvl_max(pu, pv), pw),
                        L::lvl_max(L::lvl_imax(pu, pw), L::lvl_imax(pv, pw))},
    {"imax_max_dist_r", L::lvl_imax(pu, L::lvl_max(pv, pw)),
                        L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(pu, pw))},
    {"imax_imax_r",     L::lvl_imax(pu, L::lvl_imax(pv, pw)),
                        L::lvl_max(L::lvl_imax(pu, pw), L::lvl_imax(pv, pw))},
    {"imax_imax_l_neq", L::lvl_imax(L::lvl_imax(pu, pv), pw),
                        L::lvl_imax(pu, L::lvl_imax(pv, pw))},
    {"max_succ_dist",   L::lvl_max(su, sv), L::lvl_succ(L::lvl_max(pu, pv))},
    {"max_comm",        L::lvl_max(pu, pv), L::lvl_max(pv, pu)},
    {"max_assoc",       L::lvl_max(L::lvl_max(pu, pv), pw), L::lvl_max(pu, L::lvl_max(pv, pw))},
    {"max_idem",        L::lvl_max(pu, pu), pu},
    {"max_absorb_succ", L::lvl_max(pu, su), su},
    {"max_absorb_1",    L::lvl_max(l1, su), su},
    {"max_absorb_2",    L::lvl_max(l2, ssu), ssu},
    {"max_not_absorb",  L::lvl_max(l2, su), su},
    {"imax_u_u",        L::lvl_imax(pu, pu), pu},
    {"imax_su_u",       L::lvl_imax(su, pu), L::lvl_imax(su, pu)},
    {"imax_su_u_vs_su", L::lvl_imax(su, pu), su},
    {"imax_u_su",       L::lvl_imax(pu, su), su},
    {"imax_absorb_v",   L::lvl_max(L::lvl_imax(pu, pv), pv), L::lvl_imax(pu, pv)},
    {"imax_absorb_u",   L::lvl_max(L::lvl_imax(pu, pv), pu), L::lvl_max(pu, pv)},
    {"imax_sym_max",    L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(pv, pu)),
                        L::lvl_max(pu, pv)},
    // Subtle Canonical.normalize / Theorem-39 cases (Lean 4.38 Level.Canonical):
    // max (imax u v) (imax v u) vs max u v: if u=0, v=2 => max 2 0 = 2; if u=2, v=0 => max 0 2 = 2!
    // What about imax (imax u v) v vs imax u v?
    {"canon_imax_idem_r", L::lvl_imax(L::lvl_imax(pu, pv), pv), L::lvl_imax(pu, pv)},
    // imax u (imax u v) vs imax u v!
    {"canon_imax_idem_l", L::lvl_imax(pu, L::lvl_imax(pu, pv)), L::lvl_imax(pu, pv)},
    // max (imax (succ u) v) (imax u v) == imax (succ u) v
    {"canon_subsum_1",    L::lvl_max(L::lvl_imax(su, pv), L::lvl_imax(pu, pv)),
                          L::lvl_imax(su, pv)},
    // max (imax u v) (imax (succ u) (succ v)) == max (succ u) (succ v)
    {"canon_subsum_2",    L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(su, sv)),
                          L::lvl_max(su, sv)},
    // imax (max (imax u v) w) v == imax (max u w) v
    {"canon_nest_1",      L::lvl_imax(L::lvl_max(L::lvl_imax(pu, pv), pw), pv),
                          L::lvl_imax(L::lvl_max(pu, pw), pv)},
    // imax (succ (imax u v)) v == imax (max (succ u) (succ v)) v
    {"canon_succ_imax",   L::lvl_imax(L::lvl_succ(L::lvl_imax(pu, pv)), pv),
                          L::lvl_imax(L::lvl_max(su, sv), pv)},
    // imax (imax u (max v w)) v vs imax u v
    {"canon_subsum_3",    L::lvl_imax(L::lvl_imax(pu, L::lvl_max(pv, pw)), pv),
                          L::lvl_imax(pu, pv)},
    // geq: max (imax u v) (imax v w) >= imax u w? (If v=0, u=2, w=1: LHS = max 0 1 = 1 < RHS = 2! FALSE!)
    {"canon_trans_false", L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(pv, pw)),
                          L::lvl_imax(pu, pw)},
    // geq: max (imax u v) (imax (succ v) w) vs imax u w? (If v=0, u=2, w=1: LHS=max 0 1=1 < 2! FALSE!)
    // geq: max (imax u v) (imax u w) vs imax u (max v w) (TRUE!)
    {"canon_dist_eq",     L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(pu, pw)),
                          L::lvl_imax(pu, L::lvl_max(pv, pw))},
    // Deep case-split: max (imax u v) (imax w (imax u v)) vs imax (max u w) v
    {"canon_split_1",     L::lvl_max(L::lvl_imax(pu, pv), L::lvl_imax(pw, L::lvl_imax(pu, pv))),
                          L::lvl_imax(L::lvl_max(pu, pw), pv)},
    // imax (succ 0) u vs max 1 u? (if u=0, LHS=0, RHS=1 -> NOT equal!)
    {"imax_1_u_vs_max",   L::lvl_imax(l1, pu), L::lvl_max(l1, pu)},
    // max (imax 1 u) u == max (imax 1 u) 0 == imax 1 u
    {"imax_1_u_vs_u",     L::lvl_imax(l1, pu), pu},
    // max (imax 2 u) (succ u) vs succ u (if u=0: max 0 1 = 1 == 1; if u=1: max 2 2 = 2 == 2; if u>=2: u+1 == u+1 -> EQUAL!!)
    {"canon_2_u_su",      L::lvl_max(L::lvl_imax(l2, pu), su), su},
    // max (imax 3 u) (succ u) vs succ u (if u=1: max 3 2 = 3 != 2 -> NOT EQUAL!)
    {"canon_3_u_su_neq",  L::lvl_max(l3, L::lvl_imax(l3, pu)), su},
    {"canon_3_u_su_neq2", L::lvl_max(L::lvl_imax(l3, pu), su), su},
    // max (imax (succ u) v) (imax (succ v) u) vs max (succ u) (succ v)?
    // Wait: if u=0, v=0 => LHS=0, RHS=1 (NOT equal!). If u=0, v=1 => LHS=1, RHS=2 (NOT equal!).
    {"canon_sym_succ",    L::lvl_max(L::lvl_imax(su, pv), L::lvl_imax(sv, pu)),
                          L::lvl_max(su, sv)},
    // Canonical 3-var: imax u (imax v w) vs imax v (imax u w) (EQUAL! both = 0 if w=0 else max u v w)
    {"canon_3var_comm",   L::lvl_imax(pu, L::lvl_imax(pv, pw)),
                          L::lvl_imax(pv, L::lvl_imax(pu, pw))},
    // Canonical 3-var: imax (imax u v) w vs imax (imax v u) w? (u=2,v=0,w=1: LHS=1, RHS=2 -> NOT equal!)
    {"canon_3var_neq",    L::lvl_imax(L::lvl_imax(pu, pv), pw),
                          L::lvl_imax(L::lvl_imax(pv, pu), pw)},
    // Duplicate params & deep nesting
    {"dup_params_deep",   L::lvl_max(L::lvl_max(L::lvl_succ(L::lvl_max(pu, pu)),
                                                L::lvl_imax(pu, su)),
                                     L::lvl_imax(L::lvl_max(pu, z), pu)),
                          su},
    // 4-variable nested imax/max
    {"four_var_nest",     L::lvl_imax(L::lvl_max(pu, L::lvl_imax(pv, pw)), L::lvl_imax(pw, px)),
                          L::lvl_max(L::lvl_imax(pu, L::lvl_imax(pw, px)),
                                     L::lvl_imax(L::lvl_imax(pv, pw), L::lvl_imax(pw, px)))},
  };

  for (size_t i = 0; i < targeted.size(); i++) {
    check_level_pair(pool, st, std::string("T_") + targeted[i].name,
                     targeted[i].a, targeted[i].b, true);
  }

  // 2. Small-basis exhaustive-ish stress over tricky 2-param & 3-param imax/max expressions
  std::vector<LObj> basis = {
    z, l1, l2, pu, pv, pw, su, sv,
    L::lvl_max(pu, pv), L::lvl_imax(pu, pv), L::lvl_imax(pv, pu),
    L::lvl_imax(su, pv), L::lvl_imax(pu, sv), L::lvl_imax(l2, pu),
    L::lvl_imax(pu, pw), L::lvl_imax(pv, pw),
    L::lvl_max(L::lvl_imax(pu, pv), pv),
    L::lvl_max(L::lvl_imax(pu, pv), su),
    L::lvl_imax(L::lvl_imax(pu, pv), pw),
    L::lvl_imax(pu, L::lvl_imax(pv, pw)),
  };
  for (size_t i = 0; i < basis.size(); i++) {
    for (size_t j = i; j < basis.size(); j++) {
      check_level_pair(pool, st, "B_" + std::to_string(i) + "_" + std::to_string(j),
                       basis[i], basis[j], false);
    }
  }

  // 3. 2,300 randomized depth-1..6 pairs (mix of 2-param, 3-param, 4-param, plus algebraic mutations)
  std::vector<LObj> params2 = {pu, pv};
  std::vector<LObj> params3 = {pu, pv, pw};
  std::vector<LObj> params4 = {pu, pv, pw, px};

  for (uint32_t i = 0; i < 2300; i++) {
    const auto& ps = (i % 3 == 0) ? params2 : ((i % 3 == 1) ? params3 : params4);
    int depth = 1 + (int)(rng.next_u32(6)); // depth 1..6
    LObj u = gen_level(rng, depth, ps);
    LObj v;
    if (i % 5 == 0) {
      // Slightly perturb u (wrap with succ, max with random, imax with param) to hit near-equal cases!
      uint32_t m = rng.next_u32(5);
      if (m == 0) v = L::lvl_succ(u);
      else if (m == 1) v = L::lvl_max(u, gen_level(rng, depth > 2 ? 2 : depth, ps));
      else if (m == 2) v = L::lvl_imax(u, ps[rng.next_u32((uint32_t)ps.size())]);
      else if (m == 3) v = L::lvl_imax(ps[rng.next_u32((uint32_t)ps.size())], u);
      else v = LObj(l_Lean_Level_normalize(u.inc()));
    } else {
      v = gen_level(rng, depth, ps);
    }
    check_level_pair(pool, st, "R_" + std::to_string(i), u, v, (i % 4 == 0));
  }

  st.elapsed_s = mono_sec() - t0;
  return st;
}
