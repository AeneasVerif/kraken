// Suite 2 — TypeChecker `whnf` / `isDefEq` / `infer`/`check` Edge-Case Differential Fuzzer
// Target: >= 1,800 targeted + randomized cases testing our compiled ELF64
//   lk_fk_whnf / lk_fk_is_def_eq / lk_fk_check
// side-by-side against live upstream 4.38.0 `libleanshared.so`
//   lean_kernel_whnf / lean_kernel_is_def_eq / lean_kernel_check
// with 0 mismatches and 0 live-object leaks!

#include "diff_fuzz_438_common.hpp"

namespace {

static LObj add_setup_decl(FkPool& pool, SuiteStats& st, const LObj& env,
                           const std::string& label, const LObj& decl) {
  LObj kenv = kenv_of_env(env);
  bool ok = false;
  (void)diff_add_decl(pool, st, "setup_" + label, kenv, decl, 0, 1024, nullptr, &ok);
  if (!ok) {
    fprintf(stderr, "FATAL: Suite 2 setup decl '%s' failed!\n", label.c_str());
    abort();
  }
  LObj res(l_Lean_Environment_addDeclCore(env.inc(), 0u, 1024u, decl.get(), lean_box(0), 1u));
  if (lean_is_scalar(res.get()) || lean_obj_tag(res.get()) != 1u) {
    fprintf(stderr, "FATAL: Suite 2 Environment.addDeclCore '%s' failed (tag=%u)!\n",
            label.c_str(), up_except_ex_tag(res.get()));
    abort();
  }
  lean_object* next = lean_ctor_get(res.get(), 0u);
  lean_inc(next);
  return LObj(next);
}

static void diff_whnf(FkPool& pool, SuiteStats& st, const std::string& cid,
                      const LObj& env, const LObj& kenv, const LObj& e) {
  st.total++;
  pool.prepare_upstream_env(kenv.get());
  void* rt = &pool.rt;

  LkFkEnvBuf lk_env;
  LkFkTcStateBuf tc_st;
  memset(&lk_env, 0, sizeof(lk_env));
  memset(&tc_st, 0, sizeof(tc_st));
  lk_fk_env_init(&lk_env, 0u);
  lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
  lk_fk_tc_state_init(&tc_st, rt, &lk_env);

  uint64_t imp_e = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)e.get());
  uint32_t our_err = 0;
  uint64_t our_w = lk_fk_whnf(&tc_st, imp_e, nullptr, &our_err);

  LObj up_res(lean_kernel_whnf(env.inc(), lean_mk_empty_local_ctx(lean_box(0)), e.inc()));
  bool up_ok = (!lean_is_scalar(up_res.get()) && lean_obj_tag(up_res.get()) == 1u);
  bool our_ok = (our_w != 0ULL && our_err == 0u);
  bool ok = true;

  if (our_ok != up_ok) {
    ok = false;
    unsigned up_tag = up_ok ? 255u : up_except_ex_tag(up_res.get());
    unsigned our_tag = our_ok ? 255u : lk_err_to_kex_tag(our_err);
    st.record_mismatch(cid, "WHNF_VERDICT",
        "our_ok=" + std::to_string(our_ok) + "(err=" + std::to_string(our_err) + ",tag=" +
        std::to_string(our_tag) + ") vs up_ok=" + std::to_string(up_ok) +
        "(tag=" + std::to_string(up_tag) + ") expr=" + expr_dbg(e));
  } else if (our_ok) {
    lean_object* up_w = lean_ctor_get(up_res.get(), 0u);
    uint64_t imp_up_w = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)up_w);
    uint32_t eq = (imp_up_w != 0ULL) ? lk_fk_expr_equal(rt, our_w, imp_up_w) : 0u;
    if (eq != 1u) {
      uint32_t eqv = (imp_up_w != 0ULL) ? lk_fk_expr_eqv(rt, our_w, imp_up_w) : 0u;
      ok = false;
      LObj up_w_obj(up_w); lean_inc(up_w);
      st.record_mismatch(cid, "WHNF_EXPR_DIFF",
          "eqv=" + std::to_string(eqv) + " expr=" + expr_dbg(e) + " up_whnf=" + expr_dbg(up_w_obj));
    }
    if (imp_up_w) lk_fk_dec(rt, imp_up_w);
  } else {
    unsigned our_tag = lk_err_to_kex_tag(our_err);
    unsigned up_tag = up_except_ex_tag(up_res.get());
    if (up_tag < 17u) st.ex_tag_hits[up_tag]++;
    if (our_tag != up_tag) {
      ok = false;
      st.record_mismatch(cid, "WHNF_EX_TAG",
          "ours=" + std::to_string(our_tag) + "(" + kex_tag_name(our_tag) + ") vs up=" +
          std::to_string(up_tag) + "(" + kex_tag_name(up_tag) + ") expr=" + expr_dbg(e));
    }
  }

  if (our_w) lk_fk_dec(rt, our_w);
  lk_fk_dec(rt, imp_e);
  lk_fk_tc_state_destroy(&tc_st);
  lk_fk_env_destroy(rt, &lk_env);
  if (pool.check_leaks(st, cid) != 0ULL) ok = false;
  if (ok) st.passed++;
}

static void diff_defeq(FkPool& pool, SuiteStats& st, const std::string& cid,
                       const LObj& env, const LObj& kenv, const LObj& a, const LObj& b) {
  st.total++;
  pool.prepare_upstream_env(kenv.get());
  void* rt = &pool.rt;

  LkFkEnvBuf lk_env;
  LkFkTcStateBuf tc_st;
  memset(&lk_env, 0, sizeof(lk_env));
  memset(&tc_st, 0, sizeof(tc_st));
  lk_fk_env_init(&lk_env, 0u);
  lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
  lk_fk_tc_state_init(&tc_st, rt, &lk_env);

  uint64_t imp_a = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)a.get());
  uint64_t imp_b = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)b.get());
  uint32_t our_err = 0;
  uint32_t our_r = lk_fk_is_def_eq(&tc_st, imp_a, imp_b, nullptr, &our_err);

  LObj up_res(lean_kernel_is_def_eq(env.inc(), lean_mk_empty_local_ctx(lean_box(0)), a.inc(), b.inc()));
  bool up_ok = (!lean_is_scalar(up_res.get()) && lean_obj_tag(up_res.get()) == 1u);
  bool our_ok = (our_r != 2u && our_err == 0u);
  bool ok = true;

  if (our_ok != up_ok) {
    ok = false;
    unsigned up_tag = up_ok ? 255u : up_except_ex_tag(up_res.get());
    unsigned our_tag = our_ok ? 255u : lk_err_to_kex_tag(our_err);
    st.record_mismatch(cid, "DEFEQ_VERDICT",
        "our_ok=" + std::to_string(our_ok) + "(r=" + std::to_string(our_r) + ",err=" +
        std::to_string(our_err) + ",tag=" + std::to_string(our_tag) + ") vs up_ok=" +
        std::to_string(up_ok) + "(tag=" + std::to_string(up_tag) + ") a=" + expr_dbg(a) +
        " b=" + expr_dbg(b));
  } else if (our_ok) {
    bool up_val = (lean_unbox(lean_ctor_get(up_res.get(), 0u)) != 0u);
    bool our_val = (our_r == 1u);
    if (our_val != up_val) {
      ok = false;
      st.record_mismatch(cid, "DEFEQ_BOOL",
          "ours=" + std::to_string(our_val) + " up=" + std::to_string(up_val) +
          " a=" + expr_dbg(a) + " b=" + expr_dbg(b));
    }
  } else {
    unsigned our_tag = lk_err_to_kex_tag(our_err);
    unsigned up_tag = up_except_ex_tag(up_res.get());
    if (up_tag < 17u) st.ex_tag_hits[up_tag]++;
    if (our_tag != up_tag) {
      ok = false;
      st.record_mismatch(cid, "DEFEQ_EX_TAG",
          "ours=" + std::to_string(our_tag) + " up=" + std::to_string(up_tag) +
          " a=" + expr_dbg(a) + " b=" + expr_dbg(b));
    }
  }

  lk_fk_dec(rt, imp_a);
  lk_fk_dec(rt, imp_b);
  lk_fk_tc_state_destroy(&tc_st);
  lk_fk_env_destroy(rt, &lk_env);
  if (pool.check_leaks(st, cid) != 0ULL) ok = false;
  if (ok) st.passed++;
}

static void diff_check(FkPool& pool, SuiteStats& st, const std::string& cid,
                       const LObj& env, const LObj& kenv, const LObj& e) {
  st.total++;
  pool.prepare_upstream_env(kenv.get());
  void* rt = &pool.rt;

  LkFkEnvBuf lk_env;
  LkFkTcStateBuf tc_st;
  memset(&lk_env, 0, sizeof(lk_env));
  memset(&tc_st, 0, sizeof(tc_st));
  lk_fk_env_init(&lk_env, 0u);
  lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
  lk_fk_tc_state_init(&tc_st, rt, &lk_env);

  uint64_t imp_e = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)e.get());
  uint32_t our_err = 0;
  uint64_t our_ty = lk_fk_check(&tc_st, imp_e, 1ULL /* nil lparams */, 1u /* safe */, nullptr, &our_err);

  LObj up_res(lean_kernel_check(env.inc(), lean_mk_empty_local_ctx(lean_box(0)), e.inc()));
  bool up_ok = (!lean_is_scalar(up_res.get()) && lean_obj_tag(up_res.get()) == 1u);
  bool our_ok = (our_ty != 0ULL && our_err == 0u);
  bool ok = true;

  if (our_ok != up_ok) {
    ok = false;
    unsigned up_tag = up_ok ? 255u : up_except_ex_tag(up_res.get());
    unsigned our_tag = our_ok ? 255u : lk_err_to_kex_tag(our_err);
    st.record_mismatch(cid, "CHECK_VERDICT",
        "our_ok=" + std::to_string(our_ok) + "(err=" + std::to_string(our_err) + ",tag=" +
        std::to_string(our_tag) + ") vs up_ok=" + std::to_string(up_ok) +
        "(tag=" + std::to_string(up_tag) + ") expr=" + expr_dbg(e));
  } else if (our_ok) {
    lean_object* up_ty = lean_ctor_get(up_res.get(), 0u);
    uint64_t imp_up_ty = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)up_ty);
    uint32_t eq = (imp_up_ty != 0ULL) ? lk_fk_expr_equal(rt, our_ty, imp_up_ty) : 0u;
    if (eq != 1u) {
      uint32_t deq_err = 0;
      uint32_t deq = (imp_up_ty != 0ULL) ? lk_fk_is_def_eq(&tc_st, our_ty, imp_up_ty, nullptr, &deq_err) : 0u;
      if (deq != 1u) {
        ok = false;
        st.record_mismatch(cid, "CHECK_TYPE_DIFF", "expr=" + expr_dbg(e));
      }
    }
    if (imp_up_ty) lk_fk_dec(rt, imp_up_ty);
  } else {
    unsigned our_tag = lk_err_to_kex_tag(our_err);
    unsigned up_tag = up_except_ex_tag(up_res.get());
    if (up_tag < 17u) st.ex_tag_hits[up_tag]++;
    if (our_tag != up_tag) {
      ok = false;
      st.record_mismatch(cid, "CHECK_EX_TAG",
          "ours=" + std::to_string(our_tag) + "(" + kex_tag_name(our_tag) + ") vs up=" +
          std::to_string(up_tag) + "(" + kex_tag_name(up_tag) + ") expr=" + expr_dbg(e));
    }
  }

  if (our_ty) lk_fk_dec(rt, our_ty);
  lk_fk_dec(rt, imp_e);
  lk_fk_tc_state_destroy(&tc_st);
  lk_fk_env_destroy(rt, &lk_env);
  if (pool.check_leaks(st, cid) != 0ULL) ok = false;
  if (ok) st.passed++;
}

// Build `String.ofList [Char.ofNat c0, ...]` from UTF-8 bytes
static LObj utf8_to_string_oflist(const std::string& s) {
  std::vector<uint32_t> cps;
  size_t i = 0;
  while (i < s.size()) {
    uint8_t b0 = (uint8_t)s[i];
    uint32_t cp = 0;
    if (b0 < 0x80) { cp = b0; i += 1; }
    else if ((b0 & 0xE0) == 0xC0 && i + 1 < s.size()) {
      cp = ((uint32_t)(b0 & 0x1F) << 6) | ((uint8_t)s[i + 1] & 0x3F); i += 2;
    } else if ((b0 & 0xF0) == 0xE0 && i + 2 < s.size()) {
      cp = ((uint32_t)(b0 & 0x0F) << 12) | (((uint8_t)s[i + 1] & 0x3F) << 6) | ((uint8_t)s[i + 2] & 0x3F); i += 3;
    } else if ((b0 & 0xF8) == 0xF0 && i + 3 < s.size()) {
      cp = ((uint32_t)(b0 & 0x07) << 18) | (((uint8_t)s[i + 1] & 0x3F) << 12) |
           (((uint8_t)s[i + 2] & 0x3F) << 6) | ((uint8_t)s[i + 3] & 0x3F); i += 4;
    } else { cp = 0xFFFD; i += 1; }
    cps.push_back(cp);
  }
  LObj charT = L::cnst("Char");
  LObj l1 = L::lvl_zero();
  LObj lst = L::app(L::cnst("List.nil", {l1}), charT);
  for (size_t k = cps.size(); k > 0; k--) {
    LObj ch = L::app(L::cnst("Char.ofNat"), L::lit_nat_u64(cps[k - 1]));
    lst = L::appn(L::cnst("List.cons", {l1}), {charT, ch, lst});
  }
  return L::app(L::cnst("String.ofList"), lst);
}

static LObj rand_nat_expr(Rng& rng, int depth, const std::vector<LObj>& atoms) {
  if (depth <= 0) return atoms[rng.next_u32((uint32_t)atoms.size())];
  uint32_t k = rng.next_u32(14);
  if (k < 3) return atoms[rng.next_u32((uint32_t)atoms.size())];
  if (k == 3) return L::app(L::cnst("Nat.succ"), rand_nat_expr(rng, depth - 1, atoms));
  if (k == 4) {
    // letE binding
    LObj v = rand_nat_expr(rng, depth - 1, atoms);
    LObj body = L::appn(L::cnst("Nat.add"), {L::bvar(0), rand_nat_expr(rng, depth - 1, atoms)});
    return L::letE("x", L::cnst("Nat"), v, body, (uint8_t)rng.next_u32(2));
  }
  if (k == 5) {
    // beta redex
    LObj a = rand_nat_expr(rng, depth - 1, atoms);
    LObj body = L::appn(L::cnst("Nat.add"), {L::bvar(0), L::lit_nat_u64(1 + rng.next_u32(5))});
    return L::app(L::lam("y", L::cnst("Nat"), body), a);
  }
  if (k == 6) {
    // projection of FuzzPair.mk
    LObj a = rand_nat_expr(rng, depth - 1, atoms);
    LObj b = rand_nat_expr(rng, depth - 1, atoms);
    LObj pr = L::appn(L::cnst("FuzzPair.mk"), {L::cnst("Nat"), L::cnst("Nat"), a, b});
    return L::proj("FuzzPair", rng.next_u32(2), pr);
  }
  if (k == 7) {
    // hints defn
    static const char* const defs[4] = {"fuzzAbbrev", "fuzzReg1", "fuzzReg5", "fuzzReg10"};
    return L::app(L::cnst(defs[rng.next_u32(4)]), rand_nat_expr(rng, depth - 1, atoms));
  }
  if (k == 8) return L::mdata_empty(rand_nat_expr(rng, depth - 1, atoms));
  static const char* const binops[5] = {"Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod"};
  LObj a = rand_nat_expr(rng, depth - 1, atoms);
  LObj b = rand_nat_expr(rng, depth - 1, atoms);
  return L::appn(L::cnst(binops[k - 9]), {a, b});
}

} // namespace

SuiteStats run_suite2_tc(FkPool& pool, const LObj& init_env, uint64_t seed) {
  SuiteStats st;
  st.name = "Suite2_TypeChecker";
  double t0 = mono_sec();
  Rng rng(seed ^ 0x2222333344445555ULL);

  LObj env = init_env;
  LObj natT = L::cnst("Nat");
  LObj boolT = L::cnst("Bool");
  LObj prop = L::prop();
  LObj type0 = L::type0();
  LObj l1 = L::lvl_one();

  // ---- Setup test environment (verified via diff_add_decl too!) ----
  // 1. FuzzPair (A B : Type) : Type
  {
    LObj it = L::mk_ind_type(
        "FuzzPair",
        L::pi("A", type0, L::pi("B", type0, type0)),
        {L::mk_ctor("FuzzPair.mk",
                    L::pi("A", type0, L::pi("B", type0,
                      L::pi("a", L::bvar(1), L::pi("b", L::bvar(1),
                        L::appn(L::cnst("FuzzPair"), {L::bvar(3), L::bvar(2)}))))))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzPair", L::decl_induct({}, 2, {it}));
  }
  // 2. FuzzTriple (A B C : Type) : Type
  {
    LObj it = L::mk_ind_type(
        "FuzzTriple",
        L::pi("A", type0, L::pi("B", type0, L::pi("C", type0, type0))),
        {L::mk_ctor("FuzzTriple.mk",
                    L::pi("A", type0, L::pi("B", type0, L::pi("C", type0,
                      L::pi("a", L::bvar(2), L::pi("b", L::bvar(2), L::pi("c", L::bvar(2),
                        L::appn(L::cnst("FuzzTriple"), {L::bvar(5), L::bvar(4), L::bvar(3)}))))))))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzTriple", L::decl_induct({}, 3, {it}));
  }
  // 3. FuzzOuter : Type (nested struct containing FuzzPair Nat Nat)
  LObj pairNN = L::appn(L::cnst("FuzzPair"), {natT, natT});
  {
    LObj it = L::mk_ind_type(
        "FuzzOuter", type0,
        {L::mk_ctor("FuzzOuter.mk",
                    L::pi("p", pairNN, L::pi("k", natT, L::cnst("FuzzOuter"))))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzOuter", L::decl_induct({}, 0, {it}));
  }
  // 4. FuzzUnit : Type (0-field unit-like)
  {
    LObj it = L::mk_ind_type(
        "FuzzUnit", type0,
        {L::mk_ctor("FuzzUnit.mk", L::cnst("FuzzUnit"))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzUnit", L::decl_induct({}, 0, {it}));
  }
  // 5. FuzzUnitP (A : Type) : Type (parametric 0-field unit-like)
  {
    LObj it = L::mk_ind_type(
        "FuzzUnitP", L::pi("A", type0, type0),
        {L::mk_ctor("FuzzUnitP.mk", L::pi("A", type0, L::app(L::cnst("FuzzUnitP"), L::bvar(0))))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzUnitP", L::decl_induct({}, 1, {it}));
  }
  // 6. FuzzK (A : Type) (a : A) : A -> Prop (K-like Prop structure)
  {
    LObj it = L::mk_ind_type(
        "FuzzK",
        L::pi("A", type0, L::pi("a", L::bvar(0), L::pi("b", L::bvar(1), prop))),
        {L::mk_ctor("FuzzK.refl",
                    L::pi("A", type0, L::pi("a", L::bvar(0),
                      L::appn(L::cnst("FuzzK"), {L::bvar(1), L::bvar(0), L::bvar(0)}))))},
        false, true, false, false, true);
    env = add_setup_decl(pool, st, env, "FuzzK", L::decl_induct({}, 2, {it}));
  }
  // 7. FuzzPropStruct (P Q : Prop) : Prop (Prop struct with Prop fields -> valid proj)
  {
    LObj it = L::mk_ind_type(
        "FuzzPropStruct",
        L::pi("P", prop, L::pi("Q", prop, prop)),
        {L::mk_ctor("FuzzPropStruct.mk",
                    L::pi("P", prop, L::pi("Q", prop,
                      L::pi("p", L::bvar(1), L::pi("q", L::bvar(1),
                        L::appn(L::cnst("FuzzPropStruct"), {L::bvar(3), L::bvar(2)}))))))},
        false, false, true, true, true);
    env = add_setup_decl(pool, st, env, "FuzzPropStruct", L::decl_induct({}, 2, {it}));
  }
  // 8. FuzzPropWrap (A : Type) : Prop (Prop wrapping Type -> invalid proj into Type!)
  {
    LObj it = L::mk_ind_type(
        "FuzzPropWrap",
        L::pi("A", type0, prop),
        {L::mk_ctor("FuzzPropWrap.mk",
                    L::pi("A", type0, L::pi("a", L::bvar(0),
                      L::app(L::cnst("FuzzPropWrap"), L::bvar(1)))))},
        true, false, false, false, false);
    env = add_setup_decl(pool, st, env, "FuzzPropWrap", L::decl_induct({}, 1, {it}));
  }
  // 9. Definitions with varied ReducibilityHints + opaque + theorems + axioms
  LObj natToNat = L::arrow(natT, natT);
  LObj add1Lam = L::lam("x", natT, L::appn(L::cnst("Nat.add"), {L::bvar(0), L::lit_nat_u64(1)}));
  env = add_setup_decl(pool, st, env, "fuzzAbbrev",
      L::decl_defn("fuzzAbbrev", {}, natToNat, add1Lam, L::hints_abbrev()));
  env = add_setup_decl(pool, st, env, "fuzzReg1",
      L::decl_defn("fuzzReg1", {}, natToNat, add1Lam, L::hints_regular(1)));
  env = add_setup_decl(pool, st, env, "fuzzReg5",
      L::decl_defn("fuzzReg5", {}, natToNat,
                   L::lam("x", natT, L::app(L::cnst("fuzzReg1"), L::bvar(0))), L::hints_regular(5)));
  env = add_setup_decl(pool, st, env, "fuzzReg10",
      L::decl_defn("fuzzReg10", {}, natToNat,
                   L::lam("x", natT, L::app(L::cnst("fuzzReg5"), L::bvar(0))), L::hints_regular(10)));
  env = add_setup_decl(pool, st, env, "fuzzOpaqueHint",
      L::decl_defn("fuzzOpaqueHint", {}, natToNat, add1Lam, L::hints_opaque()));
  env = add_setup_decl(pool, st, env, "fuzzOpaqueDecl",
      L::decl_opaque("fuzzOpaqueDecl", {}, natT, L::lit_nat_u64(42)));
  LObj eq11 = L::appn(L::cnst("Eq", {l1}), {natT, L::lit_nat_u64(1), L::lit_nat_u64(1)});
  LObj refl1 = L::appn(L::cnst("Eq.refl", {l1}), {natT, L::lit_nat_u64(1)});
  env = add_setup_decl(pool, st, env, "fuzzThm1", L::decl_thm("fuzzThm1", {}, eq11, refl1));
  env = add_setup_decl(pool, st, env, "fuzzThm2", L::decl_thm("fuzzThm2", {}, eq11, refl1));

  env = add_setup_decl(pool, st, env, "fuzzAxNat", L::decl_axiom("fuzzAxNat", {}, natT));
  env = add_setup_decl(pool, st, env, "fuzzAxNat2", L::decl_axiom("fuzzAxNat2", {}, natT));
  env = add_setup_decl(pool, st, env, "fuzzAxPair", L::decl_axiom("fuzzAxPair", {}, pairNN));
  env = add_setup_decl(pool, st, env, "fuzzAxOuter", L::decl_axiom("fuzzAxOuter", {}, L::cnst("FuzzOuter")));
  env = add_setup_decl(pool, st, env, "fuzzAxUnit1", L::decl_axiom("fuzzAxUnit1", {}, L::cnst("FuzzUnit")));
  env = add_setup_decl(pool, st, env, "fuzzAxUnit2", L::decl_axiom("fuzzAxUnit2", {}, L::cnst("FuzzUnit")));
  env = add_setup_decl(pool, st, env, "fuzzAxUnitP1",
      L::decl_axiom("fuzzAxUnitP1", {}, L::app(L::cnst("FuzzUnitP"), natT)));
  env = add_setup_decl(pool, st, env, "fuzzAxUnitP2",
      L::decl_axiom("fuzzAxUnitP2", {}, L::app(L::cnst("FuzzUnitP"), natT)));
  env = add_setup_decl(pool, st, env, "fuzzAxK",
      L::decl_axiom("fuzzAxK", {}, L::appn(L::cnst("FuzzK"), {natT, L::lit_nat_u64(0), L::lit_nat_u64(0)})));
  env = add_setup_decl(pool, st, env, "fuzzAxKDiff",
      L::decl_axiom("fuzzAxKDiff", {}, L::appn(L::cnst("FuzzK"), {natT, L::lit_nat_u64(0), L::cnst("fuzzAxNat")})));
  env = add_setup_decl(pool, st, env, "fuzzAxEq",
      L::decl_axiom("fuzzAxEq", {}, L::appn(L::cnst("Eq", {l1}), {natT, L::lit_nat_u64(0), L::lit_nat_u64(0)})));
  env = add_setup_decl(pool, st, env, "fuzzAxPropWrap",
      L::decl_axiom("fuzzAxPropWrap", {}, L::app(L::cnst("FuzzPropWrap"), natT)));
  env = add_setup_decl(pool, st, env, "fuzzAxPropStruct",
      L::decl_axiom("fuzzAxPropStruct", {}, L::appn(L::cnst("FuzzPropStruct"), {L::cnst("True"), L::cnst("True")})));
  env = add_setup_decl(pool, st, env, "fuzzAxRel",
      L::decl_axiom("fuzzAxRel", {}, L::arrow(natT, L::arrow(natT, prop))));
  LObj quotRel = L::appn(L::cnst("Quot", {l1}), {natT, L::cnst("fuzzAxRel")});
  env = add_setup_decl(pool, st, env, "fuzzAxQuot", L::decl_axiom("fuzzAxQuot", {}, quotRel));
  env = add_setup_decl(pool, st, env, "fuzzDefQuotMk",
      L::decl_defn("fuzzDefQuotMk", {}, quotRel,
                   L::appn(L::cnst("Quot.mk", {l1}), {natT, L::cnst("fuzzAxRel"), L::lit_nat_u64(7)})));
  env = add_setup_decl(pool, st, env, "fuzzDefPair",
      L::decl_defn("fuzzDefPair", {}, pairNN,
                   L::appn(L::cnst("FuzzPair.mk"), {natT, natT, L::lit_nat_u64(10), L::lit_nat_u64(20)})));
  env = add_setup_decl(pool, st, env, "fuzzAxFn", L::decl_axiom("fuzzAxFn", {}, natToNat));
  env = add_setup_decl(pool, st, env, "fuzzAxQuotSound",
      L::decl_axiom("fuzzAxQuotSound", {},
        L::pi("a", natT, L::pi("b", natT,
          L::arrow(L::appn(L::cnst("fuzzAxRel"), {L::bvar(1), L::bvar(0)}),
                   L::appn(L::cnst("Eq", {l1}),
                           {natT, L::app(L::cnst("fuzzAxFn"), L::bvar(2)),
                                  L::app(L::cnst("fuzzAxFn"), L::bvar(1))}))))));
  // Helper function returning Nat -> Nat for Quot.lift trailing-arg forwarding
  LObj natToNatToNat = L::arrow(natT, natToNat);
  env = add_setup_decl(pool, st, env, "fuzzAxFn2", L::decl_axiom("fuzzAxFn2", {}, natToNatToNat));
  env = add_setup_decl(pool, st, env, "fuzzAxQuotSound2",
      L::decl_axiom("fuzzAxQuotSound2", {},
        L::pi("a", natT, L::pi("b", natT,
          L::arrow(L::appn(L::cnst("fuzzAxRel"), {L::bvar(1), L::bvar(0)}),
                   L::appn(L::cnst("Eq", {l1}),
                           {natToNat, L::app(L::cnst("fuzzAxFn2"), L::bvar(2)),
                                      L::app(L::cnst("fuzzAxFn2"), L::bvar(1))}))))));

  LObj kenv = kenv_of_env(env);

  // ---- Section A: Nat literal arithmetic (small, 64-bit boundary, multi-limb MPZ, 128 MB guard) ----
  std::vector<LObj> nat_vals = {
    L::lit_nat_u64(0), L::lit_nat_u64(1), L::lit_nat_u64(2), L::lit_nat_u64(3),
    L::lit_nat_u64(7), L::lit_nat_u64(31), L::lit_nat_u64(63), L::lit_nat_u64(64),
    L::lit_nat_u64(65), L::lit_nat_u64(255), L::lit_nat_u64(0xFFFFFFFFULL),
    L::lit_nat_u64(0x100000000ULL),
    L::lit_nat_u64(0x7FFFFFFFFFFFFFFFULL), // 2^63 - 1 (max small scalar!)
    L::lit_nat_u64(0x8000000000000000ULL), // 2^63 (first MPZ!)
    L::lit_nat_u64(0xFFFFFFFFFFFFFFFFULL), // 2^64 - 1
    L::lit_nat_dec("18446744073709551616"), // 2^64
    L::lit_nat_dec("340282366920938463463374607431768211455"), // 2^128 - 1
    L::lit_nat_dec("340282366920938463463374607431768211456"), // 2^128
    L::lit_nat_dec("115792089237316195423570985008687907853269984665640564039457584007913129639935"), // 2^256 - 1
    L::lit_nat_dec("115792089237316195423570985008687907853269984665640564039457584007913129639936"), // 2^256
    L::lit_nat_dec("987654321098765432109876543210987654321098765432109876543210"),
  };

  // All 14 binary Nat ops across sampled pairs
  static const char* const nat_binops[14] = {
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "Nat.pow"
  };

  // Nat.succ & Nat.zero
  for (size_t i = 0; i < nat_vals.size(); i++) {
    LObj e = L::app(L::cnst("Nat.succ"), nat_vals[i]);
    diff_whnf(pool, st, "A_succ_" + std::to_string(i), env, kenv, e);
    if (i < 12) {
      diff_defeq(pool, st, "A_succ_deq_" + std::to_string(i), env, kenv,
                 e, L::appn(L::cnst("Nat.add"), {nat_vals[i], L::lit_nat_u64(1)}));
    }
  }
  diff_whnf(pool, st, "A_zero_whnf", env, kenv, L::cnst("Nat.zero"));
  diff_defeq(pool, st, "A_zero_lit", env, kenv, L::cnst("Nat.zero"), L::lit_nat_u64(0));
  diff_defeq(pool, st, "A_succ0_lit1", env, kenv,
             L::app(L::cnst("Nat.succ"), L::cnst("Nat.zero")), L::lit_nat_u64(1));

  // Binary Nat ops (safe exponents/shifts first)
  std::vector<LObj> small_exps = {
    L::lit_nat_u64(0), L::lit_nat_u64(1), L::lit_nat_u64(2),
    L::lit_nat_u64(5), L::lit_nat_u64(31), L::lit_nat_u64(64), L::lit_nat_u64(130)
  };
  for (int op_i = 0; op_i < 14; op_i++) {
    const char* op = nat_binops[op_i];
    bool is_pow = (op_i == 13);
    bool is_shl = (op_i == 11);
    for (int k = 0; k < 32; k++) {
      LObj a = nat_vals[rng.next_u32((uint32_t)nat_vals.size())];
      LObj b = (is_pow || is_shl)
          ? small_exps[rng.next_u32((uint32_t)small_exps.size())]
          : nat_vals[rng.next_u32((uint32_t)nat_vals.size())];
      if (is_pow && rng.next_u32(4) > 0) {
        // Keep base modest for non-tiny pow so we don't blow memory unintentionally
        a = nat_vals[rng.next_u32(14)];
        b = small_exps[rng.next_u32(5)];
      }
      LObj e = L::appn(L::cnst(op), {a, b});
      diff_whnf(pool, st, "A_op_" + std::to_string(op_i) + "_" + std::to_string(k), env, kenv, e);
    }
  }

  // Targeted multi-limb + 128 MB overflow guard + UINT_MAX boundary cases!
  struct NamedExpr { const char* id; LObj e; };
  LObj u32_max = L::lit_nat_u64(0xFFFFFFFFULL);
  LObj u32_over = L::lit_nat_u64(0x100000000ULL);
  LObj exp_2_30 = L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::lit_nat_u64(30)});
  std::vector<NamedExpr> nat_edges = {
    {"pow_0_0",           L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(0), L::lit_nat_u64(0)})},
    {"pow_0_u32max",      L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(0), u32_max})},
    {"pow_0_u32over",     L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(0), u32_over})},
    {"pow_1_u32max",      L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(1), u32_max})},
    {"pow_1_u32over",     L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(1), u32_over})},
    {"pow_2_huge_128mb",  L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), exp_2_30})},
    {"pow_2_exact_128mb", L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::lit_nat_u64(1073741824ULL)})},
    {"pow_2_over_128mb",  L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::lit_nat_u64(1073741825ULL)})},
    {"pow_3_over_128mb",  L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(3), L::lit_nat_u64(700000000ULL)})},
    {"pow_big_u32over",   L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), u32_over})},
    {"shl_0_huge",        L::appn(L::cnst("Nat.shiftLeft"), {L::lit_nat_u64(0), exp_2_30})},
    {"shl_0_u32over",     L::appn(L::cnst("Nat.shiftLeft"), {L::lit_nat_u64(0), u32_over})},
    {"shl_1_huge_128mb",  L::appn(L::cnst("Nat.shiftLeft"), {L::lit_nat_u64(1), exp_2_30})},
    {"shl_1_over_128mb",  L::appn(L::cnst("Nat.shiftLeft"), {L::lit_nat_u64(1), L::lit_nat_u64(1073741825ULL)})},
    {"shl_1_u32over",     L::appn(L::cnst("Nat.shiftLeft"), {L::lit_nat_u64(1), u32_over})},
    {"shr_big_u32max",    L::appn(L::cnst("Nat.shiftRight"), {nat_vals[19], u32_max})},
    {"shr_big_u32over",   L::appn(L::cnst("Nat.shiftRight"), {nat_vals[19], u32_over})},
    {"shr_0_u32over",     L::appn(L::cnst("Nat.shiftRight"), {L::lit_nat_u64(0), u32_over})},
    {"div_big_0",         L::appn(L::cnst("Nat.div"), {nat_vals[18], L::lit_nat_u64(0)})},
    {"mod_big_0",         L::appn(L::cnst("Nat.mod"), {nat_vals[18], L::lit_nat_u64(0)})},
    {"sub_underflow_mpz", L::appn(L::cnst("Nat.sub"), {nat_vals[15], nat_vals[18]})},
    {"sub_eq_mpz",        L::appn(L::cnst("Nat.sub"), {nat_vals[18], nat_vals[18]})},
    {"sub_mpz_to_small",  L::appn(L::cnst("Nat.sub"), {nat_vals[13], L::lit_nat_u64(1)})},
    {"add_small_to_mpz",  L::appn(L::cnst("Nat.add"), {nat_vals[12], L::lit_nat_u64(1)})},
    {"gcd_0_mpz",         L::appn(L::cnst("Nat.gcd"), {L::lit_nat_u64(0), nat_vals[18]})},
    {"gcd_mpz_0",         L::appn(L::cnst("Nat.gcd"), {nat_vals[18], L::lit_nat_u64(0)})},
    {"gcd_mpz_mpz",       L::appn(L::cnst("Nat.gcd"), {nat_vals[18], nat_vals[20]})},
    {"land_mpz_small",    L::appn(L::cnst("Nat.land"), {nat_vals[18], L::lit_nat_u64(0xFF)})},
    {"xor_self_mpz",      L::appn(L::cnst("Nat.xor"), {nat_vals[19], nat_vals[19]})},
    {"lor_mpz_zero",      L::appn(L::cnst("Nat.lor"), {nat_vals[19], L::lit_nat_u64(0)})},
    {"nat_sym_add",       L::appn(L::cnst("Nat.add"), {L::cnst("fuzzAxNat"), L::lit_nat_u64(0)})},
    {"nat_sym_mul",       L::appn(L::cnst("Nat.mul"), {L::lit_nat_u64(0), L::cnst("fuzzAxNat")})},
    {"nat_sym_succ",      L::app(L::cnst("Nat.succ"), L::cnst("fuzzAxNat"))},
  };
  for (const auto& ne : nat_edges) {
    diff_whnf(pool, st, std::string("A_edge_") + ne.id, env, kenv, ne.e);
  }
  // DefEq on Nat overflow guard & symbolic offset arithmetic
  diff_defeq(pool, st, "A_deq_pow_overflow", env, kenv,
             L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), exp_2_30}), L::lit_nat_u64(0));
  diff_defeq(pool, st, "A_deq_offset_sym", env, kenv,
             L::app(L::cnst("Nat.succ"), L::app(L::cnst("Nat.succ"), L::cnst("fuzzAxNat"))),
             L::appn(L::cnst("Nat.add"), {L::cnst("fuzzAxNat"), L::lit_nat_u64(2)}));
  diff_defeq(pool, st, "A_deq_mpz_mul", env, kenv,
             L::appn(L::cnst("Nat.mul"), {L::lit_nat_u64(0x100000000ULL), L::lit_nat_u64(0x100000000ULL)}),
             L::lit_nat_dec("18446744073709551616"));

  // ---- Section B: String.ofList & UTF-8 edge cases ----
  std::vector<std::string> utf8_samples = {
    "", "a", "abc", "hello world!",
    std::string("\x00", 1), std::string("a\x00b", 3),
    "\xc2\x80", "\xc3\xa9", "\xce\xbb", "\xdf\xbf", // 2-byte UTF-8 boundaries
    "\xe0\xa0\x80", "\xe2\x88\x80", "\xe2\x86\x92", "\xe4\xb8\xad", "\xed\x9f\xbf", "\xee\x80\x80", "\xef\xbf\xbf", // 3-byte
    "\xf0\x90\x80\x80", "\xf0\x9d\x84\x9e", "\xf0\x9f\x9a\x80", "\xf4\x8f\xbf\xbf", // 4-byte up to U+10FFFF
    "a\xc3\xa9\xe2\x88\x80\xf0\x9f\x9a\x80z", // mixed 1+2+3+4 byte
  };
  for (size_t i = 0; i < utf8_samples.size(); i++) {
    LObj sl = L::lit_str(utf8_samples[i]);
    LObj ofl = utf8_to_string_oflist(utf8_samples[i]);
    diff_whnf(pool, st, "B_str_whnf_" + std::to_string(i), env, kenv, sl);
    diff_whnf(pool, st, "B_ofl_whnf_" + std::to_string(i), env, kenv, ofl);
    diff_defeq(pool, st, "B_str_ofl_eq_" + std::to_string(i), env, kenv, sl, ofl);
    diff_defeq(pool, st, "B_ofl_str_eq_" + std::to_string(i), env, kenv, ofl, sl);
    if (i > 0) {
      diff_defeq(pool, st, "B_str_neq_" + std::to_string(i), env, kenv,
                 sl, L::lit_str(utf8_samples[i - 1]));
      diff_defeq(pool, st, "B_ofl_neq_" + std::to_string(i), env, kenv,
                 sl, utf8_to_string_oflist(utf8_samples[i - 1]));
    }
    diff_check(pool, st, "B_str_chk_" + std::to_string(i), env, kenv, sl);
  }
  // String.rec on string literal (forces str_lit_to_ctor inside recursor reduction!)
  {
    LObj strT = L::cnst("String");
    LObj motive = L::lam("_", strT, natT);
    LObj minor = L::lam("_", L::app(L::cnst("List", {L::lvl_zero()}), L::cnst("Char")), L::lit_nat_u64(99));
    for (size_t i = 0; i < 6; i++) {
      LObj app_rec = L::appn(L::cnst("String.rec", {l1}), {motive, minor, L::lit_str(utf8_samples[i])});
      diff_whnf(pool, st, "B_str_rec_" + std::to_string(i), env, kenv, app_rec);
    }
  }

  // ---- Section C: Structure Eta, Projections, Nested Structs, Unit-like, K-like, eta_expand_iota_reduce_recursor ----
  LObj axPair = L::cnst("fuzzAxPair");
  LObj axOuter = L::cnst("fuzzAxOuter");
  LObj p0 = L::proj("FuzzPair", 0, axPair);
  LObj p1 = L::proj("FuzzPair", 1, axPair);
  LObj etaPair = L::appn(L::cnst("FuzzPair.mk"), {natT, natT, p0, p1});
  LObj swapPair = L::appn(L::cnst("FuzzPair.mk"), {natT, natT, p1, p0});

  diff_defeq(pool, st, "C_struct_eta_lr", env, kenv, axPair, etaPair);
  diff_defeq(pool, st, "C_struct_eta_rl", env, kenv, etaPair, axPair);
  diff_defeq(pool, st, "C_struct_eta_neg", env, kenv, axPair, swapPair);
  // Partial-app structure eta: (fun b => FuzzPair.mk Nat Nat p0 b) p1 =?= axPair
  LObj partEta = L::app(L::lam("b", natT, L::appn(L::cnst("FuzzPair.mk"), {natT, natT, p0, L::bvar(0)})), p1);
  diff_defeq(pool, st, "C_struct_eta_partial", env, kenv, partEta, axPair);
  // Nested structure eta
  LObj o0 = L::proj("FuzzOuter", 0, axOuter);
  LObj o1 = L::proj("FuzzOuter", 1, axOuter);
  LObj etaOuter = L::appn(L::cnst("FuzzOuter.mk"), {
      L::appn(L::cnst("FuzzPair.mk"), {natT, natT, L::proj("FuzzPair", 0, o0), L::proj("FuzzPair", 1, o0)}),
      o1});
  diff_defeq(pool, st, "C_nested_eta_lr", env, kenv, axOuter, etaOuter);
  diff_defeq(pool, st, "C_nested_eta_rl", env, kenv, etaOuter, axOuter);
  // Projections on concrete, nested, let-bound, and def-bound structs
  LObj mkPair1020 = L::appn(L::cnst("FuzzPair.mk"), {natT, natT, L::lit_nat_u64(10), L::lit_nat_u64(20)});
  LObj mkOuter = L::appn(L::cnst("FuzzOuter.mk"), {mkPair1020, L::lit_nat_u64(30)});
  diff_whnf(pool, st, "C_proj_0", env, kenv, L::proj("FuzzPair", 0, mkPair1020));
  diff_whnf(pool, st, "C_proj_1", env, kenv, L::proj("FuzzPair", 1, mkPair1020));
  diff_whnf(pool, st, "C_proj_nested_0_0", env, kenv, L::proj("FuzzPair", 0, L::proj("FuzzOuter", 0, mkOuter)));
  diff_whnf(pool, st, "C_proj_nested_0_1", env, kenv, L::proj("FuzzPair", 1, L::proj("FuzzOuter", 0, mkOuter)));
  diff_whnf(pool, st, "C_proj_nested_1", env, kenv, L::proj("FuzzOuter", 1, mkOuter));
  diff_whnf(pool, st, "C_proj_def", env, kenv, L::proj("FuzzPair", 1, L::cnst("fuzzDefPair")));
  diff_whnf(pool, st, "C_proj_let", env, kenv, L::proj("FuzzPair", 0, L::letE("p", pairNN, mkPair1020, L::bvar(0))));
  diff_whnf(pool, st, "C_proj_ax_stuck", env, kenv, L::proj("FuzzPair", 0, axPair));
  diff_check(pool, st, "C_proj_prop_valid", env, kenv, L::proj("FuzzPropStruct", 0, L::cnst("fuzzAxPropStruct")));
  diff_check(pool, st, "C_proj_prop_invalid", env, kenv, L::proj("FuzzPropWrap", 0, L::cnst("fuzzAxPropWrap")));
  diff_check(pool, st, "C_proj_oob", env, kenv, L::proj("FuzzPair", 2, axPair));

  // Unit-like structures (`is_unit_like`)
  diff_defeq(pool, st, "C_unit_ax_ax", env, kenv, L::cnst("fuzzAxUnit1"), L::cnst("fuzzAxUnit2"));
  diff_defeq(pool, st, "C_unit_ax_mk", env, kenv, L::cnst("fuzzAxUnit1"), L::cnst("FuzzUnit.mk"));
  diff_defeq(pool, st, "C_unit_mk_ax", env, kenv, L::cnst("FuzzUnit.mk"), L::cnst("fuzzAxUnit2"));
  diff_defeq(pool, st, "C_unitp_ax_ax", env, kenv, L::cnst("fuzzAxUnitP1"), L::cnst("fuzzAxUnitP2"));
  diff_defeq(pool, st, "C_unitp_ax_mk", env, kenv, L::cnst("fuzzAxUnitP1"),
             L::app(L::cnst("FuzzUnitP.mk"), natT));

  // K-like reduction (`to_cnstr_when_K`)
  {
    LObj motiveEq = L::lam("x", natT, L::lam("_", L::appn(L::cnst("Eq", {l1}), {natT, L::lit_nat_u64(0), L::bvar(0)}), natT));
    LObj eqRec = L::appn(L::cnst("Eq.rec", {l1, l1}),
                         {natT, L::lit_nat_u64(0), motiveEq, L::lit_nat_u64(77),
                          L::lit_nat_u64(0), L::cnst("fuzzAxEq")});
    diff_whnf(pool, st, "C_k_eq_rec_whnf", env, kenv, eqRec);
    diff_defeq(pool, st, "C_k_eq_rec_deq", env, kenv, eqRec, L::lit_nat_u64(77));

    LObj motiveK = L::lam("x", natT, L::lam("_", L::appn(L::cnst("FuzzK"), {natT, L::lit_nat_u64(0), L::bvar(0)}), natT));
    LObj kRecOk = L::appn(L::cnst("FuzzK.rec", {l1}),
                          {natT, L::lit_nat_u64(0), motiveK, L::lit_nat_u64(88),
                           L::lit_nat_u64(0), L::cnst("fuzzAxK")});
    diff_whnf(pool, st, "C_k_custom_whnf", env, kenv, kRecOk);
    diff_defeq(pool, st, "C_k_custom_deq", env, kenv, kRecOk, L::lit_nat_u64(88));
    // Non-matching index -> K-reduction MUST NOT fire!
    LObj kRecStuck = L::appn(L::cnst("FuzzK.rec", {l1}),
                             {natT, L::lit_nat_u64(0), motiveK, L::lit_nat_u64(88),
                              L::cnst("fuzzAxNat"), L::cnst("fuzzAxKDiff")});
    diff_whnf(pool, st, "C_k_custom_stuck", env, kenv, kRecStuck);
    diff_defeq(pool, st, "C_k_custom_stuck_neq", env, kenv, kRecStuck, L::lit_nat_u64(88));
  }

  // `eta_expand_iota_reduce_recursor` (recursor on non-ctor structure major premise & eta-convertible lambdas)
  {
    LObj motiveP = L::lam("_", pairNN, natT);
    LObj minorP = L::lam("a", natT, L::lam("b", natT, L::appn(L::cnst("Nat.add"), {L::bvar(1), L::bvar(0)})));
    LObj pairRecAx = L::appn(L::cnst("FuzzPair.rec", {l1}), {natT, natT, motiveP, minorP, axPair});
    LObj pairAddProj = L::appn(L::cnst("Nat.add"), {p0, p1});
    diff_whnf(pool, st, "C_eta_rec_pair_whnf", env, kenv, pairRecAx);
    diff_defeq(pool, st, "C_eta_rec_pair_deq", env, kenv, pairRecAx, pairAddProj);
    diff_defeq(pool, st, "C_eta_rec_pair_deq_rev", env, kenv, pairAddProj, pairRecAx);
    // Partial recursor eta-expansion inside lambda:
    LObj lamPairRec = L::lam("p", pairNN,
        L::appn(L::cnst("FuzzPair.rec", {l1}), {natT, natT, motiveP, minorP, L::bvar(0)}));
    LObj lamProjAdd = L::lam("p", pairNN,
        L::appn(L::cnst("Nat.add"), {L::proj("FuzzPair", 0, L::bvar(0)), L::proj("FuzzPair", 1, L::bvar(0))}));
    diff_defeq(pool, st, "C_eta_rec_lam_deq", env, kenv, lamPairRec, lamProjAdd);
    // Partial app recursor without major premise!
    LObj partPairRec = L::appn(L::cnst("FuzzPair.rec", {l1}), {natT, natT, motiveP, minorP});
    diff_defeq(pool, st, "C_eta_rec_part_deq", env, kenv, partPairRec, lamProjAdd);
    diff_defeq(pool, st, "C_eta_rec_part_deq_rev", env, kenv, lamProjAdd, partPairRec);
    // Standard function eta
    diff_defeq(pool, st, "C_fun_eta", env, kenv,
               L::cnst("fuzzAxFn"), L::lam("x", natT, L::app(L::cnst("fuzzAxFn"), L::bvar(0))));
  }

  // ---- Section D: Quot.lift & Quot.ind reduction ----
  {
    LObj qMk5 = L::appn(L::cnst("Quot.mk", {l1}), {natT, L::cnst("fuzzAxRel"), L::lit_nat_u64(5)});
    LObj qLiftDirect = L::appn(L::cnst("Quot.lift", {l1, l1}),
        {natT, L::cnst("fuzzAxRel"), natT, L::cnst("fuzzAxFn"), L::cnst("fuzzAxQuotSound"), qMk5});
    diff_whnf(pool, st, "D_quot_lift_direct", env, kenv, qLiftDirect);
    diff_defeq(pool, st, "D_quot_lift_direct_deq", env, kenv,
               qLiftDirect, L::app(L::cnst("fuzzAxFn"), L::lit_nat_u64(5)));

    // Unfolding defn major premise (`fuzzDefQuotMk` -> `Quot.mk _ 7`)
    LObj qLiftDef = L::appn(L::cnst("Quot.lift", {l1, l1}),
        {natT, L::cnst("fuzzAxRel"), natT, L::cnst("fuzzAxFn"), L::cnst("fuzzAxQuotSound"),
         L::cnst("fuzzDefQuotMk")});
    diff_whnf(pool, st, "D_quot_lift_def", env, kenv, qLiftDef);
    diff_defeq(pool, st, "D_quot_lift_def_deq", env, kenv,
               qLiftDef, L::app(L::cnst("fuzzAxFn"), L::lit_nat_u64(7)));

    // Trailing argument forwarding after Quot.lift
    LObj qLiftOver = L::appn(L::cnst("Quot.lift", {l1, l1}),
        {natT, L::cnst("fuzzAxRel"), natToNat, L::cnst("fuzzAxFn2"), L::cnst("fuzzAxQuotSound2"),
         qMk5, L::lit_nat_u64(9)});
    diff_whnf(pool, st, "D_quot_lift_over", env, kenv, qLiftOver);
    diff_defeq(pool, st, "D_quot_lift_over_deq", env, kenv,
               qLiftOver, L::appn(L::cnst("fuzzAxFn2"), {L::lit_nat_u64(5), L::lit_nat_u64(9)}));

    // Stuck Quot.lift (axiom major) & partial Quot.lift
    LObj qLiftStuck = L::appn(L::cnst("Quot.lift", {l1, l1}),
        {natT, L::cnst("fuzzAxRel"), natT, L::cnst("fuzzAxFn"), L::cnst("fuzzAxQuotSound"),
         L::cnst("fuzzAxQuot")});
    diff_whnf(pool, st, "D_quot_lift_stuck", env, kenv, qLiftStuck);
    LObj qLiftPart = L::appn(L::cnst("Quot.lift", {l1, l1}),
        {natT, L::cnst("fuzzAxRel"), natT, L::cnst("fuzzAxFn"), L::cnst("fuzzAxQuotSound")});
    diff_whnf(pool, st, "D_quot_lift_part", env, kenv, qLiftPart);

    // Quot.ind reduction (direct, defn-unfolded, stuck)
    LObj qIndMotive = L::lam("_", quotRel, L::cnst("True"));
    LObj qIndMinor = L::lam("_", natT, L::cnst("True.intro"));
    LObj qIndDirect = L::appn(L::cnst("Quot.ind", {l1}),
        {natT, L::cnst("fuzzAxRel"), qIndMotive, qIndMinor, qMk5});
    diff_whnf(pool, st, "D_quot_ind_direct", env, kenv, qIndDirect);
    diff_defeq(pool, st, "D_quot_ind_deq", env, kenv, qIndDirect, L::cnst("True.intro"));
    LObj qIndDef = L::appn(L::cnst("Quot.ind", {l1}),
        {natT, L::cnst("fuzzAxRel"), qIndMotive, qIndMinor, L::cnst("fuzzDefQuotMk")});
    diff_whnf(pool, st, "D_quot_ind_def", env, kenv, qIndDef);
    LObj qIndStuck = L::appn(L::cnst("Quot.ind", {l1}),
        {natT, L::cnst("fuzzAxRel"), qIndMotive, qIndMinor, L::cnst("fuzzAxQuot")});
    diff_whnf(pool, st, "D_quot_ind_stuck", env, kenv, qIndStuck);
  }

  // ---- Section E: letE Zeta, Lazy-Delta, ReducibilityHints, Theorem Opacity ----
  {
    LObj axN = L::cnst("fuzzAxNat");
    LObj axN2 = L::cnst("fuzzAxNat2");
    // letE zeta (dep + nondep + nested + shadowed)
    for (uint8_t nd = 0; nd <= 1; nd++) {
      LObj le1 = L::letE("x", natT, L::lit_nat_u64(5),
                         L::appn(L::cnst("Nat.add"), {L::bvar(0), L::lit_nat_u64(6)}), nd);
      diff_whnf(pool, st, "E_let_whnf_nd" + std::to_string(nd), env, kenv, le1);
      diff_defeq(pool, st, "E_let_deq_nd" + std::to_string(nd), env, kenv, le1, L::lit_nat_u64(11));
      LObj le2 = L::letE("x", natT, axN,
                         L::letE("x", natT, L::lit_nat_u64(3),
                                 L::appn(L::cnst("Nat.add"), {L::bvar(0), L::bvar(1)}), nd), nd);
      diff_whnf(pool, st, "E_let_shadow_nd" + std::to_string(nd), env, kenv, le2);
      diff_defeq(pool, st, "E_let_shadow_deq_nd" + std::to_string(nd), env, kenv,
                 le2, L::appn(L::cnst("Nat.add"), {L::lit_nat_u64(3), axN}));
    }

    // ReducibilityHints all-pairs comparison (abbrev, regular(1), regular(5), regular(10), opaque-hint)
    std::vector<const char*> hdefs = {"fuzzAbbrev", "fuzzReg1", "fuzzReg5", "fuzzReg10", "fuzzOpaqueHint"};
    for (size_t i = 0; i < hdefs.size(); i++) {
      diff_whnf(pool, st, std::string("E_hint_whnf_") + hdefs[i], env, kenv,
                L::app(L::cnst(hdefs[i]), axN));
      for (size_t j = 0; j < hdefs.size(); j++) {
        diff_defeq(pool, st, "E_hint_eq_" + std::to_string(i) + "_" + std::to_string(j),
                   env, kenv, L::app(L::cnst(hdefs[i]), axN), L::app(L::cnst(hdefs[j]), axN));
        diff_defeq(pool, st, "E_hint_neq_" + std::to_string(i) + "_" + std::to_string(j),
                   env, kenv, L::app(L::cnst(hdefs[i]), axN), L::app(L::cnst(hdefs[j]), axN2));
      }
    }
    // Opaque declaration vs definition/literal
    diff_whnf(pool, st, "E_opaque_whnf", env, kenv, L::cnst("fuzzOpaqueDecl"));
    diff_defeq(pool, st, "E_opaque_neq_42", env, kenv, L::cnst("fuzzOpaqueDecl"), L::lit_nat_u64(42));
    diff_defeq(pool, st, "E_opaque_eq_self", env, kenv, L::cnst("fuzzOpaqueDecl"), L::cnst("fuzzOpaqueDecl"));
    // Theorem opacity & proof irrelevance
    diff_whnf(pool, st, "E_thm_whnf", env, kenv, L::cnst("fuzzThm1"));
    diff_defeq(pool, st, "E_thm_proof_irrel", env, kenv, L::cnst("fuzzThm1"), L::cnst("fuzzThm2"));
    diff_defeq(pool, st, "E_thm_refl", env, kenv, L::cnst("fuzzThm1"), refl1);
  }

  // ---- Section F: 1,100 Randomized Expression Tree Fuzzer Cases (whnf + isDefEq + check) ----
  // Keep symbolic-mixed `atoms` using modest literals (0..7) so symbolic `Nat.add sym k`
  // terminates cleanly via Peano unfolding instead of attempting 2^64 unary `Nat.rec` steps;
  // put huge multi-limb MPZs in `closed_atoms` where `reduce_nat` evaluates in O(1)!
  std::vector<LObj> atoms = {
    L::lit_nat_u64(0), L::lit_nat_u64(1), L::lit_nat_u64(2), L::lit_nat_u64(3),
    L::lit_nat_u64(5), L::lit_nat_u64(7),
    L::cnst("fuzzAxNat"), L::cnst("fuzzOpaqueDecl"),
    L::proj("FuzzPair", 0, axPair), L::proj("FuzzPair", 1, axPair),
    L::proj("FuzzOuter", 1, axOuter)
  };
  std::vector<LObj> closed_atoms = {
    L::lit_nat_u64(0), L::lit_nat_u64(1), L::lit_nat_u64(2), L::lit_nat_u64(5),
    L::lit_nat_u64(13), L::lit_nat_u64(0x7FFFFFFFFFFFFFFFULL),
    L::lit_nat_u64(0x8000000000000000ULL), nat_vals[15], nat_vals[16], nat_vals[18]
  };

  for (uint32_t i = 0; i < 450; i++) {
    const auto& pool_atoms = (i % 2 == 0) ? atoms : closed_atoms;
    int d = 1 + (int)rng.next_u32(4);
    LObj e = rand_nat_expr(rng, d, pool_atoms);
    diff_whnf(pool, st, "F_rand_whnf_" + std::to_string(i), env, kenv, e);
    if (i % 3 == 0) {
      diff_check(pool, st, "F_rand_chk_" + std::to_string(i), env, kenv, e);
    }
  }
  for (uint32_t i = 0; i < 450; i++) {
    const auto& pool_atoms = (i % 2 == 0) ? atoms : closed_atoms;
    int d = 1 + (int)rng.next_u32(3);
    LObj a = rand_nat_expr(rng, d, pool_atoms);
    LObj b;
    if (i % 3 == 0) {
      // Transform a by wrapping in identity let / beta / pair-proj / mdata so defeq is TRUE!
      uint32_t tr = rng.next_u32(4);
      if (tr == 0) b = L::letE("z", natT, a, L::bvar(0), 0);
      else if (tr == 1) b = L::app(L::lam("z", natT, L::bvar(0)), a);
      else if (tr == 2) b = L::proj("FuzzPair", 0, L::appn(L::cnst("FuzzPair.mk"), {natT, natT, a, L::lit_nat_u64(0)}));
      else b = L::mdata_empty(a);
    } else if (i % 3 == 1) {
      // Compare with its whnf!
      LObj wr(lean_kernel_whnf(env.inc(), lean_mk_empty_local_ctx(lean_box(0)), a.inc()));
      if (!lean_is_scalar(wr.get()) && lean_obj_tag(wr.get()) == 1u) {
        lean_object* w = lean_ctor_get(wr.get(), 0u);
        lean_inc(w);
        b = LObj(w);
      } else {
        b = rand_nat_expr(rng, d, pool_atoms);
      }
    } else {
      b = rand_nat_expr(rng, d, pool_atoms);
    }
    diff_defeq(pool, st, "F_rand_deq_" + std::to_string(i), env, kenv, a, b);
  }

  st.elapsed_s = mono_sec() - t0;
  return st;
}
