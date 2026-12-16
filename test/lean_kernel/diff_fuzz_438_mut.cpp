// Suite 4 — All `Kernel.Exception` Tag Parity (`0..16`) + Declaration Mutation Fuzzer
// Target: >= 1,200 mutated + targeted declarations asserting 100% verdict + ConstantInfo +
// exact Kernel.Exception tag + live_objs == 0 parity against live upstream 4.38.0 `libleanshared.so`!

#include "diff_fuzz_438_common.hpp"
#include <unistd.h>
#include <sys/wait.h>

namespace {

static std::string mk_nm(const char* pfx, uint32_t& c) {
  return std::string(pfx) + "_" + std::to_string(++c);
}

// Build a deep nested lambda/app chain of depth `d` to trigger `deepRecursion` (tag 15)
static LObj mk_deep_expr(int d) {
  LObj natT = L::cnst("Nat");
  LObj e = L::lit_nat_u64(0);
  for (int i = 0; i < d; i++) {
    e = L::app(L::lam("x", natT, L::appn(L::cnst("Nat.add"), {L::bvar(0), L::lit_nat_u64(1)})), e);
  }
  return e;
}

// Build a `k`-step Nat.rec loop (`Nat.rec 0 (fun _ ih => Nat.add ih 1) k`).
static LObj mk_nat_rec_steps(uint64_t steps) {
  LObj natT = L::cnst("Nat");
  LObj l1 = L::lvl_one();
  LObj motive = L::lam("_", natT, natT);
  LObj minor = L::lam("_", natT, L::lam("ih", natT, L::appn(L::cnst("Nat.add"), {L::bvar(0), L::lit_nat_u64(1)})));
  return L::appn(L::cnst("Nat.rec", {l1}), {motive, L::lit_nat_u64(0), minor, L::lit_nat_u64(steps)});
}

// Direct C0 ingress guard test for R169-P1-1 (non-canonical 1-limb MPZ) & R169-P1-2 (bad non-scalar proj idx)
static void test_hostile_c0_ingress_guards(FkPool& pool, SuiteStats& st, const LObj& kenv) {
  pool.prepare_upstream_env(kenv.get());
  void* rt = &pool.rt;

  // Guard 1: Non-canonical 1-limb Literal.natVal MPZ (mp_size = 1, limb = 42 <= LK_MAX_SMALL_NAT)
  // Allocate a 1-limb heap MPZ using 2^63 (so lk_fk_alloc_mpz_limbs does not auto-canonicalize),
  // then mutate mp_d[0] = 42 in place to forge a hostile non-canonical 1-limb MPZ!
  {
    st.total++;
    LkFkEnvBuf lk_env;
    LkFkTcStateBuf tc_st;
    memset(&lk_env, 0, sizeof(lk_env));
    memset(&tc_st, 0, sizeof(tc_st));
    lk_fk_env_init(&lk_env, 0u);
    lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
    lk_fk_tc_state_init(&tc_st, rt, &lk_env);

    uint64_t limb = 0x8000000000000000ULL;
    uint64_t bad_mpz = lk_fk_alloc_mpz_limbs(rt, &limb, 1ULL);
    // LkMpz layout: +0: hdr(8B), +8: mp_alloc(4B), +12: mp_size(4B), +16: uint64_t* mp_d
    uint64_t* mp_d = *(uint64_t**)((uint8_t*)(uintptr_t)bad_mpz + 16u);
    mp_d[0] = 42ULL; // non-canonical small value inside heap MPZ!
    uint64_t bad_lit = lk_lit_mk_nat(rt, bad_mpz); // consumes bad_mpz
    uint64_t bad_expr = lk_expr_mk_lit(rt, bad_lit); // consumes bad_lit

    // Build defnDecl wrapping bad_expr as value
    LObj template_decl = L::decl_defn("S4_NonCanonMpz", {}, L::cnst("Nat"), L::lit_nat_u64(0));
    uint64_t imp_decl = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)template_decl.get());
    uint64_t dv = lk_ctor_get(imp_decl, 0u);
    uint64_t old_val = lk_ctor_get(dv, 1u);
    lk_ctor_set(dv, 1u, bad_expr);
    lk_fk_dec(rt, old_val);

    uint32_t rc = lk_fk_add_decl_lim(&tc_st, imp_decl, 1u, 1024ULL, 0ULL, nullptr);
    lk_fk_tc_state_destroy(&tc_st);
    lk_fk_env_destroy(rt, &lk_env);
    lk_fk_dec(rt, imp_decl);

    bool ok = (rc == 13u /* LK_ERR_OTHER */);
    if (!ok) {
      st.record_mismatch("S4_R169_noncanon_1limb_mpz", "INGRESS_ACCEPTED",
                         "expected rc=13, got rc=" + std::to_string(rc));
    } else {
      st.rejected++;
    }
    if (pool.check_leaks(st, "S4_R169_noncanon_1limb_mpz") != 0ULL) ok = false;
    if (ok) st.passed++;
  }

  // Guard 2: Hostile non-scalar Expr.proj idx that is NOT a canonical positive MPZ (e.g., a ctor!)
  {
    st.total++;
    LkFkEnvBuf lk_env;
    LkFkTcStateBuf tc_st;
    memset(&lk_env, 0, sizeof(lk_env));
    memset(&tc_st, 0, sizeof(tc_st));
    lk_fk_env_init(&lk_env, 0u);
    lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
    lk_fk_tc_state_init(&tc_st, rt, &lk_env);

    uint64_t bad_idx = lk_alloc_ctor(rt, 0u, 0u, 8u); // ctor(tag 0), NOT an MPZ!
    uint64_t sname = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)L::nm("Prod").get());
    uint64_t struct_e = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)L::lit_nat_u64(0).get());
    uint64_t bad_proj = lk_expr_mk_proj(rt, sname, bad_idx, struct_e);

    LObj template_decl = L::decl_defn("S4_BadProjIdxObj", {}, L::cnst("Nat"), L::lit_nat_u64(0));
    uint64_t imp_decl = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)template_decl.get());
    uint64_t dv = lk_ctor_get(imp_decl, 0u);
    uint64_t old_val = lk_ctor_get(dv, 1u);
    lk_ctor_set(dv, 1u, bad_proj);
    lk_fk_dec(rt, old_val);

    uint32_t rc = lk_fk_add_decl_lim(&tc_st, imp_decl, 1u, 1024ULL, 0ULL, nullptr);
    lk_fk_tc_state_destroy(&tc_st);
    lk_fk_env_destroy(rt, &lk_env);
    lk_fk_dec(rt, imp_decl);

    bool ok = (rc != 0u);
    if (!ok) {
      st.record_mismatch("S4_R169_bad_proj_idx_ctor", "INGRESS_ACCEPTED",
                         "non-MPZ heap object in Expr.proj idx was accepted!");
    } else {
      st.rejected++;
    }
    if (pool.check_leaks(st, "S4_R169_bad_proj_idx_ctor") != 0ULL) ok = false;
    if (ok) st.passed++;
  }

  // Guard 3: Clean OOM / excessiveMemory (tag 14) on a tiny 8 KB slab pool (zero crash, zero leak!)
  {
    st.total++;
    LkFkRuntimeBuf tiny_rt;
    memset(&tiny_rt, 0, sizeof(tiny_rt));
    lk_fk_rt_init(&tiny_rt);
    size_t tiny_sz = 16384;
    void* slab = mmap(nullptr, tiny_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    lk_fk_rt_add_slab(&tiny_rt, (uint64_t)(uintptr_t)slab, (uint64_t)tiny_sz);

    LkFkEnvBuf lk_env;
    LkFkTcStateBuf tc_st;
    memset(&lk_env, 0, sizeof(lk_env));
    memset(&tc_st, 0, sizeof(tc_st));
    lk_fk_env_init(&lk_env, 0u);
    lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
    uint32_t init_ok = lk_fk_tc_state_init(&tc_st, &tiny_rt, &lk_env);
    uint32_t rc = 15u;
    if (init_ok != 0u) {
      LObj deep_d = L::decl_defn("S4_OomTest", {}, L::cnst("Nat"), mk_deep_expr(80));
      uint64_t imp = lk_fk_import_obj(&tiny_rt, (uint64_t)(uintptr_t)deep_d.get());
      if (imp != 0ULL) {
        rc = lk_fk_add_decl_lim(&tc_st, imp, 1u, 1024ULL, 0ULL, nullptr);
        lk_fk_dec(&tiny_rt, imp);
      }
      lk_fk_tc_state_destroy(&tc_st);
    }
    lk_fk_env_destroy(&tiny_rt, &lk_env);
    uint64_t live = lk_fk_rt_live_objs(&tiny_rt);
    lk_fk_rt_destroy(&tiny_rt);
    munmap(slab, tiny_sz);

    bool ok = (rc == 15u && live == 0ULL);
    if (rc == 15u) {
      st.rejected++;
      st.ex_tag_hits[14]++;
    }
    if (!ok) {
      st.record_mismatch("S4_tag14_excessiveMemory_oom", "OOM_CHECK",
                         "rc=" + std::to_string(rc) + " live=" + std::to_string(live));
    } else {
      st.passed++;
    }
  }
}

} // namespace

SuiteStats run_suite4_exceptions_mutations(FkPool& pool, const LObj& init_env, uint64_t seed) {
  SuiteStats st;
  st.name = "Suite4_Exceptions_Mutations";
  double t0 = mono_sec();
  Rng rng(seed ^ 0x4444555566667777ULL);
  uint32_t uid = 0;

  LObj kenv = kenv_of_env(init_env);
  LObj empty_env = make_empty_env();
  LObj empty_kenv = kenv_of_env(empty_env);

  LObj natT = L::cnst("Nat");
  LObj boolT = L::cnst("Bool");
  LObj prop = L::prop();
  LObj type0 = L::type0();
  LObj l0 = L::lvl_zero();
  LObj l1 = L::lvl_one();
  LObj lu = L::lvl_param("u");
  LObj zeroE = L::lit_nat_u64(0);
  LObj oneE = L::lit_nat_u64(1);
  LObj trueE = L::cnst("Bool.true");
  LObj falseE = L::cnst("Bool.false");
  LObj prodNN = L::appn(L::cnst("Prod", {l0, l0}), {natT, natT});
  LObj prodMk01 = L::appn(L::cnst("Prod.mk", {l0, l0}), {natT, natT, zeroE, oneE});
  LObj eq00 = L::appn(L::cnst("Eq", {l1}), {natT, zeroE, zeroE});
  LObj eq01 = L::appn(L::cnst("Eq", {l1}), {natT, zeroE, oneE});
  LObj refl0 = L::appn(L::cnst("Eq.refl", {l1}), {natT, zeroE});

  // Add an unsafe axiom into a working kenv so we can test safe-calling-unsafe rejections!
  LObj kenv_u = kenv;
  {
    bool ok = false;
    LObj next = diff_add_decl(pool, st, "S4_setup_unsafeAx", kenv_u,
                              L::decl_axiom("S4UnsafeAx", {}, natT, true), 0, 1024, nullptr, &ok);
    if (ok && next.get()) kenv_u = next;
  }

  // ---- Part 1: Targeted Coverage of ALL Reachable `Kernel.Exception` Tags (0..16) ----
  auto expect_tag = [&](const std::string& cid, const LObj& ke, const LObj& d, unsigned exp_tag,
                        size_t max_hb = 0, size_t max_rd = 1024, lean_object* ctk = nullptr) {
    bool ok = false;
    unsigned got_tag = 255u;
    (void)diff_add_decl(pool, st, cid, ke, d, max_hb, max_rd, ctk, &ok, &got_tag);
    if (ok || got_tag != exp_tag) {
      fprintf(stderr, "[NOTE][%s] expected reject tag %u(%s), got ok=%d tag=%u(%s)\n",
              cid.c_str(), exp_tag, kex_tag_name(exp_tag), (int)ok, got_tag, kex_tag_name(got_tag));
    }
  };

  // Tag 0: unknownConstant
  expect_tag("S4_tag0_unknown_ax", kenv, L::decl_axiom(mk_nm("S4T0", uid), {}, L::cnst("NoSuchConst438")), 0);
  expect_tag("S4_tag0_unknown_def", kenv, L::decl_defn(mk_nm("S4T0", uid), {}, natT, L::cnst("NoSuchConst438")), 0);
  expect_tag("S4_tag0_quot_no_eq", empty_kenv, L::decl_quot(), 0);
  expect_tag("S4_tag0_cyclic_self_def", kenv, L::decl_defn("S4SelfCyc", {}, natT, L::cnst("S4SelfCyc")), 0);

  // Tag 1: alreadyDeclared
  expect_tag("S4_tag1_dup_Nat", kenv, L::decl_axiom("Nat", {}, type0), 1);
  expect_tag("S4_tag1_dup_Bool", kenv, L::decl_defn("Bool", {}, type0, natT), 1);
  expect_tag("S4_tag1_dup_Eq", kenv, L::decl_thm("Eq", {}, L::cnst("True"), L::cnst("True.intro")), 1);
  expect_tag("S4_tag1_dup_opaque", kenv, L::decl_opaque("Nat.add", {}, natT, zeroE), 1);

  // Tag 2: declTypeMismatch
  expect_tag("S4_tag2_def_bool_for_nat", kenv, L::decl_defn(mk_nm("S4T2", uid), {}, natT, trueE), 2);
  expect_tag("S4_tag2_thm_eq01_refl0", kenv, L::decl_thm(mk_nm("S4T2", uid), {}, eq01, refl0), 2);
  expect_tag("S4_tag2_opaque_mismatch", kenv, L::decl_opaque(mk_nm("S4T2", uid), {}, boolT, zeroE), 2);
  expect_tag("S4_tag2_mutual_mismatch", kenv, L::decl_mutual({
      L::mk_defn_val("S4MutMisA", {}, natT, trueE, L::hints_regular(1), 0 /* unsafe */, {L::nm("S4MutMisA")})}), 2);

  // Tag 3: declHasMVars
  expect_tag("S4_tag3_expr_mvar_ax", kenv, L::decl_axiom(mk_nm("S4T3", uid), {}, L::mvar("mv1")), 3);
  expect_tag("S4_tag3_expr_mvar_val", kenv, L::decl_defn(mk_nm("S4T3", uid), {}, natT, L::mvar("mv2")), 3);
  expect_tag("S4_tag3_lvl_mvar", kenv, L::decl_axiom(mk_nm("S4T3", uid), {}, L::sort(L::lvl_mvar("lm1"))), 3);
  expect_tag("S4_tag3_mvar_thm", kenv, L::decl_thm(mk_nm("S4T3", uid), {}, eq00, L::mvar("mv3")), 3);

  // Tag 4: declHasFVars
  expect_tag("S4_tag4_fvar_ax", kenv, L::decl_axiom(mk_nm("S4T4", uid), {}, L::fvar("fv1")), 4);
  expect_tag("S4_tag4_fvar_val", kenv, L::decl_defn(mk_nm("S4T4", uid), {}, natT, L::fvar("fv2")), 4);
  expect_tag("S4_tag4_fvar_thm", kenv, L::decl_thm(mk_nm("S4T4", uid), {}, eq00, L::fvar("fv3")), 4);
  expect_tag("S4_tag4_fvar_opaque", kenv, L::decl_opaque(mk_nm("S4T4", uid), {}, natT, L::fvar("fv4")), 4);

  // Tag 5: funExpected
  expect_tag("S4_tag5_app_zero_zero", kenv, L::decl_defn(mk_nm("S4T5", uid), {}, natT, L::app(zeroE, zeroE)), 5);
  expect_tag("S4_tag5_app_nat_zero", kenv, L::decl_defn(mk_nm("S4T5", uid), {}, natT, L::app(natT, zeroE)), 5);
  expect_tag("S4_tag5_app_true_zero", kenv, L::decl_defn(mk_nm("S4T5", uid), {}, boolT, L::app(trueE, zeroE)), 5);

  // Tag 6: typeExpected
  expect_tag("S4_tag6_ax_zero", kenv, L::decl_axiom(mk_nm("S4T6", uid), {}, zeroE), 6);
  expect_tag("S4_tag6_pi_dom_zero", kenv, L::decl_axiom(mk_nm("S4T6", uid), {}, L::pi("x", zeroE, natT)), 6);
  expect_tag("S4_tag6_lam_dom_zero", kenv, L::decl_defn(mk_nm("S4T6", uid), {}, natT, L::lam("x", zeroE, zeroE)), 6);
  expect_tag("S4_tag6_let_ty_zero", kenv, L::decl_defn(mk_nm("S4T6", uid), {}, natT, L::letE("x", zeroE, zeroE, zeroE)), 6);

  // Tag 7: letTypeMismatch
  expect_tag("S4_tag7_let_bool_in_nat", kenv,
      L::decl_defn(mk_nm("S4T7", uid), {}, natT, L::letE("x", natT, trueE, L::bvar(0))), 7);
  expect_tag("S4_tag7_let_nat_in_bool", kenv,
      L::decl_defn(mk_nm("S4T7", uid), {}, boolT, L::letE("x", boolT, zeroE, L::bvar(0))), 7);
  expect_tag("S4_tag7_let_nondep_mismatch", kenv,
      L::decl_defn(mk_nm("S4T7", uid), {}, natT, L::letE("x", natT, falseE, zeroE, 1)), 7);
  expect_tag("S4_tag7_let_eq_mismatch", kenv,
      L::decl_defn(mk_nm("S4T7", uid), {}, natT, L::letE("h", eq01, refl0, zeroE)), 7);

  // Tag 9: appTypeMismatch
  expect_tag("S4_tag9_succ_true", kenv,
      L::decl_defn(mk_nm("S4T9", uid), {}, natT, L::app(L::cnst("Nat.succ"), trueE)), 9);
  expect_tag("S4_tag9_add_bool", kenv,
      L::decl_defn(mk_nm("S4T9", uid), {}, natT, L::appn(L::cnst("Nat.add"), {zeroE, falseE})), 9);
  expect_tag("S4_tag9_eq_refl_mismatch", kenv,
      L::decl_thm(mk_nm("S4T9", uid), {}, eq00, L::appn(L::cnst("Eq.refl", {l1}), {natT, trueE})), 9);

  // Tag 10: invalidProj
  expect_tag("S4_tag10_proj_nat", kenv,
      L::decl_defn(mk_nm("S4T10", uid), {}, natT, L::proj("Nat", 0, zeroE)), 10);
  expect_tag("S4_tag10_proj_oob", kenv,
      L::decl_defn(mk_nm("S4T10", uid), {}, natT, L::proj("Prod", 5, prodMk01)), 10);
  expect_tag("S4_tag10_proj_huge_mpz_idx", kenv,
      L::decl_defn(mk_nm("S4T10", uid), {}, natT,
                   L::proj_nat("Prod", L::mk_nat_dec("340282366920938463463374607431768211456"), prodMk01)), 10);
  expect_tag("S4_tag10_proj_wrong_struct", kenv,
      L::decl_defn(mk_nm("S4T10", uid), {}, natT, L::proj("Prod", 0, zeroE)), 10);
  expect_tag("S4_tag10_proj_unknown_struct", kenv,
      L::decl_defn(mk_nm("S4T10", uid), {}, natT, L::proj("NoSuchStruct", 0, prodMk01)), 10);
  {
    LObj pred = L::lam("x", natT, L::appn(L::cnst("Eq", {l1}), {natT, L::bvar(0), zeroE}));
    LObj exT = L::appn(L::cnst("Exists", {l1}), {natT, pred});
    expect_tag("S4_tag10_proj_prop_to_type", kenv,
        L::decl_defn(mk_nm("S4T10", uid), {}, L::arrow(exT, natT),
                     L::lam("h", exT, L::proj("Exists", 0, L::bvar(0)))), 10);
  }

  // Tag 11: thmTypeIsNotProp
  expect_tag("S4_tag11_thm_nat", kenv, L::decl_thm(mk_nm("S4T11", uid), {}, natT, zeroE), 11);
  expect_tag("S4_tag11_thm_bool", kenv, L::decl_thm(mk_nm("S4T11", uid), {}, boolT, trueE), 11);
  expect_tag("S4_tag11_thm_type", kenv, L::decl_thm(mk_nm("S4T11", uid), {}, type0, natT), 11);

  // Tag 12: other (dup lparams, undef lparam, lvl arity mismatch, loose bvar, safe mutual,
  //         safe calling unsafe, double quot, bad quot Eq order, Nat 128MB overflow)
  expect_tag("S4_tag12_dup_lp", kenv, L::decl_axiom(mk_nm("S4T12", uid), {L::nm("u"), L::nm("u")}, L::sort(lu)), 12);
  expect_tag("S4_tag12_undef_lp", kenv, L::decl_axiom(mk_nm("S4T12", uid), {}, L::sort(lu)), 12);
  expect_tag("S4_tag12_lvl_arity", kenv, L::decl_axiom(mk_nm("S4T12", uid), {}, L::cnst("Nat", {l0})), 12);
  expect_tag("S4_tag12_loose_bvar", kenv, L::decl_axiom(mk_nm("S4T12", uid), {}, L::bvar(0)), 12);
  expect_tag("S4_tag12_safe_mutual", kenv, L::decl_mutual({
      L::mk_defn_val("S4SafeMutA", {}, natT, zeroE, L::hints_abbrev(), 1 /* safe */, {L::nm("S4SafeMutA")})}), 12);
  expect_tag("S4_tag12_empty_mutual", kenv, L::decl_mutual({}), 12);
  expect_tag("S4_tag12_safe_calls_unsafe", kenv_u,
      L::decl_defn(mk_nm("S4T12", uid), {}, natT, L::cnst("S4UnsafeAx"), L::hints_regular(1), 1 /* safe */), 12);
  // Idempotent `quotDecl` when Quot is already initialized (both kernels accept identically!)
  diff_add_decl(pool, st, "S4_pos_idempotent_double_quot", kenv, L::decl_quot());
  {
    // Forged `Eq : Prop` in empty env then `quotDecl` -> bad Quot init order!
    bool ok_eq = false;
    LObj ke_bad_eq = diff_add_decl(pool, st, "S4_setup_badEq", empty_kenv,
                                   L::decl_axiom("Eq", {}, prop), 0, 1024, nullptr, &ok_eq);
    if (ok_eq && ke_bad_eq.get()) {
      expect_tag("S4_tag12_quot_bad_eq_type", ke_bad_eq, L::decl_quot(), 12);
    }
  }
  {
    LObj bigExp = L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::lit_nat_u64(30)});
    LObj bigNat = L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), bigExp});
    LObj bigEq = L::appn(L::cnst("Eq", {l1}), {natT, bigNat, zeroE});
    LObj bigPf = L::appn(L::cnst("Eq.refl", {l1}), {natT, bigNat});
    expect_tag("S4_tag12_nat_128mb", kenv, L::decl_thm(mk_nm("S4T12", uid), {}, bigEq, bigPf), 12);
  }

  // Tag 13: deterministicTimeout (`max_hb = 1` on heavy 5,000-step Nat.rec!)
  {
    LObj heavy = mk_nat_rec_steps(5000);
    LObj heq = L::appn(L::cnst("Eq", {l1}), {natT, heavy, L::lit_nat_u64(5000)});
    LObj hpf = L::appn(L::cnst("Eq.refl", {l1}), {natT, L::lit_nat_u64(5000)});
    expect_tag("S4_tag13_det_timeout", kenv, L::decl_thm(mk_nm("S4T13", uid), {}, heq, hpf), 13,
               1 /* max_hb */, 1024);
  }

  // Tag 15: deepRecursion (`max_rec_depth = 8` -> upstream allows 8*16=128 frames, ours allows 8!)
  {
    // Both exceed limit on 200-deep nested app/lambda -> exact tag 15 parity check
    LObj deep200 = L::decl_defn(mk_nm("S4T15", uid), {}, natT, mk_deep_expr(200));
    expect_tag("S4_tag15_deep_rec_200", kenv, deep200, 15, 0, 8);
    // 64-deep exposes upstream's 16x `scope_max_rec_depth` scaling vs our unscaled 1x!
    LObj deep64 = L::decl_defn(mk_nm("S4T15", uid), {}, natT, mk_deep_expr(64));
    (void)diff_add_decl(pool, st, "S4_tag15_deep_rec_64_scale16x", kenv, deep64, 0, 8);
  }

  // Tag 16: interrupted (set IO.CancelToken on safe 400-step Nat.rec to avoid tc_whnf stack-overflow crash!)
  {
    LObj tk(l_IO_CancelToken_new());
    lean_object* set_r = l_IO_CancelToken_set(tk.inc());
    lean_dec(set_r);
    lean_object* some_tk = lean_alloc_ctor(1u /* Option.some */, 1u, 0u);
    lean_ctor_set(some_tk, 0u, tk.inc());
    LObj opt_tk(some_tk);
    LObj med = mk_nat_rec_steps(400);
    LObj heq = L::appn(L::cnst("Eq", {l1}), {natT, med, L::lit_nat_u64(400)});
    LObj hpf = L::appn(L::cnst("Eq.refl", {l1}), {natT, L::lit_nat_u64(400)});
    (void)diff_add_decl(pool, st, "S4_tag16_interrupted_cancel_tk", kenv,
                        L::decl_thm(mk_nm("S4T16", uid), {}, heq, hpf),
                        0, 1024, opt_tk.get());
  }

  // Positive forged/non-std3 axioms & sorryAx parity (kernel accepts valid axioms identically!)
  {
    diff_add_decl(pool, st, "S4_pos_forged_false_ax", kenv,
                  L::decl_axiom(mk_nm("S4ForgedAx", uid), {}, L::cnst("False")));
    diff_add_decl(pool, st, "S4_pos_sorryAx_thm", kenv,
                  L::decl_thm(mk_nm("S4SorryThm", uid), {}, L::cnst("False"),
                              L::appn(L::cnst("sorryAx", {l0}), {L::cnst("False"), falseE})));
    diff_add_decl(pool, st, "S4_pos_unsafe_calls_unsafe", kenv_u,
                  L::decl_defn(mk_nm("S4UnsDef", uid), {}, natT, L::cnst("S4UnsafeAx"),
                               L::hints_regular(1), 0 /* unsafe */));
    diff_add_decl(pool, st, "S4_pos_multilimb_mpz_def", kenv,
                  L::decl_defn(mk_nm("S4MpzDef", uid), {}, natT,
                               L::lit_nat_dec("115792089237316195423570985008687907853269984665640564039457584007913129639935")));
  }

  // Discovery #1 Forked Stack-Safety Probe:
  // `Nat.rec 0 (fun _ ih => Nat.add ih 1) 50000` with `max_hb = 0, max_rec_depth = 1024`.
  // Forks separate children for upstream vs our kernel so any OS stack overflow (SIGSEGV/SIGABRT)
  // is captured cleanly without crashing the parent fuzzer!
  {
    st.total++;
    LObj rec50k = mk_nat_rec_steps(50000);
    LObj eq50k = L::appn(L::cnst("Eq", {l1}), {natT, rec50k, L::lit_nat_u64(50000)});
    LObj pf50k = L::appn(L::cnst("Eq.refl", {l1}), {natT, L::lit_nat_u64(50000)});
    LObj decl50k = L::decl_thm("S4_NatRec50kStack", {}, eq50k, pf50k);
    pool.prepare_upstream_env(kenv.get());

    auto run_forked = [&](bool run_ours) -> int {
      fflush(stdout);
      fflush(stderr);
      pid_t pid = fork();
      if (pid < 0) return -99;
      if (pid == 0) {
        // Silence child's signal/stderr noise on expected stack overflow
        FILE* devnull = fopen("/dev/null", "w");
        if (devnull) { dup2(fileno(devnull), STDERR_FILENO); fclose(devnull); }
        if (run_ours) {
          void* rt = &pool.rt;
          LkFkEnvBuf lk_env;
          LkFkTcStateBuf tc_st;
          memset(&lk_env, 0, sizeof(lk_env));
          memset(&tc_st, 0, sizeof(tc_st));
          lk_fk_env_init(&lk_env, 0u);
          lk_fk_env_attach_upstream(&lk_env, (uint64_t)(uintptr_t)kenv.get(), pool.env_gen + 1);
          if (lk_fk_tc_state_init(&tc_st, rt, &lk_env) == 0u) _exit(90);
          uint64_t imp = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)decl50k.get());
          uint32_t rc = lk_fk_add_decl_lim(&tc_st, imp, 1u, 1024ULL, 0ULL, nullptr);
          lk_fk_tc_state_destroy(&tc_st);
          lk_fk_env_destroy(rt, &lk_env);
          lk_fk_dec(rt, imp);
          _exit((int)(rc == 0u ? 0 : (100 + lk_err_to_kex_tag(rc))));
        } else {
          LObj res(lean_add_decl(kenv.inc(), 0u, 1024u, decl50k.get(), lean_box(0)));
          bool ok = (!lean_is_scalar(res.get()) && lean_obj_tag(res.get()) == 1u);
          _exit(ok ? 0 : (100 + (int)up_except_ex_tag(res.get())));
        }
      }
      int status = 0;
      waitpid(pid, &status, 0);
      if (WIFSIGNALED(status)) return -(int)WTERMSIG(status);
      if (WIFEXITED(status)) return WEXITSTATUS(status);
      return -98;
    };

    int up_st = run_forked(false);
    int our_st = run_forked(true);
    auto fmt_st = [](int s) -> std::string {
      if (s == 0) return "OK";
      if (s < 0) return "SIGNAL(" + std::to_string(-s) + ")";
      if (s >= 100) return "ERR_TAG(" + std::to_string(s - 100) + ":" + kex_tag_name((unsigned)(s - 100)) + ")";
      return "EXIT(" + std::to_string(s) + ")";
    };
    if (our_st < 0 || up_st != our_st) {
      st.record_mismatch("S4_tc_whnf_nat_rec_50k_stack_overflow", "STACK_OVERFLOW_DIVERGENCE",
                         "ours=" + fmt_st(our_st) + " vs up=" + fmt_st(up_st));
    } else {
      st.passed++;
    }
  }

  // Direct C0 ingress guards (R169 non-canonical 1-limb MPZ, malformed non-MPZ proj idx, Tag 14 OOM)
  test_hostile_c0_ingress_guards(pool, st, kenv);

  // ---- Part 2: 1,150 Randomized Declaration Mutations (all 7 Declaration tags + 26 mutation ops!) ----
  std::vector<LObj> valid_types = {
    natT, boolT, prop, type0, L::arrow(natT, natT), prodNN, eq00, L::cnst("True"),
    L::app(L::cnst("List", {l0}), natT)
  };
  std::vector<LObj> valid_vals = {
    zeroE, trueE, L::cnst("True"), natT, L::lam("x", natT, L::bvar(0)), prodMk01, refl0,
    L::cnst("True.intro"), L::app(L::cnst("List.nil", {l0}), natT)
  };
  std::vector<LObj> bad_exprs = {
    L::mvar("m_mut"),
    L::fvar("f_mut"),
    L::bvar(0),
    L::bvar(7),
    L::cnst("NoSuchMutConst"),
    L::cnst("Nat", {l0}),
    L::cnst("List", {}),
    L::sort(lu),
    L::sort(L::lvl_mvar("lm_mut")),
    L::app(zeroE, oneE),
    L::app(trueE, zeroE),
    L::app(L::cnst("Nat.succ"), trueE),
    L::appn(L::cnst("Nat.add"), {zeroE, falseE}),
    L::pi("x", zeroE, natT),
    L::lam("x", oneE, zeroE),
    L::letE("x", natT, trueE, L::bvar(0)),
    L::letE("x", boolT, zeroE, L::bvar(0)),
    L::letE("x", zeroE, zeroE, zeroE),
    L::proj("Nat", 0, zeroE),
    L::proj("Prod", 3, prodMk01),
    L::proj("Prod", 0, zeroE),
    L::proj("UnknownStruct", 0, prodMk01),
    L::proj_nat("Prod", L::mk_nat_dec("99999999999999999999999999"), prodMk01),
    L::cnst("S4UnsafeAx"),
    L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::appn(L::cnst("Nat.pow"), {L::lit_nat_u64(2), L::lit_nat_u64(30)})}),
    L::appn(L::cnst("sorryAx", {l1}), {natT, falseE}),
  };

  for (uint32_t i = 0; i < 1150; i++) {
    uint32_t kind = rng.next_u32(6); // 0:ax, 1:defn, 2:thm, 3:opaque, 4:mutual, 5:quot
    uint32_t pair_idx = rng.next_u32((uint32_t)valid_types.size());
    LObj ty = valid_types[pair_idx];
    LObj val = valid_vals[pair_idx];
    std::string nm = mk_nm("S4Mut", uid);
    std::vector<LObj> lps;
    uint32_t mut = rng.next_u32(16);

    // Apply random mutation(s)
    if (mut == 0) {
      // Valid (unmutated control!)
    } else if (mut == 1) {
      // Swap type to another valid type (often triggers declTypeMismatch or thmTypeIsNotProp)
      ty = valid_types[(pair_idx + 1 + rng.next_u32((uint32_t)valid_types.size() - 1)) % valid_types.size()];
    } else if (mut == 2) {
      // Swap value to another valid value
      val = valid_vals[(pair_idx + 1 + rng.next_u32((uint32_t)valid_vals.size() - 1)) % valid_vals.size()];
    } else if (mut == 3 || mut == 4) {
      // Inject bad expr into type
      ty = bad_exprs[rng.next_u32((uint32_t)bad_exprs.size())];
    } else if (mut == 5 || mut == 6 || mut == 7) {
      // Inject bad expr into value
      val = bad_exprs[rng.next_u32((uint32_t)bad_exprs.size())];
    } else if (mut == 8) {
      // Wrap bad expr inside lambda/let/app
      LObj bad = bad_exprs[rng.next_u32((uint32_t)bad_exprs.size())];
      uint32_t w = rng.next_u32(3);
      if (w == 0) val = L::letE("k", natT, bad, zeroE);
      else if (w == 1) val = L::app(L::lam("k", natT, L::bvar(0)), bad);
      else ty = L::arrow(bad, natT);
    } else if (mut == 9) {
      // Duplicate lparams
      lps = {L::nm("u"), L::nm("u")};
    } else if (mut == 10) {
      // Valid lparam + poly sort
      lps = {L::nm("u")};
      if (rng.coin()) ty = L::sort(L::lvl_succ(lu));
      if (rng.coin()) val = L::sort(lu);
    } else if (mut == 11) {
      // Already declared name
      static const char* const existing[5] = {"Nat", "Bool", "Eq", "Nat.add", "Prod"};
      nm = existing[rng.next_u32(5)];
    } else if (mut == 12) {
      // Self-cyclic value!
      val = L::cnst_s(nm);
    } else if (mut == 13) {
      // Non-Prop theorem or Prop wrap
      ty = natT;
      val = zeroE;
      kind = 2;
    } else if (mut == 14) {
      // Multi-limb valid MPZ expression in Nat defn
      ty = natT;
      val = L::appn(L::cnst("Nat.add"),
                    {L::lit_nat_dec("340282366920938463463374607431768211456"),
                     L::lit_nat_u64(rng.next_u64())});
      kind = 1;
    } else {
      // Combined mutation: both type and value perturbed
      ty = bad_exprs[rng.next_u32((uint32_t)bad_exprs.size())];
      val = bad_exprs[rng.next_u32((uint32_t)bad_exprs.size())];
    }

    LObj d;
    if (kind == 0) {
      d = L::decl_axiom(nm, lps, ty, rng.coin(1, 4));
    } else if (kind == 1) {
      uint32_t hsel = rng.next_u32(4);
      LObj hints = (hsel == 0) ? L::hints_opaque()
                 : (hsel == 1) ? L::hints_abbrev()
                 : L::hints_regular(1 + rng.next_u32(20));
      uint8_t safety = (uint8_t)rng.next_u32(3); // 0=unsafe, 1=safe, 2=partial
      d = L::decl_defn(nm, lps, ty, val, hints, safety);
    } else if (kind == 2) {
      d = L::decl_thm(nm, lps, ty, val);
    } else if (kind == 3) {
      d = L::decl_opaque(nm, lps, ty, val, rng.coin(1, 4));
    } else if (kind == 4) {
      uint8_t safety = (uint8_t)rng.next_u32(3);
      std::string nm2 = nm + "_b";
      std::vector<LObj> all_n = {L::nm_s(nm), L::nm_s(nm2)};
      LObj dv1 = L::mk_defn_val(nm, lps, ty, val, L::hints_regular(1), safety, all_n);
      LObj dv2 = L::mk_defn_val(nm2, lps, ty,
                                rng.coin() ? L::cnst_s(nm) : val,
                                L::hints_regular(1), safety, all_n);
      d = L::decl_mutual({dv1, dv2});
    } else {
      d = L::decl_quot();
    }

    diff_add_decl(pool, st, "S4_mut_" + std::to_string(i) + "_k" + std::to_string(kind) + "_m" + std::to_string(mut),
                  kenv_u, d);
  }

  st.elapsed_s = mono_sec() - t0;
  return st;
}
