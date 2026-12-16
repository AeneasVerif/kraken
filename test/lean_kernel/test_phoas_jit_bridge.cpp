// Live x86-64 silicon unit test & cold-vs-cached benchmark for `lk_phoas_jit_bridge.cpp`
// and `libleanqbe_phoas_jit.so` (compiled `Std3Guard` -> compiled `FlatModule.ofModule` ->
// verified LeanQbe compiler + `Spill.hints` -> verified x86-64 assembler -> W^X `mmap` ->
// cached 3-ByteArray & 6-arg native execution).

#include "lk_phoas_jit_bridge.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <string>
#include <vector>

extern "C" {
extern void lean_initialize(void);
extern void lean_init_task_manager(void);
extern void lean_io_mark_end_initialization(void);
extern void lean_enable_initializer_execution(void);
extern lean_object* initialize_Lean(uint8_t builtin);
extern lean_object* lean_init_search_path(lean_object* path);
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_importModules(
    lean_object* imports, lean_object* opts, uint32_t trust_level,
    lean_object* plugins, uint8_t leak_env, uint8_t load_exts,
    uint8_t level, lean_object* arts);
extern lean_object* lean_name_mk_string(lean_object* pre, lean_object* str);
extern lean_object* lean_name_mk_numeral(lean_object* pre, lean_object* num);
extern lean_object* lean_mk_definition_val(
    lean_object* name, lean_object* lparams, lean_object* type, lean_object* value,
    lean_object* hints, uint8_t safety, lean_object* all);
extern lean_object* lean_expr_mk_const(lean_object* nm, lean_object* lvls);
extern lean_object* lean_expr_mk_app(lean_object* fn, lean_object* arg);
extern lean_object* lean_expr_mk_lit(lean_object* lit);
extern lean_object* lean_elab_environment_to_kernel_env(lean_object* env);
extern lean_object* lean_add_decl(
    lean_object* kenv, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
struct TestRawMpz { int _mp_alloc; int _mp_size; uint64_t* _mp_d; };
extern void __gmpz_init(TestRawMpz* z);
extern void __gmpz_clear(TestRawMpz* z);
extern void* __gmpz_realloc(TestRawMpz* z, long new_alloc);
extern lean_object* lean_alloc_mpz(TestRawMpz* z);
}

static lean_object* mk_nat_lit_e(uint64_t v) {
  lean_object* n = lean_box(static_cast<size_t>(v));
  lean_object* lit = lean_alloc_ctor(0u, 1u, 0u);
  lean_ctor_set(lit, 0u, n);
  return lean_expr_mk_lit(lit);
}

static lean_object* mk_sentineled_nat_lit_e(const uint8_t* bs, size_t len) {
  if (len <= 7u) {
    uint64_t v = 1ULL << (8u * len);
    for (size_t i = 0u; i < len; i++) v |= static_cast<uint64_t>(bs[i]) << (8u * i);
    return mk_nat_lit_e(v);
  }
  size_t nlimbs = (len + 8u) / 8u;
  TestRawMpz z{};
  __gmpz_init(&z);
  uint64_t* limbs = static_cast<uint64_t*>(__gmpz_realloc(&z, static_cast<long>(nlimbs)));
  memset(limbs, 0, nlimbs * sizeof(uint64_t));
  memcpy(limbs, bs, len);
  reinterpret_cast<uint8_t*>(limbs)[len] = 1u;
  z._mp_size = static_cast<int>(nlimbs);
  lean_object* nat_o = lean_alloc_mpz(&z);
  __gmpz_clear(&z);
  lean_object* lit = lean_alloc_ctor(0u, 1u, 0u);
  lean_ctor_set(lit, 0u, nat_o);
  return lean_expr_mk_lit(lit);
}

static lean_object* mk_str_lit_e(const char* s) {
  lean_object* lit = lean_alloc_ctor(1u, 1u, 0u);
  lean_ctor_set(lit, 0u, lean_mk_string(s));
  return lean_expr_mk_lit(lit);
}

static lean_object* mk_str_lit_bytes_e(const char* s, size_t len) {
  lean_object* lit = lean_alloc_ctor(1u, 1u, 0u);
  lean_ctor_set(lit, 0u, lean_mk_string_from_bytes(s, len));
  return lean_expr_mk_lit(lit);
}

static uint64_t now_ns() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static lean_object* mk_name(const char* dotted) {
  lean_object* nm = lean_box(0);
  const char* p = dotted;
  while (*p) {
    const char* dot = strchr(p, '.');
    std::string part = dot ? std::string(p, static_cast<size_t>(dot - p)) : std::string(p);
    nm = lean_name_mk_string(nm, lean_mk_string(part.c_str()));
    if (!dot) break;
    p = dot + 1;
  }
  return nm;
}

static lean_object* add_mod_alias_defn(
    lean_object* kenv, lean_object* nm, lean_object* target_mod_nm) {
  lean_object* mod_ty = lean_expr_mk_const(mk_name("LeanQbe.T.Module"), lean_box(0));
  lean_inc(target_mod_nm);
  lean_object* mod_val = lean_expr_mk_const(target_mod_nm, lean_box(0));
  lean_object* all_list = lean_alloc_ctor(1u, 2u, 0u);
  lean_inc(nm);
  lean_ctor_set(all_list, 0u, nm);
  lean_ctor_set(all_list, 1u, lean_box(0));
  lean_inc(nm);
  lean_object* dv = lean_mk_definition_val(
      nm, lean_box(0), mod_ty, mod_val, lean_box(1) /* abbrev */, 1u /* safe */, all_list);
  lean_object* decl = lean_alloc_ctor(1u /* defnDecl */, 1u, 0u);
  lean_ctor_set(decl, 0u, dv);
  lean_inc(kenv);
  lean_object* add_r = lean_add_decl(kenv, 0u, 1024u, decl, lean_box(0));
  lean_dec_ref(decl);
  if (lean_is_scalar(add_r) || lean_obj_tag(add_r) != 1u) {
    lean_dec_ref(add_r);
    return nullptr;
  }
  lean_object* next_kenv = lean_ctor_get(add_r, 0u);
  lean_inc(next_kenv);
  lean_dec_ref(add_r);
  return next_kenv;
}

static lean_object* mk_import(const char* mod_name, uint8_t is_meta) {
  /* Lean.Import := { module : Name, importAll : Bool, isExported : Bool, isMeta : Bool } */
  lean_object* imp = lean_alloc_ctor(0u, 1u, 3u);
  lean_ctor_set(imp, 0u, mk_name(mod_name));
  lean_ctor_set_uint8(imp, sizeof(void*) + 0u, 0u /* importAll */);
  lean_ctor_set_uint8(imp, sizeof(void*) + 1u, 1u /* isExported */);
  lean_ctor_set_uint8(imp, sizeof(void*) + 2u, is_meta);
  return imp;
}

static lean_object* import_mods(const std::vector<const char*>& mods, uint8_t is_meta) {
  lean_object* arr = lean_alloc_array(mods.size(), mods.size());
  for (size_t i = 0; i < mods.size(); i++) {
    lean_array_set_core(arr, i, mk_import(mods[i], is_meta));
  }
  lean_object* opts = l_Lean_Options_empty;
  lean_inc(opts);
  lean_object* empty_plugins = lean_alloc_array(0u, 0u);
  lean_object* empty_arts = lean_box(1); /* Std.TreeMap.leaf */
  lean_object* res = l_Lean_importModules(
      arr, opts, 0u, empty_plugins, 0u /* leakEnv */, 1u /* loadExts */,
      2u /* private */, empty_arts);
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return nullptr;
  }
  lean_object* env = lean_io_result_get_value(res);
  lean_inc(env);
  lean_dec_ref(res);
  return env;
}

static uint64_t ref_three_buf_mix(
    std::vector<uint8_t>& b0,
    std::vector<uint8_t>& b1,
    std::vector<uint8_t>& b2) {
  size_t lim = b0.size();
  if (b1.size() < lim) lim = b1.size();
  if (b2.size() < lim) lim = b2.size();
  uint64_t acc = 0;
  for (size_t i = 0; i < lim; i++) {
    uint8_t x0 = static_cast<uint8_t>(b0[i] ^ 0x5Au);
    uint8_t x1 = static_cast<uint8_t>(b1[i] + x0);
    uint8_t x2 = static_cast<uint8_t>((x0 ^ x1) + static_cast<uint8_t>(i & 0xFFu));
    b0[i] = x0;
    b1[i] = x1;
    b2[i] = x2;
    acc += static_cast<uint64_t>(x0)
        + 3ULL * static_cast<uint64_t>(x1)
        + 7ULL * static_cast<uint64_t>(x2);
  }
  return acc;
}

int main(int argc, char** argv) {
  const char* so_path = (argc >= 2) ? argv[1] : nullptr;

  /* 1. Boot Lean runtime & mark end of initialization BEFORE loading our JIT bridge
   *    (exact post-init state of an already-running `bin/lean` process!). */
  lean_initialize();
  lean_object* init_r = initialize_Lean(1u);
  if (lean_io_result_is_error(init_r)) {
    lean_io_result_show_error(init_r);
    lean_dec_ref(init_r);
    return 1;
  }
  lean_dec_ref(init_r);

  lean_object* sp_r = lean_init_search_path(lean_box(0));
  if (lean_io_result_is_error(sp_r)) {
    lean_io_result_show_error(sp_r);
    lean_dec_ref(sp_r);
    return 1;
  }
  lean_dec_ref(sp_r);

  lean_enable_initializer_execution();
  lean_io_mark_end_initialization();
  lean_init_task_manager();

  char err[1024] = {0};
  int rc = lk_phoas_jit_init(so_path, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_OK) {
    fprintf(stderr, "FAIL: lk_phoas_jit_init rc=%d err=%s\n", rc, err);
    return 2;
  }
  /* Verify idempotent double-init returns OK with zero crash. */
  rc = lk_phoas_jit_init(so_path, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_OK) {
    fprintf(stderr, "FAIL: double lk_phoas_jit_init rc=%d err=%s\n", rc, err);
    return 2;
  }

  /* Import test modules WITHOUT `isMeta := true` (regular user import!). */
  lean_object* env = import_mods(
      {"LeanQbe.T.Examples.Native.ThreeBufMix",
       "LeanQbe.T.Examples.Native.Collatz",
       "LeanQbe.T.Examples.Native.LratBytes",
       "LeanQbe.T.Native.Qbe3Wp"},
      0u /* isMeta = false */);
  if (!env) {
    fprintf(stderr, "FAIL: import_mods failed (check LEAN_PATH)\n");
    return 3;
  }
  lean_inc(env);
  lean_object* kenv = lean_elab_environment_to_kernel_env(env);

  /* =========================================================================
   * TEST 1: `threeBufMod` (`three_buf_mix`, canonical 3-ByteArray writable-all-3)
   * ========================================================================= */
  lean_object* nm_three = mk_name("LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMod");
  const size_t N = 4096u;
  std::vector<uint8_t> b0(N), b1(N), b2(N);
  for (size_t i = 0; i < N; i++) {
    b0[i] = static_cast<uint8_t>((i * 37u + 11u) & 0xFFu);
    b1[i] = static_cast<uint8_t>((i * 19u + 73u) & 0xFFu);
    b2[i] = static_cast<uint8_t>((i * 53u + 5u) & 0xFFu);
  }
  std::vector<uint8_t> ref0 = b0, ref1 = b1, ref2 = b2;
  uint64_t expected_rc = ref_three_buf_mix(ref0, ref1, ref2);

  std::vector<uint8_t> out0(N, 0), out1(N, 0), out2(N, 0);
  LkPhoasJit3BufResult res_cold{};
  LkPhoasJitCode code_cold{};
  uint64_t t0 = now_ns();
  rc = lk_phoas_jit_run_3ba(
      kenv, 1 /* Kernel.Environment */, nm_three, "three_buf_mix",
      b0.data(), b0.size(), out0.data(),
      b1.data(), b1.size(), out1.data(),
      b2.data(), b2.size(), out2.data(),
      &res_cold, &code_cold, err, sizeof(err));
  uint64_t dt_three_cold_ns = now_ns() - t0;
  if (rc != LK_PHOAS_JIT_OK) {
    fprintf(stderr, "FAIL[T1 cold]: rc=%d err=%s\n", rc, err);
    return 10;
  }
  if (code_cold.cache_hit != 0u || code_cold.is_3bytearray != 1u || code_cold.arity != 6u) {
    fprintf(stderr, "FAIL[T1 cold metadata]: hit=%u 3ba=%u arity=%u\n",
            code_cold.cache_hit, code_cold.is_3bytearray, code_cold.arity);
    return 11;
  }
  if (res_cold.rc != expected_rc || out0 != ref0 || out1 != ref1 || out2 != ref2) {
    fprintf(stderr, "FAIL[T1 cold output]: got rc=%llu expected=%llu\n",
            (unsigned long long)res_cold.rc, (unsigned long long)expected_rc);
    return 12;
  }

  /* Cached hit via `Lean.Environment` (`is_kernel_env = 0`) — shares exact Tier-1 entry! */
  LkPhoasJitCode code_hit{};
  LkPhoasJit3BufResult res_hit{};
  uint64_t t1 = now_ns();
  rc = lk_phoas_jit_compile_and_load(
      env, 0 /* Lean.Environment */, nm_three, "three_buf_mix",
      &code_hit, err, sizeof(err));
  uint64_t dt_three_lookup_hit_ns = now_ns() - t1;
  if (rc != LK_PHOAS_JIT_OK || code_hit.cache_hit != 1u ||
      code_hit.code_base != code_cold.code_base) {
    fprintf(stderr, "FAIL[T1 cached hit]: rc=%d hit=%u base=%p/%p err=%s\n",
            rc, code_hit.cache_hit, code_hit.code_base, code_cold.code_base, err);
    return 13;
  }

  /* Execute 100 cached 3-ByteArray runs to measure steady-state lookup + exec latency. */
  uint64_t sum_hit_run_ns = 0;
  uint64_t sum_exec_ns = 0;
  for (int it = 0; it < 100; it++) {
    uint64_t ts = now_ns();
    rc = lk_phoas_jit_run_3ba(
        kenv, 1, nm_three, "three_buf_mix",
        b0.data(), b0.size(), out0.data(),
        b1.data(), b1.size(), out1.data(),
        b2.data(), b2.size(), out2.data(),
        &res_hit, &code_hit, err, sizeof(err));
    sum_hit_run_ns += (now_ns() - ts);
    if (rc != LK_PHOAS_JIT_OK || code_hit.cache_hit != 1u || res_hit.rc != expected_rc) {
      fprintf(stderr, "FAIL[T1 loop %d]: rc=%d hit=%u out_rc=%llu\n",
              it, rc, code_hit.cache_hit, (unsigned long long)res_hit.rc);
      return 14;
    }
    sum_exec_ns += res_hit.exec_ns;
  }

  /* 0-length buffer edge case. */
  LkPhoasJit3BufResult res_empty{};
  rc = lk_phoas_jit_call_3ba(
      &code_hit, nullptr, 0u, nullptr, nullptr, 0u, nullptr, nullptr, 0u, nullptr,
      &res_empty, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_OK || res_empty.rc != 0ULL) {
    fprintf(stderr, "FAIL[T1 empty]: rc=%d out=%llu err=%s\n",
            rc, (unsigned long long)res_empty.rc, err);
    return 15;
  }

  /* Tier-2 content-addressed mmap deduplication after clearing Tier-1 cache. */
  lk_phoas_jit_clear_lookup_cache();
  LkPhoasJitCode code_rehit{};
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_three, "three_buf_mix", &code_rehit, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_OK || code_rehit.code_base != code_cold.code_base) {
    fprintf(stderr, "FAIL[T1 mmap dedup]: rc=%d base=%p/%p err=%s\n",
            rc, code_rehit.code_base, code_cold.code_base, err);
    return 16;
  }

  printf("PASS[T1 threeBufMod/three_buf_mix]: code=%zu B cold_us=%.1f hit_lookup_ns=%llu "
         "hit_run_avg_us=%.2f exec_avg_us=%.2f rc=%llu\n",
         code_cold.code_size,
         static_cast<double>(dt_three_cold_ns) / 1000.0,
         (unsigned long long)dt_three_lookup_hit_ns,
         static_cast<double>(sum_hit_run_ns) / 100000.0,
         static_cast<double>(sum_exec_ns) / 100000.0,
         (unsigned long long)res_cold.rc);

  /* =========================================================================
   * TEST 2: `collatzMod` (`collatz_check`, real verified PHOAS module)
   * ========================================================================= */
  lean_object* nm_collatz = mk_name("LeanQbe.T.Examples.Native.Collatz.collatzMod");
  LkPhoasJitCode code_col{};
  uint64_t tc0 = now_ns();
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_collatz, "collatz_check", &code_col, err, sizeof(err));
  uint64_t dt_col_cold_ns = now_ns() - tc0;
  if (rc != LK_PHOAS_JIT_OK || code_col.arity != 2u || code_col.is_3bytearray != 0u) {
    fprintf(stderr, "FAIL[T2 collatz compile]: rc=%d arity=%u err=%s\n",
            rc, code_col.arity, err);
    return 20;
  }

  LkPhoasJitCode code_col_hit{};
  uint64_t tc1 = now_ns();
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_collatz, "collatz_check", &code_col_hit, err, sizeof(err));
  uint64_t dt_col_hit_ns = now_ns() - tc1;
  if (rc != LK_PHOAS_JIT_OK || code_col_hit.cache_hit != 1u) {
    fprintf(stderr, "FAIL[T2 collatz hit]: rc=%d hit=%u\n", rc, code_col_hit.cache_hit);
    return 21;
  }

  struct ColCase { uint64_t n, fuel, want; };
  const ColCase col_cases[] = {
    {6, 8, 1}, {27, 200, 1}, {27, 10, 0}, {0, 100, 0}, {837799, 600, 1}
  };
  uint64_t col_exec_ns = 0;
  for (const auto& c : col_cases) {
    uint64_t got = 999, dt = 0;
    rc = lk_phoas_jit_call6(&code_col, c.n, c.fuel, 0, 0, 0, 0, &got, &dt, err, sizeof(err));
    if (rc != LK_PHOAS_JIT_OK || got != c.want) {
      fprintf(stderr, "FAIL[T2 collatz(%llu,%llu)]: rc=%d got=%llu want=%llu\n",
              (unsigned long long)c.n, (unsigned long long)c.fuel,
              rc, (unsigned long long)got, (unsigned long long)c.want);
      return 22;
    }
    col_exec_ns += dt;
  }

  /* Verify 3-ByteArray wrapper rejects 2-arg `collatz_check` fail-closed. */
  LkPhoasJit3BufResult bad_sig_res{};
  rc = lk_phoas_jit_call_3ba(
      &code_col, nullptr, 0, nullptr, nullptr, 0, nullptr, nullptr, 0, nullptr,
      &bad_sig_res, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_ERR_SIG) {
    fprintf(stderr, "FAIL[T2 sig reject]: expected ERR_SIG (%d), got %d\n",
            LK_PHOAS_JIT_ERR_SIG, rc);
    return 23;
  }

  printf("PASS[T2 collatzMod/collatz_check]: code=%zu B cold_us=%.1f hit_lookup_ns=%llu "
         "5calls_exec_ns=%llu\n",
         code_col.code_size,
         static_cast<double>(dt_col_cold_ns) / 1000.0,
         (unsigned long long)dt_col_hit_ns,
         (unsigned long long)col_exec_ns);

  /* =========================================================================
   * TEST 3: `lratBytesModule` (`lrat_check_bytes`, real 3-ByteArray Full-RAT LRAT!)
   * ========================================================================= */
  lean_object* nm_lrat = mk_name("LeanQbe.T.Examples.LratBytes.lratBytesModule");
  const char* dimacs = "p cnf 1 2\n1 0\n-1 0\n";
  /* Binary LRAT proof: 'a' (0x61), id=3 (leb 6), empty lits (0), hints=[1(2), 2(4)], 0 */
  const uint8_t lrat_accept[] = { 0x61, 6, 0, 2, 4, 0 };
  const uint8_t lrat_reject[] = { 0x61, 6, 0, 2, 0 };
  std::vector<uint8_t> work(512u, 0u);
  std::vector<uint8_t> work_out(512u, 0u);

  LkPhoasJitCode code_lrat{};
  LkPhoasJit3BufResult res_lrat_acc{};
  uint64_t tl0 = now_ns();
  rc = lk_phoas_jit_run_3ba(
      kenv, 1, nm_lrat, "lrat_check_bytes",
      reinterpret_cast<const uint8_t*>(dimacs), strlen(dimacs), nullptr,
      lrat_accept, sizeof(lrat_accept), nullptr,
      work.data(), work.size(), work_out.data(),
      &res_lrat_acc, &code_lrat, err, sizeof(err));
  uint64_t dt_lrat_cold_ns = now_ns() - tl0;
  if (rc != LK_PHOAS_JIT_OK || res_lrat_acc.rc != 1ULL) {
    fprintf(stderr, "FAIL[T3 lrat accept]: rc=%d out=%llu err=%s\n",
            rc, (unsigned long long)res_lrat_acc.rc, err);
    return 30;
  }

  LkPhoasJitCode code_lrat_hit{};
  LkPhoasJit3BufResult res_lrat_rej{};
  uint64_t tl1 = now_ns();
  rc = lk_phoas_jit_run_3ba(
      kenv, 1, nm_lrat, "lrat_check_bytes",
      reinterpret_cast<const uint8_t*>(dimacs), strlen(dimacs), nullptr,
      lrat_reject, sizeof(lrat_reject), nullptr,
      work.data(), work.size(), nullptr,
      &res_lrat_rej, &code_lrat_hit, err, sizeof(err));
  uint64_t dt_lrat_hit_ns = now_ns() - tl1;
  if (rc != LK_PHOAS_JIT_OK || code_lrat_hit.cache_hit != 1u || res_lrat_rej.rc != 0ULL) {
    fprintf(stderr, "FAIL[T3 lrat reject]: rc=%d hit=%u out=%llu err=%s\n",
            rc, code_lrat_hit.cache_hit, (unsigned long long)res_lrat_rej.rc, err);
    return 31;
  }

  printf("PASS[T3 lratBytesModule/lrat_check_bytes]: code=%zu B cold_us=%.1f "
         "hit_run_us=%.2f acc_exec_us=%.2f rej_exec_us=%.2f\n",
         code_lrat.code_size,
         static_cast<double>(dt_lrat_cold_ns) / 1000.0,
         static_cast<double>(dt_lrat_hit_ns) / 1000.0,
         static_cast<double>(res_lrat_acc.exec_ns) / 1000.0,
         static_cast<double>(res_lrat_rej.exec_ns) / 1000.0);

  /* =========================================================================
   * TEST 4: Fail-Closed Negative Security & Error Gates
   * ========================================================================= */
  /* 4a. Hostile custom `axiom bad_phoas_ax : LeanQbe.T.Module` -> rejected by Std3Guard! */
  lean_object* nm_bad_ax = mk_name("bad_phoas_ax");
  lean_object* mod_ty = lean_expr_mk_const(mk_name("LeanQbe.T.Module"), lean_box(0));
  lean_object* cval = lean_alloc_ctor(0u, 3u, 0u);
  lean_inc(nm_bad_ax);
  lean_ctor_set(cval, 0u, nm_bad_ax);
  lean_ctor_set(cval, 1u, lean_box(0));
  lean_ctor_set(cval, 2u, mod_ty);
  lean_object* ax_val = lean_alloc_ctor(0u, 1u, 1u);
  lean_ctor_set(ax_val, 0u, cval);
  lean_ctor_set_uint8(ax_val, sizeof(void*), 0u);
  lean_object* ax_decl = lean_alloc_ctor(0u /* axiomDecl */, 1u, 0u);
  lean_ctor_set(ax_decl, 0u, ax_val);
  lean_inc(kenv);
  lean_object* add_r = lean_add_decl(kenv, 0u, 1024u, ax_decl, lean_box(0));
  lean_dec_ref(ax_decl);
  if (lean_is_scalar(add_r) || lean_obj_tag(add_r) != 1u) {
    fprintf(stderr, "FAIL[T4a setup]: could not add hostile axiom to test kenv\n");
    return 40;
  }
  lean_object* kenv_hostile = lean_ctor_get(add_r, 0u);
  lean_inc(kenv_hostile);
  lean_dec_ref(add_r);

  LkPhoasJitCode dummy{};
  err[0] = '\0';
  rc = lk_phoas_jit_compile_and_load(
      kenv_hostile, 1, nm_bad_ax, "three_buf_mix", &dummy, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_ERR_GATE) {
    fprintf(stderr, "FAIL[T4a hostile axiom]: expected ERR_GATE, got %d (%s)\n", rc, err);
    return 41;
  }
  printf("PASS[T4a hostile axiom rejected]: %s\n", err);

  /* 4b. Wrong constant type (`Nat.zero`). */
  lean_object* nm_nat_zero = mk_name("Nat.zero");
  err[0] = '\0';
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_nat_zero, "three_buf_mix", &dummy, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_ERR_GATE) {
    fprintf(stderr, "FAIL[T4b wrong type]: expected ERR_GATE, got %d\n", rc);
    return 42;
  }
  printf("PASS[T4b wrong type rejected]: %s\n", err);

  /* 4c. Unknown entry function name. */
  err[0] = '\0';
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_three, "no_such_entry_fn", &dummy, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_ERR_GATE) {
    fprintf(stderr, "FAIL[T4c bad fn]: expected ERR_GATE, got %d\n", rc);
    return 43;
  }
  printf("PASS[T4c missing fn rejected]: %s\n", err);

  /* 4d. External function declaration (`externRejectMod`). */
  lean_object* nm_ext = mk_name("LeanQbe.T.Examples.Native.ThreeBufMix.externRejectMod");
  err[0] = '\0';
  rc = lk_phoas_jit_compile_and_load(
      kenv, 1, nm_ext, "min_u64", &dummy, err, sizeof(err));
  if (rc != LK_PHOAS_JIT_ERR_GATE) {
    fprintf(stderr, "FAIL[T4d extern mod]: expected ERR_GATE, got %d\n", rc);
    return 44;
  }
  printf("PASS[T4d extern mod rejected]: %s\n", err);

  /* =========================================================================
   * TEST 5: Real `Qbe3Wp` Compact O(1) Expr + Fixed-VA 64 MiB `/proc/self/pagemap`
   * ========================================================================= */
  {
    lean_object* mod_e = lean_expr_mk_const(
        mk_name("LeanQbe.T.Examples.LratBytes.lratBytesModule"), lean_box(0));
    lean_object* fn_e = mk_str_lit_e("lrat_check_bytes");
    lean_object* sb_mk = lean_expr_mk_const(
        mk_name("LeanQbe.T.Native.SizedBytes.mk"), lean_box(0));
    lean_object* sb_to = lean_expr_mk_const(
        mk_name("LeanQbe.T.Native.SizedBytes.toByteArray"), lean_box(0));
    lean_object* sb_val = lean_expr_mk_app(
        lean_expr_mk_app(sb_mk, mk_nat_lit_e(strlen(dimacs))),
        mk_sentineled_nat_lit_e(reinterpret_cast<const uint8_t*>(dimacs), strlen(dimacs)));
    lean_object* b0_e = lean_expr_mk_app(sb_to, sb_val);
    lean_object* dec_c = lean_expr_mk_const(
        mk_name("LeanQbe.T.Native.decodeByteArray"), lean_box(0));
    lean_object* b1_e = lean_expr_mk_app(
        dec_c, mk_sentineled_nat_lit_e(lrat_accept, sizeof(lrat_accept)));
    lean_object* zba_c = lean_expr_mk_const(
        mk_name("LeanQbe.T.Native.zeroByteArray"), lean_box(0));
    lean_object* b2_e = lean_expr_mk_app(zba_c, mk_nat_lit_e(67108864ULL));
    lean_object* hwp_real = lean_expr_mk_const(
        mk_name("LeanQbe.T.Examples.Native.ThreeBufMix.lratQbe3WpSingleton64M"), lean_box(0));

    LkPhoasJitCode q3_code{};
    LkPhoasJit3BufResult q3_res{};
    uint64_t tq0 = now_ns();
    lean_object* out_e = lk_phoas_jit_eval_qbe3wp_expr(
        kenv, 1, mod_e, fn_e, b0_e, b1_e, b2_e, hwp_real, &q3_code, &q3_res, err, sizeof(err));
    uint64_t dt_q3_ns = now_ns() - tq0;
    if (!out_e || q3_res.rc != 1ULL || q3_code.cache_hit != 1u) {
      fprintf(stderr, "FAIL[T5 qbe3wp 64MiB]: out=%p rc=%llu hit=%u err=%s\n",
              (void*)out_e, (unsigned long long)q3_res.rc, q3_code.cache_hit, err);
      return 50;
    }
    lean_object* p012 = lean_ctor_get(out_e, 1u);
    lean_object* p12 = lean_ctor_get(p012, 1u);
    lean_object* b0_out = lean_ctor_get(lean_ctor_get(p012, 0u), 1u);
    lean_object* b1_out = lean_ctor_get(lean_ctor_get(p12, 0u), 1u);
    lean_object* b2_out = lean_ctor_get(p12, 1u);
    if (b0_out != b0_e || b1_out != b1_e || b2_out == b2_e) {
      fprintf(stderr, "FAIL[T5 O(1) reuse]: b0_same=%d b1_same=%d b2_changed=%d\n",
              b0_out == b0_e, b1_out == b1_e, b2_out != b2_e);
      return 51;
    }
    printf("PASS[T5 Qbe3Wp 64MiB zeroByteArray + pagemap]: total_us=%.2f exec_us=%.2f "
           "b0_reused=1 b1_reused=1 b2_compact_padded=1 rc=%llu\n",
           static_cast<double>(dt_q3_ns) / 1000.0,
           static_cast<double>(q3_res.exec_ns) / 1000.0,
           (unsigned long long)q3_res.rc);
    lean_dec(out_e);

    /* =========================================================================
     * TEST 6: P0-1 / P0-3 / P1-2 Negative Exploit Tests
     * ========================================================================= */
    /* T6a (P0-1): `sorryAx` proof `hwp` MUST be rejected! */
    lean_object* q3s_c = lean_expr_mk_const(
        mk_name("LeanQbe.T.Native.Qbe3WpSingleton"), lean_box(0));
    lean_inc(mod_e); lean_inc(fn_e); lean_inc(b0_e); lean_inc(b1_e); lean_inc(b2_e);
    lean_object* exp_ty = lean_expr_mk_app(
        lean_expr_mk_app(lean_expr_mk_app(lean_expr_mk_app(lean_expr_mk_app(q3s_c, mod_e),
            fn_e), b0_e), b1_e), b2_e);
    lean_object* lv0_1 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_1, 0u, lean_box(0));
    lean_ctor_set(lv0_1, 1u, lean_box(0));
    lean_object* sorry_c = lean_expr_mk_const(mk_name("sorryAx"), lv0_1);
    lean_object* false_c = lean_expr_mk_const(mk_name("Bool.false"), lean_box(0));
    lean_inc(exp_ty);
    lean_object* hwp_sorry = lean_expr_mk_app(lean_expr_mk_app(sorry_c, exp_ty), false_c);
    err[0] = '\0';
    lean_object* bad_sorry = lk_phoas_jit_eval_qbe3wp_expr(
        kenv, 1, mod_e, fn_e, b0_e, b1_e, b2_e, hwp_sorry, &q3_code, &q3_res, err, sizeof(err));
    if (bad_sorry != nullptr) {
      fprintf(stderr, "FAIL[T6a P0-1 sorryAx]: exploit was NOT rejected!\n");
      return 60;
    }
    printf("PASS[T6a P0-1 sorryAx hwp rejected]: %s\n", err);
    lean_dec(hwp_sorry);

    /* T6b (P0-1): Custom axiom `hwp` MUST be rejected! */
    lean_object* nm_fake_hwp = mk_name("fake_qbe3wp_hwp_ax");
    lean_object* fcv = lean_alloc_ctor(0u, 3u, 0u);
    lean_inc(nm_fake_hwp);
    lean_inc(exp_ty);
    lean_ctor_set(fcv, 0u, nm_fake_hwp);
    lean_ctor_set(fcv, 1u, lean_box(0));
    lean_ctor_set(fcv, 2u, exp_ty);
    lean_object* fav = lean_alloc_ctor(0u, 1u, 1u);
    lean_ctor_set(fav, 0u, fcv);
    lean_ctor_set_uint8(fav, sizeof(void*), 0u);
    lean_object* fdecl = lean_alloc_ctor(0u, 1u, 0u);
    lean_ctor_set(fdecl, 0u, fav);
    lean_inc(kenv);
    lean_object* fadd = lean_add_decl(kenv, 0u, 1024u, fdecl, lean_box(0));
    lean_dec_ref(fdecl);
    if (lean_is_scalar(fadd) || lean_obj_tag(fadd) != 1u) {
      fprintf(stderr, "FAIL[T6b setup]: failed to add fake hwp axiom\n");
      return 61;
    }
    lean_object* kenv_fake_hwp = lean_ctor_get(fadd, 0u);
    lean_inc(kenv_fake_hwp);
    lean_dec_ref(fadd);
    lean_object* hwp_ax = lean_expr_mk_const(nm_fake_hwp, lean_box(0));
    err[0] = '\0';
    lean_object* bad_ax = lk_phoas_jit_eval_qbe3wp_expr(
        kenv_fake_hwp, 1, mod_e, fn_e, b0_e, b1_e, b2_e, hwp_ax,
        &q3_code, &q3_res, err, sizeof(err));
    if (bad_ax != nullptr) {
      fprintf(stderr, "FAIL[T6b P0-1 custom axiom hwp]: exploit was NOT rejected!\n");
      return 62;
    }
    printf("PASS[T6b P0-1 custom axiom hwp rejected]: %s\n", err);
    lean_dec(hwp_ax);
    lean_dec(kenv_fake_hwp);
    lean_dec(exp_ty);

    /* T6c (P0-3): Forged `@OfNat.ofNat.{0} Nat 1 (OfNat.mk 100)` in `zeroByteArray` MUST fail! */
    lean_object* lv0_a = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_a, 0u, lean_box(0));
    lean_ctor_set(lv0_a, 1u, lean_box(0));
    lean_object* ofnat_c = lean_expr_mk_const(mk_name("OfNat.ofNat"), lv0_a);
    lean_object* nat_c = lean_expr_mk_const(mk_name("Nat"), lean_box(0));
    lean_object* lv0_b = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_b, 0u, lean_box(0));
    lean_ctor_set(lv0_b, 1u, lean_box(0));
    lean_object* ofnat_mk = lean_expr_mk_const(mk_name("OfNat.mk"), lv0_b);
    lean_inc(nat_c);
    lean_object* fake_inst = lean_expr_mk_app(
        lean_expr_mk_app(lean_expr_mk_app(ofnat_mk, nat_c), mk_nat_lit_e(1ULL)),
        mk_nat_lit_e(100ULL));
    lean_object* forged_nat = lean_expr_mk_app(
        lean_expr_mk_app(lean_expr_mk_app(ofnat_c, nat_c), mk_nat_lit_e(1ULL)),
        fake_inst);
    lean_object* zba_forged = lean_expr_mk_app(
        lean_expr_mk_const(mk_name("LeanQbe.T.Native.zeroByteArray"), lean_box(0)),
        forged_nat);
    err[0] = '\0';
    lean_object* bad_ofnat = lk_phoas_jit_eval_qbe3wp_expr(
        kenv, 1, mod_e, fn_e, b0_e, b1_e, zba_forged, hwp_real,
        &q3_code, &q3_res, err, sizeof(err));
    if (bad_ofnat != nullptr) {
      fprintf(stderr, "FAIL[T6c P0-3 forged OfNat]: exploit was NOT rejected!\n");
      return 63;
    }
    printf("PASS[T6c P0-3 forged OfNat Nat rejected]: %s\n", err);
    lean_dec(zba_forged);

    /* T6e (P0-3b): Forged `@OfNat.ofNat.{0} UInt8 0 (OfNat.mk 42)` in ByteArray.mk MUST fail! */
    lean_object* lv0_u1 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_u1, 0u, lean_box(0));
    lean_ctor_set(lv0_u1, 1u, lean_box(0));
    lean_object* lv0_u2 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_u2, 0u, lean_box(0));
    lean_ctor_set(lv0_u2, 1u, lean_box(0));
    lean_object* lv0_u3 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_u3, 0u, lean_box(0));
    lean_ctor_set(lv0_u3, 1u, lean_box(0));
    lean_object* lv0_u4 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_u4, 0u, lean_box(0));
    lean_ctor_set(lv0_u4, 1u, lean_box(0));
    lean_object* lv0_u5 = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(lv0_u5, 0u, lean_box(0));
    lean_ctor_set(lv0_u5, 1u, lean_box(0));
    lean_object* u8_ty = lean_expr_mk_const(mk_name("UInt8"), lean_box(0));
    lean_object* u8_ofn = lean_expr_mk_const(mk_name("UInt8.ofNat"), lean_box(0));
    lean_object* u8_42 = lean_expr_mk_app(u8_ofn, mk_nat_lit_e(42ULL));
    lean_inc(u8_ty);
    lean_object* u8_inst = lean_expr_mk_app(
        lean_expr_mk_app(
            lean_expr_mk_app(lean_expr_mk_const(mk_name("OfNat.mk"), lv0_u1), u8_ty),
            mk_nat_lit_e(0ULL)),
        u8_42);
    lean_inc(u8_ty);
    lean_object* u8_forged = lean_expr_mk_app(
        lean_expr_mk_app(
            lean_expr_mk_app(lean_expr_mk_const(mk_name("OfNat.ofNat"), lv0_u2), u8_ty),
            mk_nat_lit_e(0ULL)),
        u8_inst);
    lean_inc(u8_ty);
    lean_object* nil_u8 = lean_expr_mk_app(
        lean_expr_mk_const(mk_name("List.nil"), lv0_u3), u8_ty);
    lean_inc(u8_ty);
    lean_object* cons_u8 = lean_expr_mk_app(
        lean_expr_mk_app(
            lean_expr_mk_app(lean_expr_mk_const(mk_name("List.cons"), lv0_u4), u8_ty),
            u8_forged),
        nil_u8);
    lean_object* arr_u8 = lean_expr_mk_app(
        lean_expr_mk_app(lean_expr_mk_const(mk_name("Array.mk"), lv0_u5), u8_ty),
        cons_u8);
    lean_object* ba_forged = lean_expr_mk_app(
        lean_expr_mk_const(mk_name("ByteArray.mk"), lean_box(0)), arr_u8);
    err[0] = '\0';
    lean_object* bad_u8 = lk_phoas_jit_eval_qbe3wp_expr(
        kenv, 1, mod_e, fn_e, b0_e, b1_e, ba_forged, hwp_real,
        &q3_code, &q3_res, err, sizeof(err));
    if (bad_u8 != nullptr) {
      fprintf(stderr, "FAIL[T6e P0-3b forged OfNat UInt8]: exploit was NOT rejected!\n");
      return 65;
    }
    printf("PASS[T6e P0-3b forged OfNat UInt8 rejected]: %s\n", err);
    lean_dec(ba_forged);

    /* T6d (P1-2): 64-bit `arena_stride` overflow `SIZE_MAX - 10` MUST fail closed! */
    LkPhoasJit3BufResult ov_res{};
    err[0] = '\0';
    rc = lk_phoas_jit_call_3ba(
        &code_lrat, reinterpret_cast<const uint8_t*>(dimacs), SIZE_MAX - 10u, nullptr,
        lrat_accept, sizeof(lrat_accept), nullptr,
        work.data(), work.size(), nullptr, &ov_res, err, sizeof(err));
    if (rc != LK_PHOAS_JIT_ERR_ARENA) {
      fprintf(stderr, "FAIL[T6d P1-2 arena overflow]: expected ERR_ARENA, got %d\n", rc);
      return 64;
    }
    printf("PASS[T6d P1-2 arena_stride overflow rejected]: %s\n", err);

    /* =========================================================================
     * TEST 7: Audit R193-P0-1 (Embedded-NUL fn) & R193-P0-2 (Injective Name Keys)
     * ========================================================================= */
    /* T7a: Direct injective key verification across all 4 collision families + edge cases. */
    {
      lean_object* nm_A = lean_name_mk_string(lean_box(0), lean_mk_string("A"));
      lean_inc(nm_A);
      lean_object* fam1_a = lean_name_mk_string(nm_A, lean_mk_string("b.c"));     /* A.«b.c» */
      lean_inc(nm_A);
      lean_object* fam1_b = lean_name_mk_string(
          lean_name_mk_string(nm_A, lean_mk_string("b")), lean_mk_string("c"));   /* A.b.c */
      lean_inc(nm_A);
      lean_object* fam2_a = lean_name_mk_string(nm_A, lean_mk_string("1"));       /* A.«1» */
      lean_inc(nm_A);
      lean_object* fam2_b = lean_name_mk_numeral(nm_A, lean_box(1));              /* .num A 1 */
      lean_inc(nm_A);
      lean_object* fam3_a = lean_name_mk_string(nm_A, lean_mk_string(""));        /* A.«» */
      lean_object* fam3_b = lean_name_mk_string(lean_box(0), lean_mk_string("A.")); /* «A.» */
      lean_object* fam4_a = lean_name_mk_string(
          lean_box(0), lean_mk_string_from_bytes("f\0x", 3u));                    /* «f\0x» */
      lean_object* fam4_b = lean_name_mk_string(lean_box(0), lean_mk_string("f")); /* f */
      lean_dec(nm_A);

      auto enc_key = [](lean_object* nm, std::string& out) -> bool {
        char buf[512];
        size_t n = 0u;
        if (!lk_phoas_jit_encode_name_key(nm, buf, sizeof(buf), &n)) return false;
        out.assign(buf, n);
        return true;
      };

      struct ColPair { const char* label; lean_object* a; lean_object* b; };
      ColPair pairs[4] = {
        {"A.«b.c» vs A.b.c", fam1_a, fam1_b},
        {"A.«1» vs .num A 1", fam2_a, fam2_b},
        {"A.«» vs «A.»", fam3_a, fam3_b},
        {"«f\\0x» vs f", fam4_a, fam4_b},
      };
      for (int i = 0; i < 4; i++) {
        std::string ka, kb;
        if (!enc_key(pairs[i].a, ka) || !enc_key(pairs[i].b, kb) || ka == kb) {
          fprintf(stderr, "FAIL[T7a %s]: injective key collision or encode error!\n",
                  pairs[i].label);
          return 70;
        }
      }
      /* Verify exact byte-for-byte encoding of embedded-NUL Name.str component. */
      std::string k_nul, k_f;
      if (!enc_key(fam4_a, k_nul) || !enc_key(fam4_b, k_f) ||
          k_nul != std::string("AS3:f\0x", 7u) || k_f != std::string("AS1:f", 5u)) {
        fprintf(stderr, "FAIL[T7a embedded-NUL bytes]: len=%zu/%zu\n", k_nul.size(), k_f.size());
        return 71;
      }

      /* Fail-closed: big GMP/mpz Name.num MUST be rejected. */
      TestRawMpz bigz{};
      __gmpz_init(&bigz);
      uint64_t* bl = static_cast<uint64_t*>(__gmpz_realloc(&bigz, 2));
      bl[0] = 0ULL;
      bl[1] = 1ULL;
      bigz._mp_size = 2;
      lean_object* big_nat = lean_alloc_mpz(&bigz);
      __gmpz_clear(&bigz);
      lean_object* nm_bignum = lean_name_mk_numeral(lean_box(0), big_nat);
      char tmpbuf[128];
      size_t tmplen = 999u;
      if (lk_phoas_jit_encode_name_key(nm_bignum, tmpbuf, sizeof(tmpbuf), &tmplen) != 0) {
        fprintf(stderr, "FAIL[T7a big-nat Name.num]: expected rejection!\n");
        return 72;
      }
      lean_dec(nm_bignum);

      /* Fail-closed: recursion depth > 256 MUST be rejected. */
      lean_object* nm_deep = lean_box(0);
      for (int d = 0; d < 260; d++) {
        nm_deep = lean_name_mk_string(nm_deep, lean_mk_string("x"));
      }
      if (lk_phoas_jit_encode_name_key(nm_deep, tmpbuf, sizeof(tmpbuf), &tmplen) != 0) {
        fprintf(stderr, "FAIL[T7a depth>256 Name]: expected rejection!\n");
        return 73;
      }
      lean_dec(nm_deep);
      printf("PASS[T7a R193-P0-2 injective name keys]: 4 collision families + big-nat + depth>256\n");

      /* T7b: Live cache separation in g_lookup_cache & g_ir_code_cache across all 4 families! */
      lk_phoas_jit_clear_lookup_cache();
      lean_inc(kenv);
      lean_object* kenv_col = kenv;
      for (int i = 0; i < 4; i++) {
        lean_object* next1 = add_mod_alias_defn(kenv_col, pairs[i].a, nm_three);
        lean_dec(kenv_col);
        if (!next1) {
          fprintf(stderr, "FAIL[T7b setup %s a]: add_mod_alias_defn failed\n", pairs[i].label);
          return 74;
        }
        lean_object* next2 = add_mod_alias_defn(next1, pairs[i].b, nm_collatz);
        lean_dec(next1);
        if (!next2) {
          fprintf(stderr, "FAIL[T7b setup %s b]: add_mod_alias_defn failed\n", pairs[i].label);
          return 74;
        }
        kenv_col = next2;
      }
      for (int i = 0; i < 4; i++) {
        LkPhoasJitCode c_a{}, c_bad{}, c_b{}, c_a2{}, c_b2{};
        err[0] = '\0';
        rc = lk_phoas_jit_compile_and_load(
            kenv_col, 1, pairs[i].a, "three_buf_mix", &c_a, err, sizeof(err));
        if (rc != LK_PHOAS_JIT_OK || c_a.cache_hit != 0u || c_a.arity != 6u) {
          fprintf(stderr, "FAIL[T7b %s cold a]: rc=%d hit=%u arity=%u err=%s\n",
                  pairs[i].label, rc, c_a.cache_hit, c_a.arity, err);
          return 75;
        }
        /* Must NOT hit cached `pairs[i].a` when compiling colliding `pairs[i].b`! */
        err[0] = '\0';
        rc = lk_phoas_jit_compile_and_load(
            kenv_col, 1, pairs[i].b, "three_buf_mix", &c_bad, err, sizeof(err));
        if (rc != LK_PHOAS_JIT_ERR_GATE) {
          fprintf(stderr, "FAIL[T7b %s collision]: expected ERR_GATE, got rc=%d hit=%u!\n",
                  pairs[i].label, rc, c_bad.cache_hit);
          return 76;
        }
        err[0] = '\0';
        rc = lk_phoas_jit_compile_and_load(
            kenv_col, 1, pairs[i].b, "collatz_check", &c_b, err, sizeof(err));
        if (rc != LK_PHOAS_JIT_OK || c_b.cache_hit != 0u || c_b.arity != 2u) {
          fprintf(stderr, "FAIL[T7b %s cold b]: rc=%d hit=%u arity=%u err=%s\n",
                  pairs[i].label, rc, c_b.cache_hit, c_b.arity, err);
          return 77;
        }
        /* Both entries must remain independently cached with distinct code handles. */
        rc = lk_phoas_jit_compile_and_load(
            kenv_col, 1, pairs[i].a, "three_buf_mix", &c_a2, err, sizeof(err));
        if (rc != LK_PHOAS_JIT_OK || c_a2.cache_hit != 1u || c_a2.arity != 6u ||
            c_a2.code_base != c_a.code_base) {
          fprintf(stderr, "FAIL[T7b %s rehit a]: rc=%d hit=%u arity=%u\n",
                  pairs[i].label, rc, c_a2.cache_hit, c_a2.arity);
          return 78;
        }
        rc = lk_phoas_jit_compile_and_load(
            kenv_col, 1, pairs[i].b, "collatz_check", &c_b2, err, sizeof(err));
        if (rc != LK_PHOAS_JIT_OK || c_b2.cache_hit != 1u || c_b2.arity != 2u ||
            c_b2.code_base != c_b.code_base) {
          fprintf(stderr, "FAIL[T7b %s rehit b]: rc=%d hit=%u arity=%u\n",
                  pairs[i].label, rc, c_b2.cache_hit, c_b2.arity);
          return 79;
        }
      }
      printf("PASS[T7b R193-P0-2 live cache separation]: 0 cross-hits across all 4 collision families\n");
      lean_dec(kenv_col);
      lean_dec(fam1_a); lean_dec(fam1_b);
      lean_dec(fam2_a); lean_dec(fam2_b);
      lean_dec(fam3_a); lean_dec(fam3_b);
      lean_dec(fam4_a); lean_dec(fam4_b);
    }

    /* T7c (R193-P0-1): Empty and embedded-NUL `fn` literals MUST be rejected fail-closed! */
    {
      lean_object* fn_empty = mk_str_lit_bytes_e("", 0u);
      lean_object* fn_nul_mid = mk_str_lit_bytes_e("lrat_check_bytes\0extra", 22u);
      lean_object* fn_nul_lead = mk_str_lit_bytes_e("\0lrat_check_bytes", 17u);
      lean_object* bad_fns[3] = {fn_empty, fn_nul_mid, fn_nul_lead};
      const char* bad_lbls[3] = {"empty", "mid-NUL", "lead-NUL"};
      for (int i = 0; i < 3; i++) {
        err[0] = '\0';
        lean_object* bad_out = lk_phoas_jit_eval_qbe3wp_expr(
            kenv, 1, mod_e, bad_fns[i], b0_e, b1_e, b2_e, hwp_real,
            &q3_code, &q3_res, err, sizeof(err));
        if (bad_out != nullptr || strstr(err, "empty or NUL-containing fn literal") == nullptr) {
          fprintf(stderr, "FAIL[T7c R193-P0-1 %s]: out=%p err=%s\n",
                  bad_lbls[i], (void*)bad_out, err);
          return 80;
        }
      }
      printf("PASS[T7c R193-P0-1 empty/embedded-NUL fn literals rejected]: %s\n", err);
      lean_dec(fn_empty);
      lean_dec(fn_nul_mid);
      lean_dec(fn_nul_lead);
    }

    /* T7d (Bonus R193-P0-2): Single-component `«LeanQbe.T.Native.zeroByteArray»` spoof MUST fail! */
    {
      lean_object* spoof_nm = lean_name_mk_string(
          lean_box(0), lean_mk_string("LeanQbe.T.Native.zeroByteArray"));
      lean_object* spoof_b2 = lean_expr_mk_app(
          lean_expr_mk_const(spoof_nm, lean_box(0)), mk_nat_lit_e(67108864ULL));
      err[0] = '\0';
      lean_object* bad_spoof = lk_phoas_jit_eval_qbe3wp_expr(
          kenv, 1, mod_e, fn_e, b0_e, b1_e, spoof_b2, hwp_real,
          &q3_code, &q3_res, err, sizeof(err));
      if (bad_spoof != nullptr ||
          strstr(err, "unrecognized or non-canonical ByteArray") == nullptr) {
        fprintf(stderr, "FAIL[T7d dotted-name ByteArray spoof]: out=%p err=%s\n",
                (void*)bad_spoof, err);
        return 81;
      }
      printf("PASS[T7d dotted-name ByteArray constant spoof rejected]: %s\n", err);
      lean_dec(spoof_b2);
    }

    lean_dec(hwp_real);
    lean_dec(b2_e);
    lean_dec(b1_e);
    lean_dec(b0_e);
    lean_dec(fn_e);
    lean_dec(mod_e);
  }

  LkPhoasJitStats st{};
  lk_phoas_jit_get_stats(&st);
  printf("STATS calls=%llu hits=%llu misses=%llu errs=%llu execs=%llu "
         "compile_ms=%.2f mmap_us=%.1f exec_us=%.1f\n",
         (unsigned long long)st.compile_calls,
         (unsigned long long)st.cache_hits,
         (unsigned long long)st.cache_misses,
         (unsigned long long)st.compile_errors,
         (unsigned long long)st.exec_calls,
         static_cast<double>(st.total_compile_ns) / 1e6,
         static_cast<double>(st.total_mmap_ns) / 1e3,
         static_cast<double>(st.total_exec_ns) / 1e3);

  lk_phoas_jit_clear_lookup_cache();
  lean_dec(nm_ext);
  lean_dec(nm_nat_zero);
  lean_dec(nm_bad_ax);
  lean_dec(nm_lrat);
  lean_dec(nm_collatz);
  lean_dec(nm_three);
  lean_dec(kenv_hostile);
  lean_dec(kenv);
  lean_dec(env);
  printf("ALL_PHOAS_JIT_BRIDGE_TESTS_PASSED\n");
  return 0;
}
