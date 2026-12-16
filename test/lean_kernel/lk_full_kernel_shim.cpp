// Stage T3 Full Verified LeanQbe ELF64 Kernel Shim (x86-64 SysV & AArch64 AAPCS64).
//
// Links directly against verified LeanQbe-emitted ELF64 objects:
//   - lk_rt_core_env.o  (Layer 1 Runtime + Core + Env + LocalCtx + Quot + Layer 1b AccelHook)
//   - lk_tc_engine.o    (Layer 2 Cyclic Tarjan-SCC TypeChecker engine + Mode-V unfold_definition)
//   - lk_add_decl_ind.o (Layer 3a Inductive/Nested + Layer 3b AddDecl + FullKernel ABI)
//   - lk_wp_hook.o      (Strictly read-only ProofGate + EnvPinned + CoreVM)
//   - jit_wp_emit.o     (Verified Mode-V Zero-SFI native JIT emitter)
// Zero PrintC and zero host-cc compilation of verified LeanKernel code!

#if defined(__x86_64__)
#define LK_JIT_WP_EMIT jitwpx64_emit
#elif defined(__aarch64__)
#define LK_JIT_WP_EMIT jitwpa64_emit
#else
#error "lk_full_kernel_shim.cpp requires x86-64 SysV or AArch64 AAPCS64 ABI"
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <type_traits>
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#include <lean/lean.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
#define _Static_assert static_assert

#include "c0_growable_alloc.h"
#include "lk_proof_gate.h"
#include "lk_hook_abi.h"
#include "lk_full_kernel_abi.h"
#include "lk_phoas_jit_bridge.h"
#include "lk_std3_clean_hints.hpp"

/* Non-trivial 8-byte RAII return wrapper matching lean::expr / lean::environment sret ABI. */
struct LkObjRet {
  lean_object* m_obj;

  explicit LkObjRet(lean_object* o = nullptr) noexcept : m_obj(o) {}
  LkObjRet(const LkObjRet& o) noexcept : m_obj(o.m_obj) {
    if (m_obj) lean_inc(m_obj);
  }
  LkObjRet(LkObjRet&& o) noexcept : m_obj(o.m_obj) { o.m_obj = nullptr; }
  LkObjRet& operator=(const LkObjRet& o) noexcept {
    if (this != &o) {
      if (o.m_obj) lean_inc(o.m_obj);
      if (m_obj) lean_dec(m_obj);
      m_obj = o.m_obj;
    }
    return *this;
  }
  LkObjRet& operator=(LkObjRet&& o) noexcept {
    if (this != &o) {
      if (m_obj) lean_dec(m_obj);
      m_obj = o.m_obj;
      o.m_obj = nullptr;
    }
    return *this;
  }
  ~LkObjRet() noexcept {
    if (m_obj) lean_dec(m_obj);
  }
  lean_object* release() noexcept {
    lean_object* r = m_obj;
    m_obj = nullptr;
    return r;
  }
};

static_assert(sizeof(LkObjRet) == sizeof(lean_object*), "LkObjRet size");
static_assert(!std::is_trivially_copyable<LkObjRet>::value, "LkObjRet sret ABI");

/* Upstream C++ kernel symbols via asm aliases. */
extern LkObjRet lk_real_whnf_core(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj)
    __asm__("__real__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb");
extern LkObjRet lk_real_whnf_core_cached(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj, uint8_t cache)
    __asm__("__real__ZN4lean12type_checker16whnf_core_cachedERKNS_4exprEbbb");
extern LkObjRet lk_real_whnf(void* tc, lean_object* const* e_ptr)
    __asm__("__real__ZN4lean12type_checker4whnfERKNS_4exprE");
extern uint8_t lk_real_is_def_eq(
    void* tc, lean_object* const* a, lean_object* const* b)
    __asm__("__real__ZN4lean12type_checker9is_def_eqERKNS_4exprES3_");
extern LkObjRet lk_real_infer_type(void* tc, lean_object* const* e_ptr)
    __asm__("__real__ZN4lean12type_checker10infer_typeERKNS_4exprE");
extern LkObjRet lk_real_check(
    void* tc, lean_object* const* e_ptr, lean_object* const* lps_ptr)
    __asm__("__real__ZN4lean12type_checker5checkERKNS_4exprERKNS_8list_refINS_4nameEEE");
extern LkObjRet lk_real_check_ignore_undef(void* tc, lean_object* const* e_ptr)
    __asm__("__real__ZN4lean12type_checker32check_ignore_undefined_universesERKNS_4exprE");
extern void lk_real_tc_ctor1(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety)
    __asm__("__real__ZN4lean12type_checkerC1ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE");
extern void lk_real_tc_ctor2(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety)
    __asm__("__real__ZN4lean12type_checkerC2ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE");

extern void lk_env_add_core(lean_object** env_ptr, lean_object* const* cinfo_ptr)
    __asm__("_ZN4lean11environment8add_coreERKNS_13constant_infoE");
extern void lk_env_mark_quot_initialized(lean_object** env_ptr)
    __asm__("_ZN4lean11environment21mark_quot_initializedEv");

__attribute__((visibility("default")))
LkObjRet lk_wrap_whnf_core(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj)
    __asm__("__wrap__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb");
__attribute__((visibility("default")))
LkObjRet lk_wrap_whnf_core_cached(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj, uint8_t cache)
    __asm__("__wrap__ZN4lean12type_checker16whnf_core_cachedERKNS_4exprEbbb");
__attribute__((visibility("default")))
LkObjRet lk_wrap_whnf(void* tc, lean_object* const* e_ptr)
    __asm__("__wrap__ZN4lean12type_checker4whnfERKNS_4exprE");
__attribute__((visibility("default")))
uint8_t lk_wrap_is_def_eq(void* tc, lean_object* const* a, lean_object* const* b)
    __asm__("__wrap__ZN4lean12type_checker9is_def_eqERKNS_4exprES3_");
__attribute__((visibility("default")))
LkObjRet lk_wrap_infer_type(void* tc, lean_object* const* e_ptr)
    __asm__("__wrap__ZN4lean12type_checker10infer_typeERKNS_4exprE");
__attribute__((visibility("default")))
LkObjRet lk_wrap_check(
    void* tc, lean_object* const* e_ptr, lean_object* const* lps_ptr)
    __asm__("__wrap__ZN4lean12type_checker5checkERKNS_4exprERKNS_8list_refINS_4nameEEE");
__attribute__((visibility("default")))
LkObjRet lk_wrap_check_ignore_undef(void* tc, lean_object* const* e_ptr)
    __asm__("__wrap__ZN4lean12type_checker32check_ignore_undefined_universesERKNS_4exprE");
__attribute__((visibility("default")))
void lk_wrap_tc_ctor1(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety)
    __asm__("__wrap__ZN4lean12type_checkerC1ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE");
__attribute__((visibility("default")))
void lk_wrap_tc_ctor2(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety)
    __asm__("__wrap__ZN4lean12type_checkerC2ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE");

struct LkRawMpz {
  int _mp_alloc;
  int _mp_size;
  uint64_t* _mp_d;
};
static_assert(sizeof(LkRawMpz) == sizeof(LkHookMpz) - sizeof(LkHookObj),
              "LkRawMpz layout");

extern "C" {

extern lean_object* lean_name_mk_string(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_const(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_app(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_lit(lean_object*);
extern lean_object* lean_environment_find(lean_object* env, lean_object* name);
extern void lk_build_trusted_wp_cfg(
    LkHookConfig* out_cfg, LkWpHookConfig* out_wp_cfg, u64* out_csw_name);

extern void __gmpz_init(LkRawMpz* z);
extern void __gmpz_clear(LkRawMpz* z);
extern void __gmpz_neg(LkRawMpz* rop, const LkRawMpz* op);
extern void __gmpz_import(LkRawMpz* rop, size_t count, int order, size_t size,
                          int endian, size_t nails, const void* op);
extern lean_object* lean_alloc_mpz(LkRawMpz* z);

extern lean_object* __real_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
extern lean_object* __real_lean_add_decl_without_checking(
    lean_object* env, b_lean_obj_arg decl);
extern lean_object* __real_lean_kernel_check(
    lean_object* env, lean_object* lctx, lean_object* e);
extern lean_object* __real_lean_kernel_whnf(
    lean_object* env, lean_object* lctx, lean_object* e);
extern lean_object* __real_lean_kernel_is_def_eq(
    lean_object* env, lean_object* lctx, lean_object* a, lean_object* b);
extern lean_object* lean_elab_environment_to_kernel_env(lean_object* env);
extern lean_object* lean_elab_environment_update_base_after_kernel_add(
    lean_object* env, lean_object* kenv);
extern uint8_t lean_io_cancel_token_is_set(lean_object* tk);

extern lean_object* l_Lean_Name_toStringWithToken___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Expr_dbgToString___boxed(lean_object*);
extern lean_object* l_Lean_LocalContext_empty;
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

__attribute__((weak)) extern lean_object* lk_phoas_jit_eval_qbe3wp_expr(
    lean_object*, int, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*,
    lean_object*, LkPhoasJitCode*, LkPhoasJit3BufResult*, char*, size_t);

} /* extern "C" */

struct LkMpzGuard {
  LkRawMpz z;
  LkMpzGuard() noexcept { __gmpz_init(&z); }
  ~LkMpzGuard() noexcept { __gmpz_clear(&z); }
  LkMpzGuard(const LkMpzGuard&) = delete;
  LkMpzGuard& operator=(const LkMpzGuard&) = delete;
};

struct LkMutexLock {
  pthread_mutex_t* mu;
  explicit LkMutexLock(pthread_mutex_t* m) noexcept : mu(m) { pthread_mutex_lock(mu); }
  ~LkMutexLock() noexcept { pthread_mutex_unlock(mu); }
  LkMutexLock(const LkMutexLock&) = delete;
  LkMutexLock& operator=(const LkMutexLock&) = delete;
};

struct LkMmapGuard {
  void* ptr = nullptr;
  size_t len = 0u;
  ~LkMmapGuard() noexcept {
    if (ptr && len > 0u) munmap(ptr, len);
  }
  LkMmapGuard() noexcept = default;
  LkMmapGuard(const LkMmapGuard&) = delete;
  LkMmapGuard& operator=(const LkMmapGuard&) = delete;
};

template <typename T>
struct LkHeapBuf {
  T* ptr = nullptr;
  size_t len = 0u;
  size_t cap = 0u;
  LkHeapBuf() noexcept = default;
  ~LkHeapBuf() noexcept { free(ptr); }
  LkHeapBuf(const LkHeapBuf&) = delete;
  LkHeapBuf& operator=(const LkHeapBuf&) = delete;
  bool resize(size_t n) noexcept {
    if (n > cap) {
      size_t nc = (n > 0u) ? n : 1u;
      T* next = (T*)realloc(ptr, nc * sizeof(T));
      if (!next) return false;
      ptr = next;
      cap = nc;
    }
    len = n;
    return true;
  }
  T* data() noexcept { return ptr; }
  size_t size() const noexcept { return len; }
};

struct LkTlsBuffers {
  LkHeapBuf<u64> wl_pairs;
  LkHeapBuf<u8> prog_buf;
  LkHeapBuf<u8> in_buf;
  LkHeapBuf<u8> work_buf;
  LkHeapBuf<u64> pg_expr_stk;
  LkHeapBuf<u64> pg_vis_buf;
  LkHeapBuf<u8> jit_code_buf;
  LkHeapBuf<u64> jit_work_buf;
  LkHeapBuf<u8> jit_arena_buf;
  LkHeapBuf<u8> jit_frame_buf;

  LkTlsBuffers() noexcept {
    if (wl_pairs.resize(4096u * 2u)) {
      memset(wl_pairs.data(), 0, wl_pairs.size() * sizeof(u64));
    }
  }
};

/* Global stats counters (superset of Stage T0/T1/T2 LK_SWAP_STATS). */
static uint64_t g_lk_add_decl_cnt = 0;
static uint64_t g_lk_check_cnt = 0;
static uint64_t g_lk_whnf_cnt = 0;
static uint64_t g_lk_defeq_cnt = 0;
static uint64_t g_lk_whnf_core_cnt = 0;
static uint64_t g_lk_hook_hit_cnt = 0;
static uint64_t g_lk_hook_reject_cnt = 0;
static uint64_t g_lk_shadow_match_cnt = 0;
static uint64_t g_lk_err_env_unpinned_cnt = 0;
static uint64_t g_lk_buf_grow_cnt = 0;
static uint64_t g_lk_wp_jit_hit_cnt = 0;
static uint64_t g_lk_wp_jit_reject_cnt = 0;
static uint64_t g_lk_wp_shadow_match_cnt = 0;
static uint64_t g_lk_wp_jit_cache_hit_cnt = 0;
static uint64_t g_lk_corevm_exec_ns = 0;
static uint64_t g_lk_wp_jit_exec_ns = 0;
static uint64_t g_fk_add_decl_cnt = 0;
static uint64_t g_fk_shadow_matches = 0;
static uint64_t g_fk_cinfo_checked = 0;
static uint64_t g_fk_live_leaks = 0;
static uint64_t g_fk_up_tc_calls = 0;
static uint64_t g_fk_reject_matches = 0;
static uint64_t g_fk_ex_tag_matches = 0;
static uint64_t g_fk_ex_tag_mismatches = 0;
static uint64_t g_fk_last_ex_tag = 255;

static pthread_once_t g_cfg_once = PTHREAD_ONCE_INIT;
static LkHookConfig g_cfg;
static LkWpHookConfig g_wp_cfg;
static u64 g_nm_CallSafeWithin = 0ULL;
static lean_object* g_nm_Nat_zero = nullptr;
static lean_object* g_nm_Quots[4] = { nullptr, nullptr, nullptr, nullptr };
static lean_object* g_expr_lit_zero = nullptr;
static lean_object* g_expr_res_ok_prod_nat_nat = nullptr;
static lean_object* g_expr_prod_mk_nat_nat = nullptr;
static lean_object* g_expr_call_safe_within = nullptr;
static lean_object* g_nm_evalQbe3Wp = nullptr;
static lean_object* g_expr_qbe3wp_singleton = nullptr;

static inline uint64_t lk_mono_ns(void) noexcept {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0ULL;
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline bool lk_is_debug(void) noexcept {
  const char* dbg = getenv("LK_SWAP_DEBUG");
  return dbg && dbg[0] && dbg[0] != '0';
}

static void lk_qbe3wp_init_names(void);
static void lk_init_once(void) {
  lk_build_trusted_wp_cfg(&g_cfg, &g_wp_cfg, &g_nm_CallSafeWithin);

  lean_object* csw_nm = (lean_object*)(uintptr_t)g_nm_CallSafeWithin;
  lean_inc(csw_nm);
  g_expr_call_safe_within = lean_expr_mk_const(csw_nm, lean_box(0));
  lean_mark_persistent(g_expr_call_safe_within);

  lean_object* nm_Nat = lean_name_mk_string(lean_box(0), lean_mk_string("Nat"));
  lean_inc(nm_Nat);
  g_nm_Nat_zero = lean_name_mk_string(nm_Nat, lean_mk_string("zero"));
  lean_mark_persistent(g_nm_Nat_zero);

  lean_object* nm_Quot = lean_name_mk_string(lean_box(0), lean_mk_string("Quot"));
  lean_mark_persistent(nm_Quot);
  g_nm_Quots[0] = nm_Quot;
  static const char* const kQuotSub[3] = { "mk", "lift", "ind" };
  for (int qi = 0; qi < 3; qi++) {
    lean_inc(nm_Quot);
    g_nm_Quots[qi + 1] = lean_name_mk_string(nm_Quot, lean_mk_string(kQuotSub[qi]));
    lean_mark_persistent(g_nm_Quots[qi + 1]);
  }

  lean_object* lit0 = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(lit0, 0, lean_box(0));
  g_expr_lit_zero = lean_expr_mk_lit(lit0);
  lean_mark_persistent(g_expr_lit_zero);

  lean_object* nm_Prod = lean_name_mk_string(lean_box(0), lean_mk_string("Prod"));
  lean_inc(nm_Prod);
  lean_object* nm_Prod_mk = lean_name_mk_string(nm_Prod, lean_mk_string("mk"));

  lean_object* lv0_1 = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(lv0_1, 0, lean_box(0));
  lean_ctor_set(lv0_1, 1, lean_box(0));
  lean_object* lv0_2 = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(lv0_2, 0, lean_box(0));
  lean_ctor_set(lv0_2, 1, lv0_1);
  lean_mark_persistent(lv0_2);

  lean_object* e_nat = lean_expr_mk_const(nm_Nat, lean_box(0));
  lean_mark_persistent(e_nat);

  lean_object* e_prod = lean_expr_mk_const(nm_Prod, lv0_2);
  lean_object* prod_nat = lean_expr_mk_app(e_prod, e_nat);
  lean_object* e_prod_nat_nat = lean_expr_mk_app(prod_nat, e_nat);

  lean_object* nm_Res = lean_name_mk_string(lean_box(0), lean_mk_string("LeanQbe"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("T"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Examples"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("LeanKernel"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Accel"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Res"));
  lean_object* nm_Res_ok = lean_name_mk_string(nm_Res, lean_mk_string("ok"));

  lean_object* e_res_ok = lean_expr_mk_const(nm_Res_ok, lean_box(0));
  g_expr_res_ok_prod_nat_nat = lean_expr_mk_app(e_res_ok, e_prod_nat_nat);
  lean_mark_persistent(g_expr_res_ok_prod_nat_nat);

  lean_object* e_pmk = lean_expr_mk_const(nm_Prod_mk, lv0_2);
  lean_object* pmk1 = lean_expr_mk_app(e_pmk, e_nat);
  g_expr_prod_mk_nat_nat = lean_expr_mk_app(pmk1, e_nat);
  lean_mark_persistent(g_expr_prod_mk_nat_nat);
  lk_qbe3wp_init_names();
}

/* ---- Persistent .olean / ImportedTree Pre-Forcer (blocks object.cpp:567 mark_mt hazard) ---- */

/* Unbounded open-addressing pointer set (avoids STL -lc++ ABI coupling and 64-entry caps). */
struct LkPtrSet {
  const void** keys = nullptr;
  size_t cap = 0u;
  size_t len = 0u;
  ~LkPtrSet() noexcept { free(keys); }
  LkPtrSet() noexcept = default;
  LkPtrSet(const LkPtrSet&) = delete;
  LkPtrSet& operator=(const LkPtrSet&) = delete;

  static inline size_t hash_ptr(const void* p) noexcept {
    uint64_t k = (uint64_t)(uintptr_t)p;
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    return (size_t)k;
  }

  bool contains(const void* p) const noexcept {
    if (!keys || cap == 0u || !p) return false;
    size_t mask = cap - 1u;
    size_t idx = hash_ptr(p) & mask;
    while (keys[idx] != nullptr) {
      if (keys[idx] == p) return true;
      idx = (idx + 1u) & mask;
    }
    return false;
  }

  void insert(const void* p) {
    if (!p) return;
    if (cap == 0u || (len + 1u) * 2u > cap) {
      size_t ncap = (cap == 0u) ? 64u : (cap * 2u);
      const void** nk = (const void**)calloc(ncap, sizeof(const void*));
      if (!nk) abort();
      size_t nmask = ncap - 1u;
      for (size_t i = 0; i < cap; i++) {
        if (keys[i] != nullptr) {
          size_t idx = hash_ptr(keys[i]) & nmask;
          while (nk[idx] != nullptr) idx = (idx + 1u) & nmask;
          nk[idx] = keys[i];
        }
      }
      free(keys);
      keys = nk;
      cap = ncap;
    }
    size_t mask = cap - 1u;
    size_t idx = hash_ptr(p) & mask;
    while (keys[idx] != nullptr) {
      if (keys[idx] == p) return;
      idx = (idx + 1u) & mask;
    }
    keys[idx] = p;
    len++;
  }
};

static pthread_mutex_t g_forced_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkPtrSet g_forced_iconsts;

/* Thread-safe ImportedTree lazy-thunk pre-forcer (S2): ONLY calls thread-safe `lean_thunk_get`,
 * NEVER calls non-atomic `lean_mark_persistent` on MT-shared `Environment`/`map₂` objects! */
static void lk_force_itree_thunks(lean_object* tree) {
  if (!tree || lean_is_scalar(tree)) return;
  unsigned tag = lean_obj_tag(tree);
  if (tag == LK_H_ITREE_MERGED || tag == LK_H_ITREE_LAZY) {
    lean_object* cs = lean_ctor_get(tree, 2u);
    if (tag == LK_H_ITREE_LAZY && cs && !lean_is_scalar(cs) &&
        lean_obj_tag(cs) == LK_H_TAG_THUNK) {
      cs = lean_thunk_get(cs);
    }
    if (cs && !lean_is_scalar(cs) && lean_obj_tag(cs) == LeanArray) {
      size_t n = lean_array_size(cs);
      for (size_t i = 0; i < n; i++) {
        lk_force_itree_thunks(lean_array_get_core(cs, i));
      }
    }
  }
}

static void lk_prepare_upstream_env(lean_object* env) {
  if (!env || lean_is_scalar(env) || lean_obj_tag(env) != 0u || lean_ctor_num_objs(env) < 4u) {
    return;
  }
  lean_object* cmap = lean_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  if (!cmap || lean_is_scalar(cmap) || lean_ctor_num_objs(cmap) < 2u) return;

  lean_object* iconsts = lean_ctor_get(cmap, LK_H_CMAP_IMPORTED_IDX);
  if (iconsts && !lean_is_scalar(iconsts) && lean_ctor_num_objs(iconsts) >= 2u) {
    LkMutexLock lk(&g_forced_mtx);
    if (!g_forced_iconsts.contains(iconsts)) {
      lean_object* root_tree = lean_ctor_get(iconsts, 1u);
      lk_force_itree_thunks(root_tree);
      if (g_forced_iconsts.len < 4096u) {
        lean_inc(iconsts);
        g_forced_iconsts.insert(iconsts);
      }
    }
  }
}

/* ---- Reusable Multi-Slab C0MultiHeap Runtime Pool ---- */

static constexpr size_t LK_FK_MAX_SLABS = 32u;

struct LkFkRuntimePool {
  LkFkRuntimeBuf rt;
  void* slabs[LK_FK_MAX_SLABS];
  size_t slab_lens[LK_FK_MAX_SLABS];
  size_t num_slabs = 0u;
  bool inited = false;
  uint64_t env_gen = 1ULL;

  bool ensure_init() noexcept {
    if (inited) return true;
    memset(&rt, 0, sizeof(rt));
    lk_fk_rt_init(&rt);
    if (!add_slab(128ULL * 1024ULL * 1024ULL)) {
      lk_fk_rt_destroy(&rt);
      return false;
    }
    inited = true;
    return true;
  }

  bool add_slab(size_t bytes) noexcept {
    if (num_slabs >= LK_FK_MAX_SLABS) return false;
    void* mem = mmap(nullptr, bytes, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return false;
    if (lk_fk_rt_add_slab(&rt, (uint64_t)(uintptr_t)mem, (uint64_t)bytes) == 0ULL) {
      munmap(mem, bytes);
      return false;
    }
    slabs[num_slabs] = mem;
    slab_lens[num_slabs] = bytes;
    num_slabs++;
    return true;
  }

  /* Doubling slab growth (128 MiB -> 256 MiB -> 512 MiB -> 1 GiB cap, up to 32 slabs) for S3. */
  bool add_next_slab() noexcept {
    size_t prev = (num_slabs > 0u) ? slab_lens[num_slabs - 1u] : (128ULL * 1024ULL * 1024ULL);
    size_t cap = 1024ULL * 1024ULL * 1024ULL;
    size_t next = (prev < cap / 2u) ? (prev * 2u) : cap;
    return add_slab(next);
  }
};

static pthread_mutex_t g_fk_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkFkRuntimePool g_fk_pool;
static pthread_mutex_t g_fk_nested_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkFkRuntimePool g_fk_nested_pool;
static uint32_t g_qbe3wp_active = 0u;
static lean_object* lk_c0_to_lean_temp(uint64_t root);

/* ---- EnvPinned & W^X JIT Caches (shared with Mode-V callback) ---- */

struct LkEnvCacheEntry {
  lean_object* cmap;
  u64 local_root;
  u64 iconsts;
  u64 cache_opt;
  u64 tree;
  u64 verified_pins;
  uint8_t quot_init;
};
static constexpr size_t LK_ENV_CACHE_CAP = 8u;
static pthread_mutex_t g_env_cache_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkEnvCacheEntry g_env_cache[LK_ENV_CACHE_CAP];
static size_t g_env_cache_len = 0u;
static size_t g_env_cache_next = 0u;

struct LkJitCacheEntry {
  uint8_t* prog_bytes;
  size_t prog_len;
  uint64_t prog_hash;
  void* code_map;
  size_t map_len;
  uint64_t code_len;
  uint64_t eff_out_len;
  uint64_t eff_max_depth;
};
static constexpr size_t LK_JIT_CACHE_CAP = 64u;
static pthread_mutex_t g_jit_cache_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkJitCacheEntry g_jit_cache[LK_JIT_CACHE_CAP];
static size_t g_jit_cache_len = 0u;

static uint64_t lk_fnv1a64(const uint8_t* data, size_t len) noexcept {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < len; i++) {
    h ^= (uint64_t)data[i];
    h *= 1099511628211ULL;
  }
  return h;
}

/* TCB-P0-1: require `env.quotInit == 1` and all 4 canonical `Quot*` constants to exist as
 * `ConstantInfo.quotInfo` (tag 4, exact kinds 0..3) in upstream `env`, read-only C0 `env`, and
 * local `lk_env`, blocking standalone `.olean` `def Quot := α` + `Quot.sound` RCE attacks. */
static bool lk_verify_quot_initialized(lean_object* env, LkFkEnvBuf* lk_env) {
  if (!env || lean_is_scalar(env)) return false;
  uint8_t qi = lean_ctor_get_uint8(env, lean_ctor_num_objs(env) * sizeof(void*));
  if (qi == 0u) return false;
  u64 pbuf[64];
  for (uint32_t k = 0u; k < 4u; k++) {
    lean_object* nm = g_nm_Quots[k];
    if (!nm) return false;
    lean_inc(env);
    lean_inc(nm);
    LkObjRet opt(lean_environment_find(env, nm));
    if (!opt.m_obj || lean_is_scalar(opt.m_obj) || lean_obj_tag(opt.m_obj) != LK_H_OPT_SOME) {
      return false;
    }
    lean_object* ci = lean_ctor_get(opt.m_obj, 0u);
    if (!ci || lean_is_scalar(ci) || lean_obj_tag(ci) != 4u /* ConstantInfo.quotInfo */) {
      return false;
    }
    lean_object* qv = lean_ctor_get(ci, 0u);
    if (!qv || lean_is_scalar(qv) || lean_ctor_get_uint8(qv, sizeof(void*)) != (uint8_t)k) {
      return false;
    }
    u64 ro_ci = lk_ro_env_find((u64)(uintptr_t)env, (u64)(uintptr_t)nm, (u64)(uintptr_t)pbuf, 64ULL);
    if (ro_ci == 0ULL || (ro_ci & 1ULL) != 0ULL) return false;
    lean_object* rci = (lean_object*)(uintptr_t)ro_ci;
    if (lean_obj_tag(rci) != 4u) return false;
    lean_object* rqv = lean_ctor_get(rci, 0u);
    if (!rqv || lean_is_scalar(rqv) || lean_ctor_get_uint8(rqv, sizeof(void*)) != (uint8_t)k) {
      return false;
    }
    if (lk_env != nullptr) {
      uint64_t lci = lk_fk_env_find(lk_env, (uint64_t)(uintptr_t)nm);
      if (lci == 0ULL || lk_cinfo_kind(lci) != 4u || lk_quot_val_kind(lk_cinfo_val(lci)) != k) {
        return false;
      }
    }
  }
  return true;
}

static bool lk_verify_pins_cached(
    lean_object* env, LkFkEnvBuf* lk_env, const LkPinEntry* pins, u64 num_pins,
    LkHookWorklist* wl) {
  if (!lk_verify_quot_initialized(env, lk_env)) return false;
  uint8_t qi = lean_ctor_get_uint8(env, lean_ctor_num_objs(env) * sizeof(void*));
  lean_object* cmap = lean_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  lean_object* local_root = lean_ctor_get(cmap, LK_H_CMAP_LOCAL_IDX);
  lean_object* iconsts = lean_ctor_get(cmap, LK_H_CMAP_IMPORTED_IDX);
  if (!iconsts || lean_is_scalar(iconsts) || lean_ctor_num_objs(iconsts) < 2u) return false;
  u64 k_local = (u64)(uintptr_t)local_root;
  u64 k_iconsts = (u64)(uintptr_t)iconsts;
  u64 k_cache = (u64)(uintptr_t)lean_ctor_get(iconsts, 0u);
  u64 k_tree = (u64)(uintptr_t)lean_ctor_get(iconsts, 1u);

  {
    LkMutexLock lk(&g_env_cache_mtx);
    for (size_t i = 0; i < g_env_cache_len; i++) {
      if (g_env_cache[i].cmap == cmap && g_env_cache[i].local_root == k_local &&
          g_env_cache[i].iconsts == k_iconsts && g_env_cache[i].cache_opt == k_cache &&
          g_env_cache[i].tree == k_tree && g_env_cache[i].quot_init == qi &&
          g_env_cache[i].verified_pins >= num_pins) {
        return true;
      }
    }
  }

  for (u64 pi = 0; pi < num_pins; pi++) {
    lean_object* nm_obj = (lean_object*)(uintptr_t)pins[pi].name_obj;
    lean_inc(env);
    lean_inc(nm_obj);
    LkObjRet opt(lean_environment_find(env, nm_obj));
    if (!opt.m_obj || lean_is_scalar(opt.m_obj) || lean_obj_tag(opt.m_obj) != LK_H_OPT_SOME) {
      return false;
    }
    lean_object* got_ci = lean_ctor_get(opt.m_obj, 0u);
    if (lk_ro_check_pin_entry(
            (u64)(uintptr_t)got_ci, pins[pi].expected_cinfo,
            pins[pi].pin_kind, (u64)(uintptr_t)wl) == 0u) {
      return false;
    }
  }

  if (lk_ro_verify_env_pinned(
          (u64)(uintptr_t)env, (u64)(uintptr_t)pins, num_pins, (u64)(uintptr_t)wl) == 0u) {
    return false;
  }

  LkMutexLock lk(&g_env_cache_mtx);
  for (size_t i = 0; i < g_env_cache_len; i++) {
    if (g_env_cache[i].cmap == cmap && g_env_cache[i].local_root == k_local &&
        g_env_cache[i].iconsts == k_iconsts && g_env_cache[i].cache_opt == k_cache &&
        g_env_cache[i].tree == k_tree && g_env_cache[i].quot_init == qi) {
      if (num_pins > g_env_cache[i].verified_pins) g_env_cache[i].verified_pins = num_pins;
      return true;
    }
  }
  lean_inc(cmap);
  size_t slot = (g_env_cache_len < LK_ENV_CACHE_CAP) ? g_env_cache_len++ : g_env_cache_next;
  if (slot < g_env_cache_len && g_env_cache[slot].cmap != nullptr) {
    lean_dec(g_env_cache[slot].cmap);
  }
  g_env_cache[slot] = { cmap, k_local, k_iconsts, k_cache, k_tree, num_pins, qi };
  g_env_cache_next = (slot + 1u) % LK_ENV_CACHE_CAP;
  return true;
}

static bool lk_jit_wp_get_or_compile(
    const uint8_t* prog_bytes, size_t prog_len, LkTlsBuffers& tls,
    void** out_code_map, uint64_t* out_eff_out_len, uint64_t* out_eff_max_depth,
    LkMmapGuard& transient_guard) {
  uint64_t h = lk_fnv1a64(prog_bytes, prog_len);
  {
    LkMutexLock lk(&g_jit_cache_mtx);
    for (size_t i = 0; i < g_jit_cache_len; i++) {
      if (g_jit_cache[i].prog_hash == h && g_jit_cache[i].prog_len == prog_len &&
          (prog_len == 0u || memcmp(g_jit_cache[i].prog_bytes, prog_bytes, prog_len) == 0)) {
        *out_code_map = g_jit_cache[i].code_map;
        *out_eff_out_len = g_jit_cache[i].eff_out_len;
        *out_eff_max_depth = g_jit_cache[i].eff_max_depth;
        __atomic_fetch_add(&g_lk_wp_jit_cache_hit_cnt, 1ULL, __ATOMIC_RELAXED);
        return true;
      }
    }
  }

  u64 work_words = ((u64)prog_len >> 3ULL) + 16ULL;
  if (work_words < 256ULL) work_words = 256ULL;
  u64 code_cap = (u64)prog_len * 16ULL;
  if (code_cap < 4096ULL) code_cap = 4096ULL;
  if (code_cap >= (1ULL << 30)) code_cap = (1ULL << 30) - 1ULL;
  if (!tls.jit_work_buf.resize((size_t)work_words) || !tls.jit_code_buf.resize((size_t)code_cap)) {
    return false;
  }

  u64 st = 4ULL;
  for (int attempt = 0; attempt < 3; attempt++) {
    st = LK_JIT_WP_EMIT(
        (u64)(uintptr_t)prog_bytes, (u64)prog_len,
        (u64)(uintptr_t)tls.jit_code_buf.data(), code_cap,
        (u64)(uintptr_t)tls.jit_work_buf.data(), work_words * 8ULL);
    if (st == 2ULL) {
      u64 needed = tls.jit_work_buf.data()[0];
      if (needed == 0ULL || needed >= (1ULL << 30) || !tls.jit_code_buf.resize((size_t)needed)) {
        return false;
      }
      code_cap = needed;
      continue;
    }
    if (st == 3ULL) {
      u64 next_w = work_words * 2ULL;
      u64 min_w = ((u64)prog_len >> 3ULL) + 16ULL;
      if (next_w < min_w) next_w = min_w;
      if (next_w > (1ULL << 26) || !tls.jit_work_buf.resize((size_t)next_w)) return false;
      work_words = next_w;
      continue;
    }
    break;
  }
  if (st != 0ULL) return false;

  u64 total_bytes = tls.jit_work_buf.data()[0];
  u64 eff_out_len = tls.jit_work_buf.data()[1];
  u64 eff_max_depth = tls.jit_work_buf.data()[2];
  u64 valid_hdr = tls.jit_work_buf.data()[3];
  if (valid_hdr != 1ULL || total_bytes == 0ULL || total_bytes > code_cap ||
      total_bytes >= (1ULL << 30) || eff_out_len > LK_LQB0_MAX_BUF_LEN ||
      eff_max_depth > LK_LQB0_MAX_DEPTH) {
    return false;
  }

  long ps = sysconf(_SC_PAGESIZE);
  size_t page_sz = (ps > 0) ? (size_t)ps : 4096u;
  size_t map_len = ((size_t)total_bytes + page_sz - 1u) & ~(page_sz - 1u);
  void* mem = mmap(nullptr, map_len, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mem == MAP_FAILED) return false;
  memcpy(mem, tls.jit_code_buf.data(), (size_t)total_bytes);
  if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
    munmap(mem, map_len);
    return false;
  }
#if defined(__aarch64__)
  __builtin___clear_cache((char*)mem, (char*)mem + total_bytes);
#endif

  LkMutexLock lk(&g_jit_cache_mtx);
  for (size_t i = 0; i < g_jit_cache_len; i++) {
    if (g_jit_cache[i].prog_hash == h && g_jit_cache[i].prog_len == prog_len &&
        (prog_len == 0u || memcmp(g_jit_cache[i].prog_bytes, prog_bytes, prog_len) == 0)) {
      munmap(mem, map_len);
      *out_code_map = g_jit_cache[i].code_map;
      *out_eff_out_len = g_jit_cache[i].eff_out_len;
      *out_eff_max_depth = g_jit_cache[i].eff_max_depth;
      return true;
    }
  }
  if (g_jit_cache_len < LK_JIT_CACHE_CAP) {
    uint8_t* copy = (uint8_t*)malloc(prog_len > 0u ? prog_len : 1u);
    if (copy) {
      if (prog_len > 0u) memcpy(copy, prog_bytes, prog_len);
      g_jit_cache[g_jit_cache_len++] = {
          copy, prog_len, h, mem, map_len, total_bytes, eff_out_len, eff_max_depth
      };
      *out_code_map = mem;
      *out_eff_out_len = eff_out_len;
      *out_eff_max_depth = eff_max_depth;
      return true;
    }
  }
  transient_guard.ptr = mem;
  transient_guard.len = map_len;
  *out_code_map = mem;
  *out_eff_out_len = eff_out_len;
  *out_eff_max_depth = eff_max_depth;
  return true;
}

/* ---- C0MultiHeap Nat / Res.ok Builders & Verified ELF64 Mode-V Accel Callback ---- */

static uint64_t lk_fk_bytes_to_nat(void* rt, const uint8_t* buf, uint64_t len) {
  if (len <= 7ULL) {
    uint64_t val = 1ULL << (len * 8ULL);
    for (uint64_t j = 0; j < len; j++) {
      val |= ((uint64_t)buf[j]) << (j * 8ULL);
    }
    return lk_fk_nat_from_u64(rt, val);
  }
  uint64_t total = len + 1ULL;
  uint64_t nlimbs = (total + 7ULL) >> 3ULL;
  uint64_t* limbs = (uint64_t*)calloc((size_t)nlimbs, sizeof(uint64_t));
  if (!limbs) return 0ULL;
  if (len > 0ULL) memcpy(limbs, buf, (size_t)len);
  ((uint8_t*)limbs)[len] = 1u;
  uint64_t res = lk_fk_alloc_mpz_limbs(rt, limbs, nlimbs);
  free(limbs);
  return res;
}

static uint64_t lk_fk_strip_mdata_u64(uint64_t e) {
  while (lk_ro_is_ptr(e) != 0u && lk_ro_obj_tag(e) == LK_H_EXPR_MDATA) {
    e = lk_ro_ctor_get(e, 1u);
  }
  return e;
}

static uint64_t lk_fk_norm_nat_arg(void* rt, void* fresh_st, uint64_t raw_arg) {
  uint64_t fast = lk_fk_strip_mdata_u64(raw_arg);
  if (lk_ro_is_ptr(fast) != 0u) {
    u32 tg = lk_ro_obj_tag(fast);
    if (tg == LK_H_EXPR_LIT) {
      uint64_t lit = lk_ro_ctor_get(fast, 0u);
      if (lk_ro_is_ptr(lit) != 0u && lk_ro_obj_tag(lit) == LK_H_LIT_NAT) {
        lk_fk_inc(fast);
        return fast;
      }
    } else if (tg == LK_H_EXPR_CONST) {
      uint64_t nm = lk_ro_ctor_get(fast, 0u);
      uint64_t us = lk_ro_ctor_get(fast, 1u);
      if (us == LK_H_LIST_NIL &&
          lk_ro_name_eq(nm, (u64)(uintptr_t)g_nm_Nat_zero) != 0u) {
        return (u64)(uintptr_t)g_expr_lit_zero;
      }
    }
  }
  u32 err = 0u;
  uint64_t wh = lk_fk_whnf(fresh_st, raw_arg, nullptr, &err);
  if (wh == 0ULL || err != 0u || lk_ro_is_ptr(wh) == 0u) {
    if (wh != 0ULL) lk_fk_dec(rt, wh);
    return 0ULL;
  }
  u32 wtag = lk_ro_obj_tag(wh);
  if (wtag == LK_H_EXPR_CONST) {
    uint64_t nm = lk_ro_ctor_get(wh, 0u);
    uint64_t us = lk_ro_ctor_get(wh, 1u);
    if (us == LK_H_LIST_NIL &&
        lk_ro_name_eq(nm, (u64)(uintptr_t)g_nm_Nat_zero) != 0u) {
      lk_fk_dec(rt, wh);
      return (u64)(uintptr_t)g_expr_lit_zero;
    }
  } else if (wtag == LK_H_EXPR_LIT) {
    uint64_t lit = lk_ro_ctor_get(wh, 0u);
    if (lk_ro_is_ptr(lit) != 0u && lk_ro_obj_tag(lit) == LK_H_LIT_NAT) {
      return wh;
    }
  }
  lk_fk_dec(rt, wh);
  return 0ULL;
}

struct LkFkAccelCtx {
  lean_object* upstream_env;
  LkFkEnvBuf* lk_env;
  LkTlsBuffers* tls;
};

#include "lk_phoas_jit_hook.hpp"

/* Heavy Mode-V + CoreVM body executed on a dedicated persistent helper thread with an
 * explicit 8 MB OS stack (isolated from Layer 1b's `indBudget := 2048` caller stack). */
static uint64_t lk_fk_mode_v_accel_worker_body(
    void* rt, uint64_t e, LkFkAccelCtx* actx, LkTlsBuffers& tls,
    uint8_t kind, uint64_t fn_e, const uint64_t raw_args[5], uint64_t proof_arg) {
  if (kind == 2u) return lk_fk_qbe3wp_worker(rt, actx, raw_args, proof_arg);
  bool is_wp = (kind == 1u);
  lean_object* env = actx->upstream_env;

  if (!tls.wl_pairs.data() || tls.wl_pairs.size() < 128u) return 0ULL;
  LkHookWorklist wl;
  wl.pairs = tls.wl_pairs.data();
  wl.cap_pairs = tls.wl_pairs.size() / 2u;
  wl.max_steps = 1000000ULL;

  const LkPinEntry* pins = is_wp ? g_wp_cfg.pins : g_cfg.pins;
  u64 num_pins = is_wp ? g_wp_cfg.num_pins : g_cfg.num_pins;
  if (!lk_verify_pins_cached(env, actx->lk_env, pins, num_pins, &wl)) {
    __atomic_fetch_add(is_wp ? &g_lk_wp_jit_reject_cnt : &g_lk_hook_reject_cnt,
                       1ULL, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
    return 0ULL;
  }

  /* Fresh empty-lctx verified ELF64 LkTcState (immune to any contradictory caller lctx!). */
  LkFkTcStateBuf fresh_st;
  memset(&fresh_st, 0, sizeof(fresh_st));
  if (lk_fk_tc_state_init(&fresh_st, rt, actx->lk_env) == 0u) return 0ULL;

  uint64_t norm_args[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
  bool norm_ok = true;
  for (int i = 0; i < 4; i++) {
    norm_args[i] = lk_fk_norm_nat_arg(rt, &fresh_st, raw_args[i]);
    if (norm_args[i] == 0ULL) {
      norm_ok = false;
      break;
    }
  }
  if (!norm_ok) {
    for (int i = 0; i < 4; i++) {
      if (norm_args[i] != 0ULL) lk_fk_dec(rt, norm_args[i]);
    }
    lk_fk_tc_state_destroy(&fresh_st);
    __atomic_fetch_add(is_wp ? &g_lk_wp_jit_reject_cnt : &g_lk_hook_reject_cnt,
                       1ULL, __ATOMIC_RELAXED);
    return 0ULL;
  }

  /* Build normalized application in rt for read-only lk_wp_hook.o verification. */
  lk_fk_inc(fn_e);
  lk_fk_inc(norm_args[0]);
  uint64_t app = lk_expr_mk_app(rt, fn_e, norm_args[0]);
  if (app != 0ULL) { lk_fk_inc(norm_args[1]); app = lk_expr_mk_app(rt, app, norm_args[1]); }
  if (app != 0ULL) { lk_fk_inc(norm_args[2]); app = lk_expr_mk_app(rt, app, norm_args[2]); }
  if (app != 0ULL) { lk_fk_inc(norm_args[3]); app = lk_expr_mk_app(rt, app, norm_args[3]); }
  if (app != 0ULL && is_wp) { lk_fk_inc(proof_arg); app = lk_expr_mk_app(rt, app, proof_arg); }
  if (app == 0ULL) {
    for (int i = 0; i < 4; i++) lk_fk_dec(rt, norm_args[i]);
    lk_fk_tc_state_destroy(&fresh_st);
    return 0ULL;
  }
  (void)e;

  uint64_t result_expr = 0ULL;

  if (!is_wp) {
    /* Stage T1 CoreVM path via verified ELF64 lk_wp_hook.o. */
    LkLqb0Scratch sc;
    memset(&sc, 0, sizeof(sc));
    u32 trig_err = lk_ro_recognize_trigger(app, g_cfg.run_safe_lqb0_name, (u64)(uintptr_t)&sc.trig);
    u64 prog_len = 0ULL, in_len = 0ULL;
    if (trig_err == LK_HOOK_ERR_OK &&
        lk_ro_sized_bytes_len(sc.trig.prog_nat, (u64)(uintptr_t)&prog_len) != 0u &&
        lk_ro_sized_bytes_len(sc.trig.inbuf_nat, (u64)(uintptr_t)&in_len) != 0u &&
        prog_len <= LK_LQB0_MAX_BUF_LEN && in_len <= LK_LQB0_MAX_BUF_LEN &&
        sc.trig.scr_len <= LK_LQB0_MAX_ARENA_LEN) {
      const u64 max_work_cap = LK_LQB0_MAX_ARENA_LEN + 1048576ULL;
      u64 prog_cap = (prog_len > 0ULL) ? prog_len : 1ULL;
      u64 in_cap = (in_len > 0ULL) ? in_len : 1ULL;
      u64 work_cap = in_len + sc.trig.scr_len + 65536ULL;
      if (work_cap < 4096ULL) work_cap = 4096ULL;
      if (work_cap > max_work_cap) work_cap = max_work_cap;
      if (tls.prog_buf.resize((size_t)prog_cap) && tls.in_buf.resize((size_t)in_cap) &&
          (tls.work_buf.size() >= (size_t)work_cap || tls.work_buf.resize((size_t)work_cap))) {
        if (tls.work_buf.size() > (size_t)work_cap) {
          work_cap = (u64)tls.work_buf.size();
          if (work_cap > max_work_cap) work_cap = max_work_cap;
        }
        LkHookOut out;
        memset(&out, 0, sizeof(out));
        u32 eval_ok = 0u;
        for (;;) {
          sc.prog_buf = tls.prog_buf.data(); sc.prog_cap = prog_cap; sc.prog_len = 0ULL;
          sc.in_buf = tls.in_buf.data(); sc.in_cap = in_cap; sc.in_len = 0ULL;
          sc.work_buf = tls.work_buf.data(); sc.work_cap = work_cap;
          sc.cfg_scr_len = 0ULL; sc.cfg_fuel = 0ULL; sc.cfg_work_len = 0ULL; sc.out_off = 0ULL;
          memset(&out, 0, sizeof(out));
          uint64_t t0 = lk_mono_ns();
          eval_ok = lk_hook_eval_ro((u64)(uintptr_t)env, app, (u64)(uintptr_t)&g_cfg,
                                    (u64)(uintptr_t)&wl, (u64)(uintptr_t)&sc, (u64)(uintptr_t)&out);
          uint64_t t1 = lk_mono_ns();
          if (t1 >= t0) __atomic_fetch_add(&g_lk_corevm_exec_ns, t1 - t0, __ATOMIC_RELAXED);
          if (eval_ok == 0u && out.err_code == LK_HOOK_ERR_BUF_OVERFLOW && work_cap < max_work_cap) {
            u64 nc = (work_cap <= max_work_cap / 2ULL) ? (work_cap * 2ULL) : max_work_cap;
            if (!tls.work_buf.resize((size_t)nc)) break;
            work_cap = nc;
            __atomic_fetch_add(&g_lk_buf_grow_cnt, 1ULL, __ATOMIC_RELAXED);
            continue;
          }
          break;
        }
        if (eval_ok == 1u && out.ok == 1u && out.err_code == LK_HOOK_ERR_OK &&
            sc.out_off <= work_cap && out.out_len <= work_cap - sc.out_off) {
          uint64_t rc_nat = lk_fk_nat_from_u64(rt, out.rc);
          uint64_t out_nat = lk_fk_bytes_to_nat(rt, tls.work_buf.data() + sc.out_off, out.out_len);
          if (rc_nat != 0ULL && out_nat != 0ULL) {
            result_expr = lk_cpp0_mk_res_ok_pair_expr(
                rt, (u64)(uintptr_t)g_expr_res_ok_prod_nat_nat,
                (u64)(uintptr_t)g_expr_prod_mk_nat_nat, rc_nat, out_nat);
          } else {
            if (rc_nat != 0ULL) lk_fk_dec(rt, rc_nat);
            if (out_nat != 0ULL) lk_fk_dec(rt, out_nat);
          }
        }
      }
    }
    if (result_expr != 0ULL) {
      __atomic_fetch_add(&g_lk_hook_hit_cnt, 1ULL, __ATOMIC_RELAXED);
    } else {
      __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    }
  } else {
    /* Stage T3 Mode-V Zero-SFI Native JIT path:
     *   1. Verified read-only lk_wp_hook.o lk_hook_prepare_wp_ro (trigger + std3 + EnvPinned).
     *   2. Verified ELF64 lk_fk_check + lk_fk_is_def_eq (empty lctx) verifying h : CallSafeWithin!
     *   3. Verified ELF64 jit_wp_emit.o -> W^X mmap/mprotect -> 5-arg native call! */
    bool ok = true;
    if (tls.pg_expr_stk.size() < 131072u && !tls.pg_expr_stk.resize(131072u)) ok = false;
    if (tls.pg_vis_buf.size() < 16384u && !tls.pg_vis_buf.resize(16384u)) ok = false;

    LkWpTrigger trig;
    memset(&trig, 0, sizeof(trig));
    if (ok) {
      LkProofGateScratch pg;
      memset(&pg, 0, sizeof(pg));
      pg.expr_stk = tls.pg_expr_stk.data();
      pg.expr_cap = (u64)tls.pg_expr_stk.size();
      pg.vis_buf = tls.pg_vis_buf.data();
      pg.vis_cap = (u64)tls.pg_vis_buf.size();
      pg.max_steps = 10000000ULL;
      pg.wl = wl;
      u32 prep_rc = lk_hook_prepare_wp_ro(
          (u64)(uintptr_t)env, app, (u64)(uintptr_t)&g_wp_cfg,
          (u64)(uintptr_t)&pg, (u64)(uintptr_t)&trig);
      if (prep_rc != LK_HOOK_ERR_OK || trig.kind != LK_TRIG_RUN_SAFE_LQB0_WP) {
        if (prep_rc == LK_HOOK_ERR_ENV_UNPINNED) {
          __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
        }
        ok = false;
      }
    }

    if (ok) {
      /* Build `CallSafeWithin prog inBuf scrLen fuel` in rt and verify h via OUR lk_fk_check! */
      uint64_t exp_ty = (u64)(uintptr_t)g_expr_call_safe_within;
      lk_fk_inc(exp_ty);
      for (int i = 0; i < 4 && exp_ty != 0ULL; i++) {
        lk_fk_inc(norm_args[i]);
        exp_ty = lk_expr_mk_app(rt, exp_ty, norm_args[i]);
      }
      if (exp_ty == 0ULL) {
        ok = false;
      } else {
        if (lk_std3_try_const_proof_fastpath(rt, actx->lk_env, proof_arg, exp_ty)) {
          /* Verified ~200 ns top-level const-proof fast path hit. */
        } else {
          u32 chk_err = 0u;
          uint64_t h_ty = lk_fk_check(&fresh_st, proof_arg, LK_H_LIST_NIL, 1u, nullptr, &chk_err);
          if (h_ty == 0ULL || chk_err != 0u) {
            if (h_ty != 0ULL) lk_fk_dec(rt, h_ty);
            ok = false;
          } else {
            u32 deq_err = 0u;
            u32 deq = lk_fk_is_def_eq(&fresh_st, h_ty, exp_ty, nullptr, &deq_err);
            lk_fk_dec(rt, h_ty);
            if (deq != 1u || deq_err != 0u) ok = false;
          }
        }
        lk_fk_dec(rt, exp_ty);
      }
    }

    u64 prog_len = 0ULL, in_len = 0ULL;
    if (ok) {
      if (lk_ro_sized_bytes_len(trig.prog_nat, (u64)(uintptr_t)&prog_len) == 0u ||
          lk_ro_sized_bytes_len(trig.inbuf_nat, (u64)(uintptr_t)&in_len) == 0u ||
          prog_len > LK_LQB0_MAX_BUF_LEN || in_len > LK_LQB0_MAX_BUF_LEN ||
          trig.scr_len > LK_LQB0_MAX_ARENA_LEN) {
        ok = false;
      }
    }
    if (ok) {
      u64 prog_cap = (prog_len > 0ULL) ? prog_len : 1ULL;
      u64 in_cap = (in_len > 0ULL) ? in_len : 1ULL;
      u64 gp = 0ULL, gi = 0ULL;
      if (!tls.prog_buf.resize((size_t)prog_cap) || !tls.in_buf.resize((size_t)in_cap) ||
          lk_ro_sized_bytes_copy(trig.prog_nat, (u64)(uintptr_t)tls.prog_buf.data(),
                                 prog_cap, (u64)(uintptr_t)&gp) == 0u ||
          lk_ro_sized_bytes_copy(trig.inbuf_nat, (u64)(uintptr_t)tls.in_buf.data(),
                                 in_cap, (u64)(uintptr_t)&gi) == 0u ||
          gp != prog_len || gi != in_len) {
        ok = false;
      }
    }

    if (ok) {
      void* code_map = nullptr;
      uint64_t eff_out_len = 0ULL, eff_max_depth = 0ULL;
      LkMmapGuard transient_guard;
      if (lk_jit_wp_get_or_compile(tls.prog_buf.data(), (size_t)prog_len, tls,
                                   &code_map, &eff_out_len, &eff_max_depth, transient_guard) &&
          eff_out_len <= LK_LQB0_MAX_ARENA_LEN - in_len &&
          trig.scr_len <= LK_LQB0_MAX_ARENA_LEN - in_len - eff_out_len) {
        u64 arena_len = in_len + eff_out_len + trig.scr_len;
        u64 frame_len = (eff_max_depth + 1ULL) * 2048ULL;
        if (tls.jit_arena_buf.resize((size_t)(arena_len > 0ULL ? arena_len : 1ULL)) &&
            tls.jit_frame_buf.resize((size_t)frame_len)) {
          using LkWpJitFn = uint64_t (*)(
              const uint8_t*, uint64_t, uint8_t*, uint64_t, uint8_t*);
          LkWpJitFn jit_fn = nullptr;
          memcpy(&jit_fn, &code_map, sizeof(jit_fn));
          uint64_t t0 = lk_mono_ns();
          uint64_t rc = jit_fn(tls.in_buf.data(), in_len, tls.jit_arena_buf.data(),
                               arena_len, tls.jit_frame_buf.data());
          uint64_t t1 = lk_mono_ns();
          if (t1 >= t0) __atomic_fetch_add(&g_lk_wp_jit_exec_ns, t1 - t0, __ATOMIC_RELAXED);
          uint64_t rc_nat = lk_fk_nat_from_u64(rt, rc);
          uint64_t out_nat = lk_fk_bytes_to_nat(
              rt, tls.jit_arena_buf.data() + in_len, eff_out_len);
          if (rc_nat != 0ULL && out_nat != 0ULL) {
            result_expr = lk_cpp0_mk_res_ok_pair_expr(
                rt, (u64)(uintptr_t)g_expr_res_ok_prod_nat_nat,
                (u64)(uintptr_t)g_expr_prod_mk_nat_nat, rc_nat, out_nat);
          } else {
            if (rc_nat != 0ULL) lk_fk_dec(rt, rc_nat);
            if (out_nat != 0ULL) lk_fk_dec(rt, out_nat);
          }
        }
      }
    }

    if (result_expr != 0ULL) {
      __atomic_fetch_add(&g_lk_wp_jit_hit_cnt, 1ULL, __ATOMIC_RELAXED);
    } else {
      __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    }
  }

  lk_fk_dec(rt, app);
  for (int i = 0; i < 4; i++) lk_fk_dec(rt, norm_args[i]);
  lk_fk_tc_state_destroy(&fresh_st);
  return result_expr;
}

/* Dedicated persistent 1-worker helper thread (8 MB OS stack) satisfying Layer 1b's
 * `indBudget := 2048` caller-stack contract (`CodeSpecOk host ro (Ψ ro) 2048 0`):
 * `lk_fk_mode_v_accel_cb` runs only the O(1) structural pre-filter + mutex/condvar handoff
 * on the LeanQbe caller stack (`< 512 B <= 2048 B`), while all Layer 3b `lk_fk_{whnf,check,is_def_eq}`,
 * `LkWpTrigger`/`LkLqb0Scratch` buffers, and native JIT calls execute on the isolated 8 MB worker stack. */
struct LkModeVWorker {
  pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
  pthread_cond_t req_cv = PTHREAD_COND_INITIALIZER;
  pthread_cond_t done_cv = PTHREAD_COND_INITIALIZER;
  pthread_t tid{};
  bool started = false;
  bool shutdown = false;
  bool has_req = false;
  bool done = false;
  void* req_rt = nullptr;
  uint64_t req_e = 0ULL;
  LkFkAccelCtx* req_actx = nullptr;
  uint8_t req_kind = 0u;
  uint64_t req_fn_e = 0ULL;
  uint64_t req_raw_args[5] = { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
  uint64_t req_proof_arg = 0ULL;
  uint64_t res = 0ULL;
  LkTlsBuffers worker_tls;

  static void* thread_main(void* arg) {
    LkModeVWorker* w = (LkModeVWorker*)arg;
    lean_initialize_thread();
    pthread_mutex_lock(&w->mtx);
    for (;;) {
      while (!w->has_req && !w->shutdown) {
        pthread_cond_wait(&w->req_cv, &w->mtx);
      }
      if (w->shutdown && !w->has_req) break;
      w->res = lk_fk_mode_v_accel_worker_body(
          w->req_rt, w->req_e, w->req_actx, w->worker_tls,
          w->req_kind, w->req_fn_e, w->req_raw_args, w->req_proof_arg);
      w->has_req = false;
      w->done = true;
      pthread_cond_signal(&w->done_cv);
    }
    pthread_mutex_unlock(&w->mtx);
    lean_finalize_thread();
    return nullptr;
  }

  bool ensure_started() noexcept {
    if (started) return true;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) return false;
    (void)pthread_attr_setstacksize(&attr, 8u * 1024u * 1024u);
    int rc = pthread_create(&tid, &attr, &LkModeVWorker::thread_main, this);
    pthread_attr_destroy(&attr);
    if (rc != 0) return false;
    started = true;
    return true;
  }

  ~LkModeVWorker() noexcept {
    pthread_mutex_lock(&mtx);
    if (started) {
      shutdown = true;
      pthread_cond_signal(&req_cv);
      pthread_mutex_unlock(&mtx);
      pthread_join(tid, nullptr);
      started = false;
    } else {
      pthread_mutex_unlock(&mtx);
    }
  }
};

static LkModeVWorker g_mode_v_worker;

[[gnu::noinline]] static uint64_t lk_fk_mode_v_dispatch_to_worker(
    void* rt, uint64_t e, LkFkAccelCtx* actx, uint8_t kind, uint64_t fn_e,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t proof_arg) {
  auto& w = g_mode_v_worker;
  pthread_mutex_lock(&w.mtx);
  if (!w.ensure_started()) { pthread_mutex_unlock(&w.mtx); return 0ULL; }
  w.req_rt = rt; w.req_e = e; w.req_actx = actx; w.req_kind = kind; w.req_fn_e = fn_e;
  w.req_raw_args[0] = a0; w.req_raw_args[1] = a1; w.req_raw_args[2] = a2;
  w.req_raw_args[3] = a3; w.req_raw_args[4] = a4; w.req_proof_arg = proof_arg;
  w.res = 0ULL; w.done = false; w.has_req = true;
  pthread_cond_signal(&w.req_cv);
  while (!w.done) pthread_cond_wait(&w.done_cv, &w.mtx);
  uint64_t out = w.res;
  w.done = false;
  pthread_mutex_unlock(&w.mtx);
  return out;
}

static uint64_t lk_fk_mode_v_accel_cb(void* rt, void* wctx, uint64_t e, void* cb_ctx_raw) {
  (void)wctx;
  if (__atomic_load_n(&g_qbe3wp_active, __ATOMIC_ACQUIRE) != 0u ||
      !rt || !cb_ctx_raw || !lk_ro_is_ptr(e)) return 0ULL;
  LkFkAccelCtx* actx = (LkFkAccelCtx*)cb_ctx_raw;
  if (!actx->upstream_env || !actx->lk_env || !actx->tls) return 0ULL;

  uint64_t e4 = lk_fk_strip_mdata_u64(e);
  if (!lk_ro_is_ptr(e4) || lk_ro_obj_tag(e4) != LK_H_EXPR_APP) return 0ULL;
  uint64_t e3 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(e4, 0u));
  if (!lk_ro_is_ptr(e3) || lk_ro_obj_tag(e3) != LK_H_EXPR_APP) return 0ULL;
  uint64_t e2 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(e3, 0u));
  if (!lk_ro_is_ptr(e2) || lk_ro_obj_tag(e2) != LK_H_EXPR_APP) return 0ULL;
  uint64_t e1 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(e2, 0u));
  if (!lk_ro_is_ptr(e1) || lk_ro_obj_tag(e1) != LK_H_EXPR_APP) return 0ULL;
  uint64_t head4 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(e1, 0u));
  if (!lk_ro_is_ptr(head4)) return 0ULL;

  u32 h4_tag = lk_ro_obj_tag(head4);
  if (h4_tag == LK_H_EXPR_CONST) {
    if (lk_ro_ctor_get(head4, 1u) != LK_H_LIST_NIL ||
        !lk_ro_name_eq(lk_ro_ctor_get(head4, 0u), g_cfg.run_safe_lqb0_name) ||
        !lk_ro_expr_is_ground(e)) return 0ULL;
    return lk_fk_mode_v_dispatch_to_worker(rt, e, actx, 0u, head4,
        lk_ro_ctor_get(e1, 1u), lk_ro_ctor_get(e2, 1u),
        lk_ro_ctor_get(e3, 1u), lk_ro_ctor_get(e4, 1u), 0ULL, 0ULL);
  }
  if (h4_tag == LK_H_EXPR_APP) {
    uint64_t fn5 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(head4, 0u));
    if (!lk_ro_is_ptr(fn5)) return 0ULL;
    u32 f5_tag = lk_ro_obj_tag(fn5);
    uint64_t proof_arg = lk_ro_ctor_get(e4, 1u);
    if (f5_tag == LK_H_EXPR_CONST) {
      if (lk_ro_ctor_get(fn5, 1u) != LK_H_LIST_NIL ||
          !lk_ro_name_eq(lk_ro_ctor_get(fn5, 0u), g_wp_cfg.rsl_wp_name) ||
          !lk_ro_expr_is_ground(e) || !lk_ro_expr_is_ground(proof_arg)) return 0ULL;
      return lk_fk_mode_v_dispatch_to_worker(rt, e, actx, 1u, fn5,
          lk_ro_ctor_get(head4, 1u), lk_ro_ctor_get(e1, 1u),
          lk_ro_ctor_get(e2, 1u), lk_ro_ctor_get(e3, 1u), 0ULL, proof_arg);
    }
    if (f5_tag == LK_H_EXPR_APP && g_nm_evalQbe3Wp) {
      uint64_t fn6 = lk_fk_strip_mdata_u64(lk_ro_ctor_get(fn5, 0u));
      if (!lk_ro_is_ptr(fn6) || lk_ro_obj_tag(fn6) != LK_H_EXPR_CONST ||
          lk_ro_ctor_get(fn6, 1u) != LK_H_LIST_NIL ||
          !lk_ro_name_eq(lk_ro_ctor_get(fn6, 0u), (u64)(uintptr_t)g_nm_evalQbe3Wp) ||
          !lk_ro_expr_is_ground(e) || !lk_ro_expr_is_ground(proof_arg)) return 0ULL;
      return lk_fk_mode_v_dispatch_to_worker(rt, e, actx, 2u, fn6,
          lk_ro_ctor_get(fn5, 1u), lk_ro_ctor_get(head4, 1u), lk_ro_ctor_get(e1, 1u),
          lk_ro_ctor_get(e2, 1u), lk_ro_ctor_get(e3, 1u), proof_arg);
    }
  }
  return 0ULL;
}

/* ---- C0MultiHeap -> Lean Persistent Object Deep Exporter (for full-swap & env lookup) ---- */

struct LkPtrMapEntry {
  uint64_t key;
  lean_object* val;
};

/* Non-owning DAG memo map (S1): keeps newly allocated Lean objects at `m_rc == 1` (exclusive)
 * throughout child population while still preserving full DAG sharing via `lean_inc(hit)`. */
struct LkPtrMap {
  LkPtrMapEntry* entries = nullptr;
  size_t cap = 0u;
  size_t len = 0u;
  ~LkPtrMap() noexcept {
    free(entries);
  }
  LkPtrMap() noexcept = default;
  LkPtrMap(const LkPtrMap&) = delete;
  LkPtrMap& operator=(const LkPtrMap&) = delete;

  static inline size_t hash_key(uint64_t k) noexcept {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    return (size_t)k;
  }

  lean_object* find(uint64_t key) const noexcept {
    if (!entries || cap == 0u) return nullptr;
    size_t mask = cap - 1u;
    size_t idx = hash_key(key) & mask;
    while (entries[idx].key != 0ULL) {
      if (entries[idx].key == key) return entries[idx].val;
      idx = (idx + 1u) & mask;
    }
    return nullptr;
  }

  void insert(uint64_t key, lean_object* val) {
    if (cap == 0u || (len + 1u) * 2u > cap) {
      size_t ncap = (cap == 0u) ? 64u : (cap * 2u);
      LkPtrMapEntry* ne = (LkPtrMapEntry*)calloc(ncap, sizeof(LkPtrMapEntry));
      if (!ne) abort();
      size_t nmask = ncap - 1u;
      for (size_t i = 0; i < cap; i++) {
        if (entries[i].key != 0ULL) {
          size_t idx = hash_key(entries[i].key) & nmask;
          while (ne[idx].key != 0ULL) idx = (idx + 1u) & nmask;
          ne[idx] = entries[i];
        }
      }
      free(entries);
      entries = ne;
      cap = ncap;
    }
    size_t mask = cap - 1u;
    size_t idx = hash_key(key) & mask;
    while (entries[idx].key != 0ULL) {
      if (entries[idx].key == key) return;
      idx = (idx + 1u) & mask;
    }
    entries[idx].key = key;
    entries[idx].val = val;
    len++;
  }
};

struct LkExportFrame {
  uint64_t src;
  lean_object* dst;
  size_t next_child;
  size_t total_children;
  bool is_array;
};

/* Iterative (bounded-stack-free) C0MultiHeap -> Lean object exporter preserving DAG sharing
 * and signed MPZ values (handles `mp_size < 0` via `__gmpz_neg`). */
static lean_object* lk_c0_to_lean_iter(uint64_t root_o, LkPtrMap& memo) {
  if (root_o == 0ULL || (root_o & 1ULL) != 0ULL) return (lean_object*)(uintptr_t)root_o;
  lean_object* root_raw = (lean_object*)(uintptr_t)root_o;
  if (lean_is_persistent(root_raw)) return root_raw;
  if (lean_object* hit = memo.find(root_o)) {
    lean_inc(hit);
    return hit;
  }

  LkHeapBuf<LkExportFrame> stk;
  size_t sp = 0u;
  auto push_frame = [&](const LkExportFrame& fr) {
    if (sp >= stk.size()) {
      size_t ncap = (stk.size() == 0u) ? 64u : (stk.size() * 2u);
      if (!stk.resize(ncap)) abort();
    }
    stk.data()[sp++] = fr;
  };

  auto alloc_shell_or_leaf = [&](uint64_t o, bool& needs_children) -> lean_object* {
    needs_children = false;
    if (o == 0ULL || (o & 1ULL) != 0ULL) return (lean_object*)(uintptr_t)o;
    lean_object* raw = (lean_object*)(uintptr_t)o;
    if (lean_is_persistent(raw)) return raw;
    if (lean_object* hit = memo.find(o)) {
      lean_inc(hit);
      return hit;
    }
    unsigned tag = lean_obj_tag(raw);
    lean_object* dst = nullptr;
    if (tag <= 243u) {
      unsigned num_objs = lean_ctor_num_objs(raw);
      uint16_t cs_sz = raw->m_cs_sz;
      size_t base = 8u + (size_t)num_objs * 8u;
      if (cs_sz < base || (size_t)(cs_sz - base) > 1023u) {
        fprintf(stderr, "LK_FK_ERROR: malformed ctor cs_sz=%u base=%zu\n",
                (unsigned)cs_sz, base);
        abort();
      }
      size_t sc_sz = (size_t)(cs_sz - base);
      dst = lean_alloc_ctor(tag, num_objs, (unsigned)sc_sz);
      if (sc_sz > 0u) {
        memcpy((uint8_t*)dst + base, (const uint8_t*)raw + base, sc_sz);
      }
      for (unsigned i = 0; i < num_objs; i++) lean_ctor_set(dst, i, lean_box(0));
      memo.insert(o, dst);
      if (num_objs > 0u) {
        needs_children = true;
        push_frame({ o, dst, 0u, (size_t)num_objs, false });
      }
      return dst;
    } else if (tag == LeanArray) {
      size_t sz = lean_array_size(raw);
      dst = lean_alloc_array(sz, sz);
      lean_object** arr_data = lean_array_cptr(dst);
      for (size_t i = 0; i < sz; i++) arr_data[i] = lean_box(0);
      memo.insert(o, dst);
      if (sz > 0u) {
        needs_children = true;
        push_frame({ o, dst, 0u, sz, true });
      }
      return dst;
    } else if (tag == LeanScalarArray) {
      unsigned esz = raw->m_other & 0x7Fu;
      size_t sz = lean_sarray_size(raw);
      dst = lean_alloc_sarray(esz, sz, sz);
      if (sz > 0u && esz > 0u) {
        memcpy((uint8_t*)dst + 24u, (const uint8_t*)raw + 24u, (size_t)esz * sz);
      }
      memo.insert(o, dst);
      return dst;
    } else if (tag == LeanString) {
      size_t sz = lean_string_size(raw);
      dst = lean_mk_string_from_bytes((const char*)raw + 32u, sz > 0u ? sz - 1u : 0u);
      memo.insert(o, dst);
      return dst;
    } else if (tag == LeanMPZ) {
      const LkRawMpz* sm = (const LkRawMpz*)((const uint8_t*)raw + 8u);
      if (sm->_mp_size == 0) {
        dst = lean_box(0);
      } else {
        bool neg = (sm->_mp_size < 0);
        size_t nlimbs = neg ? (size_t)(-(int64_t)sm->_mp_size) : (size_t)sm->_mp_size;
        LkMpzGuard mg;
        __gmpz_import(&mg.z, nlimbs, -1, sizeof(uint64_t), 0, 0u, sm->_mp_d);
        if (neg) __gmpz_neg(&mg.z, &mg.z);
        dst = lean_alloc_mpz(&mg.z);
      }
      memo.insert(o, dst);
      return dst;
    } else {
      fprintf(stderr, "LK_FK_ERROR: unsupported C0 object tag %u in c0_to_lean\n", tag);
      abort();
    }
  };

  bool pushed = false;
  lean_object* root_dst = alloc_shell_or_leaf(root_o, pushed);
  while (sp > 0u) {
    LkExportFrame& top = stk.data()[sp - 1u];
    if (top.next_child >= top.total_children) {
      sp--;
      continue;
    }
    size_t idx = top.next_child++;
    lean_object* src_raw = (lean_object*)(uintptr_t)top.src;
    uint64_t ch_src = top.is_array
        ? (uint64_t)(uintptr_t)lean_array_get_core(src_raw, idx)
        : (uint64_t)(uintptr_t)lean_ctor_get(src_raw, (unsigned)idx);
    lean_object* parent_dst = top.dst;
    bool is_arr = top.is_array;
    bool child_pushed = false;
    lean_object* ch_dst = alloc_shell_or_leaf(ch_src, child_pushed);
    if (is_arr) {
      lean_array_cptr(parent_dst)[idx] = ch_dst;
    } else {
      lean_ctor_set(parent_dst, (unsigned)idx, ch_dst);
    }
  }
  return root_dst;
}

static lean_object* lk_c0_to_lean_persistent(uint64_t o) {
  if (o == 0ULL || (o & 1ULL) != 0ULL) return (lean_object*)(uintptr_t)o;
  lean_object* raw = (lean_object*)(uintptr_t)o;
  if (lean_is_persistent(raw)) return raw;
  LkPtrMap memo;
  lean_object* root = lk_c0_to_lean_iter(o, memo);
  lean_mark_persistent(root);
  return root;
}

/* Non-persistent temporary Lean object exporter (owned by caller / LkObjRet, zero permanent leak). */
static lean_object* lk_c0_to_lean_temp(uint64_t o) {
  if (o == 0ULL || (o & 1ULL) != 0ULL) return (lean_object*)(uintptr_t)o;
  lean_object* raw = (lean_object*)(uintptr_t)o;
  if (lean_is_persistent(raw)) return raw;
  LkPtrMap memo;
  return lk_c0_to_lean_iter(o, memo);
}

/* ---- Strict Structural ConstantInfo Comparator (full-shadow & !do_check overwrite diff) ---- */

static bool lk_cmp_name_list(uint64_t a, uint64_t b) {
  while ((a & 1ULL) == 0ULL && (b & 1ULL) == 0ULL) {
    if (lk_name_eq(nullptr, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 1u) return false;
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL);
}

static bool lk_cmp_reducibility_hints(uint64_t a, uint64_t b) {
  if (a == b) return true;
  bool sa = (a & 1ULL) != 0ULL;
  bool sb = (b & 1ULL) != 0ULL;
  if (sa || sb) return false;
  if (lk_obj_tag(a) != lk_obj_tag(b)) return false;
  /* ReducibilityHints.regular (tag 2, 0 objs, 4-byte uint32 height at +8). */
  if (lk_obj_tag(a) == 2u) {
    uint32_t ha = *(const uint32_t*)((const uint8_t*)(uintptr_t)a + 8u);
    uint32_t hb = *(const uint32_t*)((const uint8_t*)(uintptr_t)b + 8u);
    return ha == hb;
  }
  return true;
}

static bool lk_cmp_cinfo_exact(void* rt, uint64_t ours, uint64_t up, bool log_diff = true) {
  if (ours == 0ULL || up == 0ULL) return false;
  u32 k = lk_cinfo_kind(ours);
  if (k != lk_cinfo_kind(up)) {
    if (log_diff) {
      fprintf(stderr, "CMP_DIFF kind %u vs %u\n", (unsigned)k, (unsigned)lk_cinfo_kind(up));
    }
    return false;
  }
  uint64_t ov = lk_cinfo_val(ours);
  uint64_t uv = lk_cinfo_val(up);
  uint64_t onm = lk_ctor_get(lk_ctor_get(ov, 0u), 0u);
  uint64_t unm = lk_ctor_get(lk_ctor_get(uv, 0u), 0u);
  if (lk_name_eq(nullptr, onm, unm) != 1u) {
    if (log_diff) fprintf(stderr, "CMP_DIFF cinfo_name kind=%u\n", (unsigned)k);
    return false;
  }
  if (!lk_cmp_name_list(lk_cinfo_lparams(ours), lk_cinfo_lparams(up))) {
    if (log_diff) fprintf(stderr, "CMP_DIFF lparams kind=%u\n", (unsigned)k);
    return false;
  }
  bool ty_ok = (lk_fk_expr_equal(rt, lk_cinfo_type(ours), lk_cinfo_type(up)) == 1u);
  if (!ty_ok) {
    if (log_diff) {
      u32 eqv = lk_fk_expr_eqv(rt, lk_cinfo_type(ours), lk_cinfo_type(up));
      fprintf(stderr, "CMP_DIFF type kind=%u eqv=%u\n", (unsigned)k, (unsigned)eqv);
      if (lk_is_debug()) {
        lean_object* o1 = lk_c0_to_lean_persistent(lk_cinfo_type(ours));
        lean_object* o2 = lk_c0_to_lean_persistent(lk_cinfo_type(up));
        lean_inc(o1); lean_inc(o2);
        LkObjRet s1(l_Lean_Expr_dbgToString___boxed(o1));
        LkObjRet s2(l_Lean_Expr_dbgToString___boxed(o2));
        fprintf(stderr, "  OURS: %s\n  UP:   %s\n", lean_string_cstr(s1.m_obj), lean_string_cstr(s2.m_obj));
      }
    }
    return false;
  }
  if (k == 0u) {
    return lk_ax_val_is_unsafe(ov) == lk_ax_val_is_unsafe(uv);
  } else if (k == 1u) {
    return lk_defn_val_safety(ov) == lk_defn_val_safety(uv) &&
           lk_fk_expr_equal(rt, lk_defn_val_value(ov), lk_defn_val_value(uv)) == 1u &&
           lk_cmp_reducibility_hints(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u)) &&
           lk_cmp_name_list(lk_ctor_get(ov, 3u), lk_ctor_get(uv, 3u));
  } else if (k == 2u) {
    return lk_fk_expr_equal(rt, lk_thm_val_value(ov), lk_thm_val_value(uv)) == 1u &&
           lk_cmp_name_list(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u));
  } else if (k == 3u) {
    uint8_t o_uns = *(const uint8_t*)((const uint8_t*)(uintptr_t)ov + 32u);
    uint8_t u_uns = *(const uint8_t*)((const uint8_t*)(uintptr_t)uv + 32u);
    return o_uns == u_uns &&
           lk_fk_expr_equal(rt, lk_opaque_val_value(ov), lk_opaque_val_value(uv)) == 1u &&
           lk_cmp_name_list(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u));
  } else if (k == 4u) {
    return lk_quot_val_kind(ov) == lk_quot_val_kind(uv);
  } else if (k == 5u) {
    return lk_unbox(lk_induct_val_nparams(ov)) == lk_unbox(lk_induct_val_nparams(uv)) &&
           lk_unbox(lk_induct_val_nindices(ov)) == lk_unbox(lk_induct_val_nindices(uv)) &&
           lk_unbox(lk_induct_val_nnested(ov)) == lk_unbox(lk_induct_val_nnested(uv)) &&
           lk_induct_val_is_rec(ov) == lk_induct_val_is_rec(uv) &&
           lk_induct_val_is_unsafe(ov) == lk_induct_val_is_unsafe(uv) &&
           lk_induct_val_is_impredicative(ov) == lk_induct_val_is_impredicative(uv) &&
           lk_induct_val_is_k(ov) == lk_induct_val_is_k(uv) &&
           lk_induct_val_has_projections(ov) == lk_induct_val_has_projections(uv) &&
           lk_induct_val_has_eta(ov) == lk_induct_val_has_eta(uv) &&
           lk_induct_val_has_large_elim(ov) == lk_induct_val_has_large_elim(uv) &&
           lk_cmp_name_list(lk_induct_val_all(ov), lk_induct_val_all(uv)) &&
           lk_cmp_name_list(lk_induct_val_ctors(ov), lk_induct_val_ctors(uv));
  } else if (k == 6u) {
    return lk_name_eq(nullptr, lk_ctor_val_induct(ov), lk_ctor_val_induct(uv)) == 1u &&
           lk_unbox(lk_ctor_val_cidx(ov)) == lk_unbox(lk_ctor_val_cidx(uv)) &&
           lk_unbox(lk_ctor_val_nparams(ov)) == lk_unbox(lk_ctor_val_nparams(uv)) &&
           lk_unbox(lk_ctor_val_nfields(ov)) == lk_unbox(lk_ctor_val_nfields(uv)) &&
           lk_ctor_val_is_unsafe(ov) == lk_ctor_val_is_unsafe(uv);
  } else if (k == 7u) {
    if (lk_unbox(lk_rec_val_nparams(ov)) != lk_unbox(lk_rec_val_nparams(uv)) ||
        lk_unbox(lk_rec_val_nindices(ov)) != lk_unbox(lk_rec_val_nindices(uv)) ||
        lk_unbox(lk_rec_val_nmotives(ov)) != lk_unbox(lk_rec_val_nmotives(uv)) ||
        lk_unbox(lk_rec_val_nminors(ov)) != lk_unbox(lk_rec_val_nminors(uv)) ||
        lk_rec_val_k(ov) != lk_rec_val_k(uv) ||
        lk_rec_val_is_unsafe(ov) != lk_rec_val_is_unsafe(uv) ||
        !lk_cmp_name_list(lk_rec_val_all(ov), lk_rec_val_all(uv))) {
      if (log_diff) {
        fprintf(stderr, "CMP_DIFF rec hdr k=%u/%u\n",
                (unsigned)lk_rec_val_k(ov), (unsigned)lk_rec_val_k(uv));
      }
      return false;
    }
    uint64_t r1 = lk_rec_val_rules(ov), r2 = lk_rec_val_rules(uv);
    while ((r1 & 1ULL) == 0ULL && (r2 & 1ULL) == 0ULL) {
      uint64_t x1 = lk_ctor_get(r1, 0u), x2 = lk_ctor_get(r2, 0u);
      if (lk_name_eq(nullptr, lk_rec_rule_ctor(x1), lk_rec_rule_ctor(x2)) != 1u ||
          lk_unbox(lk_rec_rule_nfields(x1)) != lk_unbox(lk_rec_rule_nfields(x2)) ||
          lk_fk_expr_equal(rt, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2)) != 1u) {
        if (log_diff) {
          u32 eqv = lk_fk_expr_eqv(rt, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2));
          fprintf(stderr, "CMP_DIFF rec rule rhs eqv=%u\n", (unsigned)eqv);
        }
        return false;
      }
      r1 = lk_ctor_get(r1, 1u);
      r2 = lk_ctor_get(r2, 1u);
    }
    return ((r1 & 1ULL) != 0ULL && (r2 & 1ULL) != 0ULL);
  }
  return false;
}

#ifdef LK_MODE_FULL_SHADOW
static uint64_t lk_phm_count_node(lean_object* node) {
  if (!node || lean_is_scalar(node)) return 0ULL;
  unsigned tag = lean_obj_tag(node);
  if (tag == 1u /* PersistentHashMap.Node.collision */) {
    return (uint64_t)lean_array_size(lean_ctor_get(node, 0u));
  }
  if (tag != 0u /* PersistentHashMap.Node.entries */) return 0ULL;
  lean_object* arr = lean_ctor_get(node, 0u);
  size_t n = lean_array_size(arr);
  uint64_t cnt = 0ULL;
  for (size_t i = 0; i < n; i++) {
    lean_object* e = lean_array_get_core(arr, i);
    if (lean_is_scalar(e)) continue; /* Entry.null = box(2) */
    unsigned et = lean_obj_tag(e);
    if (et == 0u /* Entry.entry */) {
      cnt += 1ULL;
    } else if (et == 1u /* Entry.ref */) {
      cnt += lk_phm_count_node(lean_ctor_get(e, 0u));
    }
  }
  return cnt;
}

/* O(k log_32 N) delta count of entries added to `PersistentHashMap` (`after` vs `before`).
 * Shares unmodified subtrees via pointer equality so symmetric constant-set cardinality parity
 * (`|ours_added| == |upstream_added|`) runs in nanoseconds per `add_decl`. */
static int64_t lk_phm_count_delta(lean_object* after, lean_object* before) {
  if (after == before) return 0LL;
  if (!before || lean_is_scalar(before)) return (int64_t)lk_phm_count_node(after);
  if (!after || lean_is_scalar(after)) return -(int64_t)lk_phm_count_node(before);
  if (lean_obj_tag(after) == 0u && lean_obj_tag(before) == 0u) {
    lean_object* aa = lean_ctor_get(after, 0u);
    lean_object* ba = lean_ctor_get(before, 0u);
    if (aa == ba) return 0LL;
    size_t na = lean_array_size(aa);
    size_t nb = lean_array_size(ba);
    if (na == nb) {
      int64_t delta = 0LL;
      for (size_t i = 0; i < na; i++) {
        lean_object* ae = lean_array_get_core(aa, i);
        lean_object* be = lean_array_get_core(ba, i);
        if (ae == be) continue;
        if (!lean_is_scalar(ae) && !lean_is_scalar(be) &&
            lean_obj_tag(ae) == 1u && lean_obj_tag(be) == 1u) {
          delta += lk_phm_count_delta(lean_ctor_get(ae, 0u), lean_ctor_get(be, 0u));
          continue;
        }
        int64_t ca = lean_is_scalar(ae) ? 0LL
            : (lean_obj_tag(ae) == 0u ? 1LL
               : (lean_obj_tag(ae) == 1u ? (int64_t)lk_phm_count_node(lean_ctor_get(ae, 0u)) : 0LL));
        int64_t cb = lean_is_scalar(be) ? 0LL
            : (lean_obj_tag(be) == 0u ? 1LL
               : (lean_obj_tag(be) == 1u ? (int64_t)lk_phm_count_node(lean_ctor_get(be, 0u)) : 0LL));
        delta += (ca - cb);
      }
      return delta;
    }
  }
  return (int64_t)lk_phm_count_node(after) - (int64_t)lk_phm_count_node(before);
}

/* Exact read-only Lean 4.38.0 PersistentHashMap lookup (borrowed ConstantInfo* or nullptr). */
static lean_object* lk_phm_find(lean_object* root, lean_object* name) {
  if (!name) return nullptr;
  uint64_t h = lean_is_scalar(name) ? 1723ULL : lean_ctor_get_uint64(name, 2u * sizeof(void*));
  lean_object* node = root;
  for (unsigned depth = 0u; depth < 14u; depth++) {
    if (!node || lean_is_scalar(node)) return nullptr;
    unsigned tag = lean_obj_tag(node);
    if (tag == 0u /* PersistentHashMap.Node.entries */) {
      lean_object* arr = lean_ctor_get(node, 0u);
      size_t j = (size_t)(h & 31ULL);
      if (j >= lean_array_size(arr)) return nullptr;
      lean_object* e = lean_array_get_core(arr, j);
      if (!e || lean_is_scalar(e)) return nullptr;
      unsigned et = lean_obj_tag(e);
      if (et == 0u /* Entry.entry */) {
        lean_object* ek = lean_ctor_get(e, 0u);
        return (ek && lean_name_eq(ek, name) != 0u) ? lean_ctor_get(e, 1u) : nullptr;
      }
      if (et != 1u /* Entry.ref */) return nullptr;
      node = lean_ctor_get(e, 0u);
      h >>= 5u;
    } else if (tag == 1u /* PersistentHashMap.Node.collision */) {
      lean_object* ks = lean_ctor_get(node, 0u);
      lean_object* vs = lean_ctor_get(node, 1u);
      size_t n = lean_array_size(ks);
      if (n != lean_array_size(vs)) return nullptr;
      for (size_t i = 0u; i < n; i++) {
        lean_object* ek = lean_array_get_core(ks, i);
        if (ek && lean_name_eq(ek, name) != 0u) return lean_array_get_core(vs, i);
      }
      return nullptr;
    } else {
      return nullptr;
    }
  }
  return nullptr;
}
#endif

static inline unsigned lk_err_to_kernel_ex_tag(uint32_t err_code) noexcept {
  /* Canonical 1-to-1 bijection (`Env/Quot.lean:103-123`): LK_ERR 1..17 -> Kernel.Exception 0..16. */
  if (err_code >= 1u && err_code <= 17u) return (unsigned)(err_code - 1u);
  return 12u; /* Kernel.Exception.other */
}

[[maybe_unused]] static lean_object* lk_decl_first_name(b_lean_obj_arg decl) noexcept {
  if (!decl || lean_is_scalar(decl)) return lean_box(0); /* Name.anonymous */
  unsigned tag = lean_obj_tag(decl);
  if (tag <= 3u) {
    /* axiomDecl / defnDecl / thmDecl / opaqueDecl: val.toConstantVal.name */
    lean_object* val = lean_ctor_get(decl, 0u);
    if (val && !lean_is_scalar(val)) {
      lean_object* cval = lean_ctor_get(val, 0u);
      if (cval && !lean_is_scalar(cval)) return lean_ctor_get(cval, 0u);
    }
  } else if (tag == 5u /* mutualDefnDecl */) {
    lean_object* ds = lean_ctor_get(decl, 0u);
    if (ds && !lean_is_scalar(ds) && lean_obj_tag(ds) == 1u) {
      lean_object* val = lean_ctor_get(ds, 0u);
      if (val && !lean_is_scalar(val)) {
        lean_object* cval = lean_ctor_get(val, 0u);
        if (cval && !lean_is_scalar(cval)) return lean_ctor_get(cval, 0u);
      }
    }
  } else if (tag == 6u /* inductDecl */) {
    lean_object* ts = lean_ctor_get(decl, 2u);
    if (ts && !lean_is_scalar(ts) && lean_obj_tag(ts) == 1u) {
      lean_object* it = lean_ctor_get(ts, 0u);
      if (it && !lean_is_scalar(it)) return lean_ctor_get(it, 0u);
    }
  }
  return lean_box(0);
}

/* Constructs the real `Lean.Kernel.Exception` variant (`0..16`) matching `LK_ERR_*` (`1..17`).
 * Consumes `env`, borrows `decl`. */
[[maybe_unused]] static lean_object* lk_mk_kernel_error_except(
    uint32_t err_code, lean_object* env, b_lean_obj_arg decl) {
  unsigned ex_tag = lk_err_to_kernel_ex_tag(err_code);
  __atomic_store_n(&g_fk_last_ex_tag, (uint64_t)ex_tag, __ATOMIC_RELAXED);
  lean_object* ex = nullptr;
  lean_object* nm = lk_decl_first_name(decl);
  lean_object* dummy_e = g_expr_lit_zero ? g_expr_lit_zero : lean_box(0);
  lean_object* lctx = l_Lean_LocalContext_empty;
  if (ex_tag == 0u /* unknownConstant */ || ex_tag == 1u /* alreadyDeclared */) {
    lean_inc(nm);
    ex = lean_alloc_ctor(ex_tag, 2u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, nm);
  } else if (ex_tag == 2u /* declTypeMismatch */) {
    lean_inc(decl);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(2u, 3u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, decl);
    lean_ctor_set(ex, 2u, dummy_e);
  } else if (ex_tag == 3u /* declHasMVars */ || ex_tag == 4u /* declHasFVars */ ||
             ex_tag == 11u /* thmTypeIsNotProp */) {
    lean_inc(nm);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(ex_tag, 3u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, nm);
    lean_ctor_set(ex, 2u, dummy_e);
  } else if (ex_tag == 5u /* funExpected */ || ex_tag == 6u /* typeExpected */ ||
             ex_tag == 10u /* invalidProj */) {
    lean_inc(lctx);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(ex_tag, 3u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, lctx);
    lean_ctor_set(ex, 2u, dummy_e);
  } else if (ex_tag == 7u /* letTypeMismatch */) {
    lean_inc(lctx);
    lean_inc(nm);
    lean_inc(dummy_e);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(7u, 5u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, lctx);
    lean_ctor_set(ex, 2u, nm);
    lean_ctor_set(ex, 3u, dummy_e);
    lean_ctor_set(ex, 4u, dummy_e);
  } else if (ex_tag == 8u /* exprTypeMismatch */) {
    lean_inc(lctx);
    lean_inc(dummy_e);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(8u, 4u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, lctx);
    lean_ctor_set(ex, 2u, dummy_e);
    lean_ctor_set(ex, 3u, dummy_e);
  } else if (ex_tag == 9u /* appTypeMismatch */) {
    lean_inc(lctx);
    lean_inc(dummy_e);
    lean_inc(dummy_e);
    lean_inc(dummy_e);
    ex = lean_alloc_ctor(9u, 5u, 0u);
    lean_ctor_set(ex, 0u, env);
    lean_ctor_set(ex, 1u, lctx);
    lean_ctor_set(ex, 2u, dummy_e);
    lean_ctor_set(ex, 3u, dummy_e);
    lean_ctor_set(ex, 4u, dummy_e);
  } else if (ex_tag >= 13u && ex_tag <= 16u) {
    lean_dec(env);
    ex = lean_box(ex_tag);
  } else {
    lean_dec(env);
    char buf[96];
    snprintf(buf, sizeof(buf), "LeanQbe full kernel rejected declaration (err=%u)",
             (unsigned)err_code);
    ex = lean_alloc_ctor(12u /* Kernel.Exception.other */, 1u, 0u);
    lean_ctor_set(ex, 0u, lean_mk_string(buf));
  }
  lean_object* res = lean_alloc_ctor(0u /* Except.error */, 1u, 0u);
  lean_ctor_set(res, 0u, ex);
  return res;
}

/* ---- Wrapped lean::type_checker::* Methods (fail-closed in full-swap, tracked in shadow) ---- */

#ifdef LK_MODE_FULL_SHADOW
LkObjRet lk_wrap_whnf_core(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
}

LkObjRet lk_wrap_whnf_core_cached(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj, uint8_t cache) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_whnf_core_cached(tc, e_ptr, cheap_rec, cheap_proj, cache);
}

LkObjRet lk_wrap_whnf(void* tc, lean_object* const* e_ptr) {
  __atomic_fetch_add(&g_lk_whnf_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_whnf(tc, e_ptr);
}

uint8_t lk_wrap_is_def_eq(void* tc, lean_object* const* a, lean_object* const* b) {
  __atomic_fetch_add(&g_lk_defeq_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_is_def_eq(tc, a, b);
}

LkObjRet lk_wrap_infer_type(void* tc, lean_object* const* e_ptr) {
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_infer_type(tc, e_ptr);
}

LkObjRet lk_wrap_check(
    void* tc, lean_object* const* e_ptr, lean_object* const* lps_ptr) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_check(tc, e_ptr, lps_ptr);
}

LkObjRet lk_wrap_check_ignore_undef(void* tc, lean_object* const* e_ptr) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  return lk_real_check_ignore_undef(tc, e_ptr);
}

void lk_wrap_tc_ctor1(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety) {
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  lk_real_tc_ctor1(self, env, lctx, diag, safety);
}

void lk_wrap_tc_ctor2(
    void* self, const void* env, const void* lctx, void* diag, uint8_t safety) {
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  lk_real_tc_ctor2(self, env, lctx, diag, safety);
}
#else
[[noreturn]] static void lk_fail_closed_upstream(const char* sym) {
  __atomic_fetch_add(&g_fk_up_tc_calls, 1ULL, __ATOMIC_RELAXED);
  fprintf(stderr, "LK_FULL_SWAP_FAIL_CLOSED: unexpected upstream %s call\n", sym);
  abort();
}

LkObjRet lk_wrap_whnf_core(void*, lean_object* const*, uint8_t, uint8_t) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::whnf_core");
}

LkObjRet lk_wrap_whnf_core_cached(void*, lean_object* const*, uint8_t, uint8_t, uint8_t) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::whnf_core_cached");
}

LkObjRet lk_wrap_whnf(void*, lean_object* const*) {
  __atomic_fetch_add(&g_lk_whnf_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::whnf");
}

uint8_t lk_wrap_is_def_eq(void*, lean_object* const*, lean_object* const*) {
  __atomic_fetch_add(&g_lk_defeq_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::is_def_eq");
}

LkObjRet lk_wrap_infer_type(void*, lean_object* const*) {
  lk_fail_closed_upstream("type_checker::infer_type");
}

LkObjRet lk_wrap_check(void*, lean_object* const*, lean_object* const*) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::check");
}

LkObjRet lk_wrap_check_ignore_undef(void*, lean_object* const*) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
  lk_fail_closed_upstream("type_checker::check_ignore_undefined_universes");
}

void lk_wrap_tc_ctor1(void*, const void*, const void*, void*, uint8_t) {
  lk_fail_closed_upstream("type_checker::C1");
}

void lk_wrap_tc_ctor2(void*, const void*, const void*, void*, uint8_t) {
  lk_fail_closed_upstream("type_checker::C2");
}
#endif

static inline bool lk_cancel_tk_is_set(b_lean_obj_arg cancel_tk) noexcept {
  if (!cancel_tk || lean_is_scalar(cancel_tk)) return false;
  if (lean_obj_tag(cancel_tk) != 1u /* Option.some */) return false;
  lean_object* tk = lean_ctor_get(cancel_tk, 0u);
  if (!tk || lean_is_scalar(tk)) return false;
  lean_inc(tk);
  return lean_io_cancel_token_is_set(tk) != 0u;
}

static lean_object* lk_add_decl_impl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk, uint32_t do_check) {
  pthread_once(&g_cfg_once, lk_init_once);
  __atomic_fetch_add(&g_lk_add_decl_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_fk_add_decl_cnt, 1ULL, __ATOMIC_RELAXED);

  static thread_local LkTlsBuffers tls;

  bool use_nested = (__atomic_load_n(&g_qbe3wp_active, __ATOMIC_ACQUIRE) != 0u);
  LkFkRuntimePool& pool = use_nested ? g_fk_nested_pool : g_fk_pool;
  LkMutexLock pool_lk(use_nested ? &g_fk_nested_mtx : &g_fk_mtx);
  lk_prepare_upstream_env(env);
  if (!pool.ensure_init()) {
    fprintf(stderr, "LK_FK_ERROR: failed to initialize C0MultiHeap runtime\n");
    abort();
  }
  void* rt = &pool.rt;

  /* Upstream 4.38.0 scales max_hb * 1000; max_rec_depth * 16 (clamped at 1ULL << 60) is applied
   * directly inside verified `lk_fk_add_decl_lim` matching `lean::scope_max_rec_depth`. */
  uint64_t fuel_lim = (max_hb == 0u) ? 0ULL
      : ((max_hb > UINT64_MAX / 1000ULL) ? UINT64_MAX : (uint64_t)max_hb * 1000ULL);
  uint32_t our_rc = 15u /* OOM fallback */;
  LkFkEnvBuf lk_env_buf;
  LkFkTcStateBuf tc_st_buf;
  uint64_t imp_decl = 0ULL;
  bool env_inited = false;
  bool tc_inited = false;

  if (do_check != 0u && lk_cancel_tk_is_set(cancel_tk)) {
    our_rc = 17u /* LK_ERR_INTERRUPTED -> Kernel.Exception.interrupted (tag 16) */;
  } else {
    for (size_t attempt = 0; attempt < LK_FK_MAX_SLABS; attempt++) {
      memset(&lk_env_buf, 0, sizeof(lk_env_buf));
      memset(&tc_st_buf, 0, sizeof(tc_st_buf));
      lk_fk_env_init(&lk_env_buf, 0u);
      env_inited = true;
      lk_fk_env_attach_upstream(&lk_env_buf, (uint64_t)(uintptr_t)env, ++pool.env_gen);
      if (lk_fk_tc_state_init(&tc_st_buf, rt, &lk_env_buf) == 0u) {
        lk_fk_env_destroy(rt, &lk_env_buf);
        env_inited = false;
        if (pool.add_next_slab()) continue;
        our_rc = 15u;
        break;
      }
      tc_inited = true;
      imp_decl = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)decl);
      if (imp_decl == 0ULL) {
        lk_fk_tc_state_destroy(&tc_st_buf);
        lk_fk_env_destroy(rt, &lk_env_buf);
        tc_inited = false;
        env_inited = false;
        if (pool.add_next_slab()) continue;
        our_rc = 15u;
        break;
      }
      LkFkAccelCtx actx = { env, &lk_env_buf, &tls };
      LkFkAccelHooks hooks;
      lk_cpp0_accel_hooks_init(&hooks, lk_fk_mode_v_accel_cb, &actx, 1u);
      our_rc = lk_fk_add_decl_lim(
          &tc_st_buf, imp_decl, do_check, (uint64_t)max_rec_depth, fuel_lim,
          use_nested ? nullptr : &hooks);
      if (our_rc == 15u /* OOM */ && pool.add_next_slab()) {
        lk_fk_tc_state_destroy(&tc_st_buf);
        lk_fk_env_destroy(rt, &lk_env_buf);
        lk_fk_dec(rt, imp_decl);
        tc_inited = false;
        env_inited = false;
        imp_decl = 0ULL;
        continue;
      }
      break;
    }
    if (do_check != 0u && our_rc == 0u && lk_cancel_tk_is_set(cancel_tk)) {
      our_rc = 17u;
    }
  }

  LkFkEnv* lk_env = (LkFkEnv*)&lk_env_buf;

#ifdef LK_MODE_FULL_SHADOW
  bool up_quot_before =
      lean_ctor_get_uint8(env, lean_ctor_num_objs(env) * sizeof(void*)) != 0u;
  lean_object* cmap_before = lean_ctor_get(env, 0u);
  lean_object* map2_before = lean_ctor_get(cmap_before, 1u);
  lean_inc(map2_before);
  /* Classify `lk_env->entries` into genuinely newly-added constants vs read-only on-demand
   * imports of non-persistent `map₂` constants (cached by `lk_env_find_rt` without mutating
   * upstream `m_rc`). Any differing pre-existing entry still aborts as PREEXIST_VIOLATION. */
  LkHeapBuf<uint64_t> new_idxs;
  size_t num_new = 0u;
  size_t num_overwrites = 0u;
  if (our_rc == 0u && env_inited && lk_env->entries && lk_env->cap > 0ULL) {
    for (uint64_t i = 0; i < lk_env->cap; i++) {
      if ((lk_env->entries[i].state & 3ULL) == 1ULL /* LK_SLOT_USED */) {
        LkObjRet nm_lean(lk_c0_to_lean_temp(lk_env->entries[i].name));
        lean_object* map2_ci = lk_phm_find(map2_before, nm_lean.m_obj);
        if (map2_ci != nullptr) {
          uint64_t prev_ci = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)map2_ci);
          bool same = (prev_ci != 0ULL) &&
              lk_cmp_cinfo_exact(rt, lk_env->entries[i].cinfo, prev_ci, do_check != 0u);
          if (prev_ci != 0ULL) lk_fk_dec(rt, prev_ci);
          if (same) continue;
          if (do_check) {
            lean_dec(map2_before);
            fprintf(stderr, "LK_FULL_SHADOW_PREEXIST_VIOLATION\n");
            abort();
          }
          num_overwrites++;
        } else if (do_check) {
          lean_inc(env);
          lean_inc(nm_lean.m_obj);
          LkObjRet prev_opt(lean_environment_find(env, nm_lean.m_obj));
          if (prev_opt.m_obj && !lean_is_scalar(prev_opt.m_obj)) {
            lean_dec(map2_before);
            fprintf(stderr, "LK_FULL_SHADOW_PREEXIST_VIOLATION\n");
            abort();
          }
        }
        if (num_new >= new_idxs.size()) {
          size_t ncap = (new_idxs.size() == 0u) ? 16u : (new_idxs.size() * 2u);
          if (!new_idxs.resize(ncap)) abort();
        }
        new_idxs.data()[num_new++] = i;
      }
    }
  }
  lean_object* up_res = do_check
      ? __real_lean_add_decl(env, max_hb, max_rec_depth, decl, cancel_tk)
      : __real_lean_add_decl_without_checking(env, decl);
  bool up_ok = (!lean_is_scalar(up_res) && lean_obj_tag(up_res) == 1u);
  bool our_ok = (our_rc == 0u);
  if (up_ok != our_ok) {
    lean_dec(map2_before);
    fprintf(stderr, "LK_FULL_SHADOW_VERDICT_MISMATCH our_rc=%u up_ok=%u\n",
            (unsigned)our_rc, (unsigned)up_ok);
    abort();
  }
  if (our_ok) {
    lean_object* up_new_env = lean_ctor_get(up_res, 0u);
    bool up_quot_after =
        lean_ctor_get_uint8(up_new_env, lean_ctor_num_objs(up_new_env) * sizeof(void*)) != 0u;
    bool our_quot_after = ((lk_env->quot_init & 1u) != 0u) || up_quot_before;
    if (our_quot_after != up_quot_after) {
      lean_dec(map2_before);
      fprintf(stderr, "LK_FULL_SHADOW_QUOT_INIT_MISMATCH ours=%u up=%u\n",
              (unsigned)our_quot_after, (unsigned)up_quot_after);
      abort();
    }
    lean_object* map2_after = lean_ctor_get(lean_ctor_get(up_new_env, 0u), 1u);
    int64_t up_added = lk_phm_count_delta(map2_after, map2_before);
    uint64_t ours_added = (uint64_t)(num_new - num_overwrites);
    for (size_t k = 0; k < num_new; k++) {
      uint64_t i = new_idxs.data()[k];
      LkObjRet nm_lean(lk_c0_to_lean_temp(lk_env->entries[i].name));
      lean_inc(up_new_env);
      lean_inc(nm_lean.m_obj);
      LkObjRet opt(lean_environment_find(up_new_env, nm_lean.m_obj));
      if (!opt.m_obj || lean_is_scalar(opt.m_obj) || lean_obj_tag(opt.m_obj) != 1u) {
        fprintf(stderr, "LK_FULL_SHADOW_MISSING_UPSTREAM_CINFO\n");
        abort();
      }
      uint64_t up_ci = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(opt.m_obj, 0u));
      bool eq_ok = (up_ci != 0ULL) && lk_cmp_cinfo_exact(rt, lk_env->entries[i].cinfo, up_ci);
      if (up_ci != 0ULL) lk_fk_dec(rt, up_ci);
      if (!eq_ok) {
        fprintf(stderr, "LK_FULL_SHADOW_CINFO_MISMATCH kind=%u\n",
                (unsigned)lk_cinfo_kind(lk_env->entries[i].cinfo));
        abort();
      }
      __atomic_fetch_add(&g_fk_cinfo_checked, 1ULL, __ATOMIC_RELAXED);
    }
    if ((int64_t)ours_added != up_added) {
      fprintf(stderr, "LK_FULL_SHADOW_CARDINALITY_MISMATCH ours_added=%llu up_added=%lld\n",
              (unsigned long long)ours_added, (long long)up_added);
      abort();
    }
  } else {
    unsigned our_ex_tag = lk_err_to_kernel_ex_tag(our_rc);
    lean_object* up_ex = lean_ctor_get(up_res, 0u);
    unsigned up_ex_tag = lean_is_scalar(up_ex) ? (unsigned)lean_unbox(up_ex) : lean_obj_tag(up_ex);
    __atomic_store_n(&g_fk_last_ex_tag, (uint64_t)our_ex_tag, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_fk_reject_matches, 1ULL, __ATOMIC_RELAXED);
    if (our_ex_tag == up_ex_tag) {
      __atomic_fetch_add(&g_fk_ex_tag_matches, 1ULL, __ATOMIC_RELAXED);
    } else {
      __atomic_fetch_add(&g_fk_ex_tag_mismatches, 1ULL, __ATOMIC_RELAXED);
      const char* strict_tag = getenv("LK_STRICT_EX_TAG");
      /* Strict Kernel.Exception variant parity defaults ON in full-shadow mode. */
      if (!strict_tag || strict_tag[0] == '\0' || strict_tag[0] != '0') {
        fprintf(stderr, "LK_FULL_SHADOW_EX_TAG_MISMATCH our_tag=%u up_tag=%u our_rc=%u\n",
                our_ex_tag, up_ex_tag, (unsigned)our_rc);
        abort();
      }
    }
  }
  lean_dec(map2_before);
  if (tc_inited) lk_fk_tc_state_destroy(&tc_st_buf);
  if (env_inited) lk_fk_env_destroy(rt, &lk_env_buf);
  if (imp_decl != 0ULL) lk_fk_dec(rt, imp_decl);
  uint64_t live = lk_fk_rt_live_objs(rt);
  if (live != 0ULL) {
    __atomic_fetch_add(&g_fk_live_leaks, live, __ATOMIC_RELAXED);
    fprintf(stderr, "LK_FULL_SHADOW_LEAK live_objs=%llu\n", (unsigned long long)live);
    abort();
  }
  __atomic_fetch_add(&g_fk_shadow_matches, 1ULL, __ATOMIC_RELAXED);
  return up_res;
#else
  lean_object* ret = nullptr;
  if (our_rc != 0u) {
    if (lk_is_debug()) {
      fprintf(stderr, "LK_FULL_SWAP_DEBUG rejected decl rc=%u ex_tag=%u\n",
              (unsigned)our_rc, lk_err_to_kernel_ex_tag(our_rc));
    }
    ret = lk_mk_kernel_error_except(our_rc, env, decl);
  } else {
    LkObjRet env_ref(env);
    LkHeapBuf<uint64_t> new_idxs;
    size_t num_new = 0u;
    if (env_inited && lk_env->entries && lk_env->cap > 0ULL) {
      for (uint64_t i = 0; i < lk_env->cap; i++) {
        if ((lk_env->entries[i].state & 3ULL) == 1ULL /* LK_SLOT_USED */) {
          LkObjRet nm_lean(lk_c0_to_lean_temp(lk_env->entries[i].name));
          lean_inc(env_ref.m_obj);
          lean_inc(nm_lean.m_obj);
          LkObjRet prev_opt(lean_environment_find(env_ref.m_obj, nm_lean.m_obj));
          if (prev_opt.m_obj && !lean_is_scalar(prev_opt.m_obj)) {
            if (do_check) continue;
            uint64_t prev_ci = lk_fk_import_obj(
                rt, (uint64_t)(uintptr_t)lean_ctor_get(prev_opt.m_obj, 0u));
            bool same = (prev_ci != 0ULL) &&
                lk_cmp_cinfo_exact(rt, lk_env->entries[i].cinfo, prev_ci, false);
            if (prev_ci != 0ULL) lk_fk_dec(rt, prev_ci);
            if (same) continue;
          }
          if (num_new >= new_idxs.size()) {
            size_t ncap = (new_idxs.size() == 0u) ? 16u : (new_idxs.size() * 2u);
            if (!new_idxs.resize(ncap)) abort();
          }
          new_idxs.data()[num_new++] = i;
        }
      }
    }
    for (size_t k = 0; k < num_new; k++) {
      uint64_t i = new_idxs.data()[k];
      lean_object* ci_lean = lk_c0_to_lean_persistent(lk_env->entries[i].cinfo);
      LkObjRet ci_ref(ci_lean);
      lk_env_add_core(&env_ref.m_obj, &ci_ref.m_obj);
      __atomic_fetch_add(&g_fk_cinfo_checked, 1ULL, __ATOMIC_RELAXED);
    }
    if ((uint64_t)(uintptr_t)decl == 9ULL /* LK_DECL_QUOT */) {
      lk_env_mark_quot_initialized(&env_ref.m_obj);
    }
    ret = lean_alloc_ctor(1u /* Except.ok */, 1u, 0u);
    lean_ctor_set(ret, 0u, env_ref.release());
  }
  if (tc_inited) lk_fk_tc_state_destroy(&tc_st_buf);
  if (env_inited) lk_fk_env_destroy(rt, &lk_env_buf);
  if (imp_decl != 0ULL) lk_fk_dec(rt, imp_decl);
  uint64_t live = lk_fk_rt_live_objs(rt);
  if (live != 0ULL) {
    __atomic_fetch_add(&g_fk_live_leaks, live, __ATOMIC_RELAXED);
    fprintf(stderr, "LK_FULL_SWAP_LEAK live_objs=%llu\n", (unsigned long long)live);
    abort();
  }
  return ret;
#endif
}

#ifndef LK_MODE_FULL_SHADOW
/* Populate `tc->lctx` from upstream `Lean.LocalContext` (`decls : PersistentArray (Option LocalDecl)`).
 * Returns `false` on C0MultiHeap OOM (triggering slab growth retry). */
static bool lk_import_lctx_into_tc(void* rt, void* tc_lctx, b_lean_obj_arg lctx) {
  if (!lctx || lean_is_scalar(lctx) || lean_obj_tag(lctx) != 0u || lean_ctor_num_objs(lctx) < 2u) {
    return true;
  }
  lean_object* decls = lean_ctor_get(lctx, 1u);
  if (!decls || lean_is_scalar(decls) || lean_ctor_num_objs(decls) < 3u) return true;
  lean_object* sz_obj = lean_ctor_get(decls, 2u);
  if (lean_is_scalar(sz_obj) && lean_unbox(sz_obj) == 0u) return true;

  auto push_opt_decl = [&](lean_object* opt) -> bool {
    if (!opt || lean_is_scalar(opt) || lean_obj_tag(opt) != 1u /* Option.some */) return true;
    lean_object* d = lean_ctor_get(opt, 0u);
    if (!d || lean_is_scalar(d)) return true;
    unsigned dtag = lean_obj_tag(d);
    if (dtag == 0u /* LocalDecl.cdecl */ && lean_ctor_num_objs(d) >= 4u) {
      uint64_t fid = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 1u));
      uint64_t unm = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 2u));
      uint64_t ty  = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 3u));
      if (fid == 0ULL || unm == 0ULL || ty == 0ULL) {
        if (fid != 0ULL) lk_fk_dec(rt, fid);
        if (unm != 0ULL) lk_fk_dec(rt, unm);
        if (ty != 0ULL) lk_fk_dec(rt, ty);
        return false;
      }
      uint32_t bi = (uint32_t)lean_ctor_get_uint8(d, 4u * sizeof(void*));
      uint64_t ld = lk_lctx_mk_cdecl(rt, tc_lctx, fid, unm, ty, bi);
      lk_fk_dec(rt, fid);
      lk_fk_dec(rt, unm);
      lk_fk_dec(rt, ty);
      if (ld == 0ULL) return false;
      lk_fk_dec(rt, ld);
    } else if (dtag == 1u /* LocalDecl.ldecl */ && lean_ctor_num_objs(d) >= 5u) {
      uint64_t fid = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 1u));
      uint64_t unm = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 2u));
      uint64_t ty  = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 3u));
      uint64_t val = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(d, 4u));
      if (fid == 0ULL || unm == 0ULL || ty == 0ULL || val == 0ULL) {
        if (fid != 0ULL) lk_fk_dec(rt, fid);
        if (unm != 0ULL) lk_fk_dec(rt, unm);
        if (ty != 0ULL) lk_fk_dec(rt, ty);
        if (val != 0ULL) lk_fk_dec(rt, val);
        return false;
      }
      uint64_t ld = lk_lctx_mk_ldecl(rt, tc_lctx, fid, unm, ty, val);
      lk_fk_dec(rt, fid);
      lk_fk_dec(rt, unm);
      lk_fk_dec(rt, ty);
      lk_fk_dec(rt, val);
      if (ld == 0ULL) return false;
      lk_fk_dec(rt, ld);
    }
    return true;
  };

  lean_object* root = lean_ctor_get(decls, 0u);
  if (root && !lean_is_scalar(root)) {
    LkHeapBuf<lean_object*> stk;
    size_t sp = 0u;
    if (!stk.resize(64u)) abort();
    stk.data()[sp++] = root;
    while (sp > 0u) {
      lean_object* node = stk.data()[--sp];
      if (!node || lean_is_scalar(node)) continue;
      unsigned ntag = lean_obj_tag(node);
      lean_object* arr = lean_ctor_get(node, 0u);
      if (!arr || lean_is_scalar(arr) || lean_obj_tag(arr) != LeanArray) continue;
      size_t n = lean_array_size(arr);
      if (ntag == 0u /* PersistentArrayNode.node */) {
        for (size_t i = n; i > 0u; i--) {
          if (sp >= stk.size() && !stk.resize(stk.size() * 2u)) abort();
          stk.data()[sp++] = lean_array_get_core(arr, i - 1u);
        }
      } else if (ntag == 1u /* PersistentArrayNode.leaf */) {
        for (size_t i = 0u; i < n; i++) {
          if (!push_opt_decl(lean_array_get_core(arr, i))) return false;
        }
      }
    }
  }
  lean_object* tail = lean_ctor_get(decls, 1u);
  if (tail && !lean_is_scalar(tail) && lean_obj_tag(tail) == LeanArray) {
    size_t n = lean_array_size(tail);
    for (size_t i = 0u; i < n; i++) {
      if (!push_opt_decl(lean_array_get_core(tail, i))) return false;
    }
  }
  return true;
}

enum LkKernelTcOp { LK_KOP_CHECK = 0, LK_KOP_WHNF = 1, LK_KOP_DEFEQ = 2 };

/* Runs `Lean.Kernel.{check, whnf, isDefEq}` directly on our verified ELF64 TypeChecker (`up_tc == 0`).
 * Consumes owned `env`, `lctx`, `e1`, and (for `DEFEQ`) `e2`. */
static lean_object* lk_kernel_tc_impl(
    LkKernelTcOp op, lean_object* env, lean_object* lctx, lean_object* e1, lean_object* e2) {
  pthread_once(&g_cfg_once, lk_init_once);
  LkObjRet kenv_own(lean_elab_environment_to_kernel_env(env));
  LkObjRet lctx_own(lctx);
  LkObjRet e1_own(e1);
  LkObjRet e2_own(e2);

  static thread_local LkTlsBuffers tls;
  bool use_nested = (__atomic_load_n(&g_qbe3wp_active, __ATOMIC_ACQUIRE) != 0u);
  LkFkRuntimePool& pool = use_nested ? g_fk_nested_pool : g_fk_pool;
  LkMutexLock pool_lk(use_nested ? &g_fk_nested_mtx : &g_fk_mtx);
  lk_prepare_upstream_env(kenv_own.m_obj);
  if (!pool.ensure_init()) {
    fprintf(stderr, "LK_FK_ERROR: failed to initialize C0MultiHeap runtime\n");
    abort();
  }
  void* rt = &pool.rt;

  lean_object* ret = nullptr;
  uint32_t ad_err = 15u;
  for (size_t attempt = 0; attempt < LK_FK_MAX_SLABS; attempt++) {
    LkFkEnvBuf lk_env_buf;
    LkFkTcStateBuf tc_st_buf;
    LkFkTypeCheckerBuf tc_buf;
    memset(&lk_env_buf, 0, sizeof(lk_env_buf));
    memset(&tc_st_buf, 0, sizeof(tc_st_buf));
    memset(&tc_buf, 0, sizeof(tc_buf));
    lk_fk_env_init(&lk_env_buf, 0u);
    lk_fk_env_attach_upstream(&lk_env_buf, (uint64_t)(uintptr_t)kenv_own.m_obj, ++pool.env_gen);
    if (lk_fk_tc_state_init(&tc_st_buf, rt, &lk_env_buf) == 0u) {
      lk_fk_env_destroy(rt, &lk_env_buf);
      if (pool.add_next_slab()) continue;
      ad_err = 15u;
      break;
    }
    LkFkAccelCtx actx = { kenv_own.m_obj, &lk_env_buf, &tls };
    LkFkAccelHooks hooks;
    lk_cpp0_accel_hooks_init(&hooks, lk_fk_mode_v_accel_cb, &actx, 1u);
    lk_tc_init(&tc_buf, &tc_st_buf, 1u /* LK_SAFETY_SAFE */, 16384ULL, 0ULL,
               use_nested ? nullptr : &hooks);

    bool imp_ok = lk_import_lctx_into_tc(rt, (uint8_t*)&tc_buf + 8u, lctx_own.m_obj);
    uint64_t imp1 = imp_ok ? lk_fk_import_obj(rt, (uint64_t)(uintptr_t)e1_own.m_obj) : 0ULL;
    uint64_t imp2 = (imp_ok && op == LK_KOP_DEFEQ)
        ? lk_fk_import_obj(rt, (uint64_t)(uintptr_t)e2_own.m_obj) : 0ULL;
    if (!imp_ok || imp1 == 0ULL || (op == LK_KOP_DEFEQ && imp2 == 0ULL)) {
      if (imp1 != 0ULL) lk_fk_dec(rt, imp1);
      if (imp2 != 0ULL) lk_fk_dec(rt, imp2);
      lk_tc_destroy(&tc_buf);
      lk_fk_tc_state_destroy(&tc_st_buf);
      lk_fk_env_destroy(rt, &lk_env_buf);
      if (pool.add_next_slab()) continue;
      ad_err = 15u;
      break;
    }

    uint64_t expr_res = 0ULL;
    uint32_t deq_res = 2u;
    if (op == LK_KOP_CHECK) {
      /* `lparams = 0ULL` matches upstream `type_checker::check_ignore_undefined_universes`. */
      expr_res = lk_tc_check(&tc_buf, imp1, 0ULL);
    } else if (op == LK_KOP_WHNF) {
      expr_res = lk_tc_whnf(&tc_buf, imp1);
    } else {
      deq_res = lk_tc_is_def_eq(&tc_buf, imp1, imp2);
    }
    uint32_t tc_err = *(const uint32_t*)((const uint8_t*)&tc_buf + 72u);
    ad_err = lk_fk_tc_err_to_ad_err(tc_err);
    bool failed = (op == LK_KOP_DEFEQ) ? (deq_res == 2u || ad_err != 0u)
                                       : (expr_res == 0ULL || ad_err != 0u);
    if (failed && ad_err == 0u) ad_err = 13u;

    if (!failed) {
      lean_object* val_out = (op == LK_KOP_DEFEQ)
          ? lean_box(deq_res == 1u ? 1u : 0u)
          : lk_c0_to_lean_temp(expr_res);
      ret = lean_alloc_ctor(1u /* Except.ok */, 1u, 0u);
      lean_ctor_set(ret, 0u, val_out);
    }

    if (expr_res != 0ULL) lk_fk_dec(rt, expr_res);
    lk_fk_dec(rt, imp1);
    if (imp2 != 0ULL) lk_fk_dec(rt, imp2);
    lk_tc_destroy(&tc_buf);
    lk_fk_tc_state_destroy(&tc_st_buf);
    lk_fk_env_destroy(rt, &lk_env_buf);

    if (failed && ad_err == 15u && pool.add_next_slab()) {
      continue;
    }
    break;
  }

  uint64_t live = lk_fk_rt_live_objs(rt);
  if (live != 0ULL) {
    __atomic_fetch_add(&g_fk_live_leaks, live, __ATOMIC_RELAXED);
    fprintf(stderr, "LK_FULL_SWAP_TC_LEAK live_objs=%llu\n", (unsigned long long)live);
    abort();
  }
  if (ret) return ret;
  return lk_mk_kernel_error_except(ad_err, kenv_own.release(), lean_box(0));
}
#endif

static lean_object* lk_elab_add_decl_impl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk, uint32_t do_check) {
  lean_inc(env);
  lean_object* kenv = lean_elab_environment_to_kernel_env(env);
  lean_object* kres = lk_add_decl_impl(kenv, max_hb, max_rec_depth, decl, cancel_tk, do_check);
  if (!lean_is_scalar(kres) && lean_obj_tag(kres) == 1u /* Except.ok */) {
    lean_object* new_kenv = lean_ctor_get(kres, 0u);
    lean_inc(new_kenv);
    lean_dec(kres);
    lean_object* new_env = lean_elab_environment_update_base_after_kernel_add(env, new_kenv);
    lean_object* out = lean_alloc_ctor(1u /* Except.ok */, 1u, 0u);
    lean_ctor_set(out, 0u, new_env);
    return out;
  }
  lean_dec(env);
  return kres;
}

extern "C" {

lean_object* __wrap_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk) {
  return lk_add_decl_impl(env, max_hb, max_rec_depth, decl, cancel_tk, 1u);
}

lean_object* __wrap_lean_add_decl_without_checking(
    lean_object* env, b_lean_obj_arg decl) {
  return lk_add_decl_impl(env, 0u, 0u, decl, lean_box(0), 0u);
}

lean_object* __wrap_lean_elab_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk) {
  return lk_elab_add_decl_impl(env, max_hb, max_rec_depth, decl, cancel_tk, 1u);
}

lean_object* __wrap_lean_elab_add_decl_without_checking(
    lean_object* env, b_lean_obj_arg decl) {
  return lk_elab_add_decl_impl(env, 0u, 0u, decl, lean_box(0), 0u);
}

lean_object* __wrap_lean_kernel_check(
    lean_object* env, lean_object* lctx, lean_object* e) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
#ifdef LK_MODE_FULL_SHADOW
  return __real_lean_kernel_check(env, lctx, e);
#else
  return lk_kernel_tc_impl(LK_KOP_CHECK, env, lctx, e, nullptr);
#endif
}

lean_object* __wrap_lean_kernel_whnf(
    lean_object* env, lean_object* lctx, lean_object* e) {
  __atomic_fetch_add(&g_lk_whnf_cnt, 1ULL, __ATOMIC_RELAXED);
#ifdef LK_MODE_FULL_SHADOW
  return __real_lean_kernel_whnf(env, lctx, e);
#else
  return lk_kernel_tc_impl(LK_KOP_WHNF, env, lctx, e, nullptr);
#endif
}

lean_object* __wrap_lean_kernel_is_def_eq(
    lean_object* env, lean_object* lctx, lean_object* a, lean_object* b) {
  __atomic_fetch_add(&g_lk_defeq_cnt, 1ULL, __ATOMIC_RELAXED);
#ifdef LK_MODE_FULL_SHADOW
  return __real_lean_kernel_is_def_eq(env, lctx, a, b);
#else
  return lk_kernel_tc_impl(LK_KOP_DEFEQ, env, lctx, a, b);
#endif
}

__attribute__((destructor)) static void lk_full_kernel_report(void) {
  const char* rep = getenv("LK_SWAP_REPORT");
  if (rep != NULL && rep[0] != '\0' && rep[0] != '0') {
#define LK_LD(x) ((unsigned long long)__atomic_load_n(&(x), __ATOMIC_RELAXED))
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu whnf_core=%llu "
      "hook_hits=%llu hook_rejects=%llu shadow_matches=%llu err_env_unpinned=%llu buf_grows=%llu "
      "wp_jit_hits=%llu wp_jit_rejects=%llu wp_shadow_matches=%llu wp_jit_cache_hits=%llu "
      "corevm_us=%llu wp_jit_us=%llu "
      "fk_add_decl=%llu fk_shadow_matches=%llu fk_cinfo_checked=%llu fk_live_leaks=%llu "
      "fk_up_tc_calls=%llu fk_reject_matches=%llu fk_ex_tag_matches=%llu "
      "fk_ex_tag_mismatches=%llu fk_last_ex_tag=%llu\n",
      LK_LD(g_lk_add_decl_cnt), LK_LD(g_lk_check_cnt), LK_LD(g_lk_whnf_cnt),
      LK_LD(g_lk_defeq_cnt), LK_LD(g_lk_whnf_core_cnt), LK_LD(g_lk_hook_hit_cnt),
      LK_LD(g_lk_hook_reject_cnt), LK_LD(g_lk_shadow_match_cnt),
      LK_LD(g_lk_err_env_unpinned_cnt), LK_LD(g_lk_buf_grow_cnt),
      LK_LD(g_lk_wp_jit_hit_cnt), LK_LD(g_lk_wp_jit_reject_cnt),
      LK_LD(g_lk_wp_shadow_match_cnt), LK_LD(g_lk_wp_jit_cache_hit_cnt),
      LK_LD(g_lk_corevm_exec_ns) / 1000ULL, LK_LD(g_lk_wp_jit_exec_ns) / 1000ULL,
      LK_LD(g_fk_add_decl_cnt), LK_LD(g_fk_shadow_matches), LK_LD(g_fk_cinfo_checked),
      LK_LD(g_fk_live_leaks), LK_LD(g_fk_up_tc_calls), LK_LD(g_fk_reject_matches),
      LK_LD(g_fk_ex_tag_matches), LK_LD(g_fk_ex_tag_mismatches), LK_LD(g_fk_last_ex_tag));
#undef LK_LD
  }
}

} /* extern "C" */
