// Shared C++17 infrastructure for Wave 4f-D Lean 4.38.0 Differential Fuzzer.
// Links our compiled ELF64 LeanQbe kernel (lk_rt_core_env.o, lk_tc_engine.o,
// lk_add_decl_ind.o) directly side-by-side against live upstream libleanshared.so!

#pragma once

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <string>
#include <vector>
#include <unordered_set>
#include <array>
#include <lean/lean.h>

#include "lk_full_kernel_abi.h"

extern "C" {
// Extra verified ELF64 Level / Core symbols from lk_rt_core_env.o
extern uint64_t lk_level_normalize(void* rt, void* pool, uint64_t u);
extern uint32_t lk_level_is_geq(void* rt, void* pool, uint64_t u, uint64_t v);
extern uint32_t lk_level_is_equivalent(void* rt, void* pool, uint64_t u, uint64_t v);
extern uint32_t lk_level_eq(void* rt, void* pool, uint64_t a, uint64_t b);
extern uint64_t lk_level_mk_max(void* rt, void* pool, uint64_t u, uint64_t v);
extern uint64_t lk_level_mk_imax(void* rt, void* pool, uint64_t u, uint64_t v);
extern uint32_t lk_level_is_never_zero(void* rt, uint64_t u);
extern uint32_t lk_level_is_always_zero(void* rt, uint64_t u);
extern uint32_t lk_cinfo_is_unsafe(uint64_t ci);
extern uint64_t lk_cinfo_name(uint64_t ci);
extern uint64_t lk_alloc_ctor(void* rt, uint32_t tag, uint32_t num_objs, uint32_t scalar_sz);
extern void lk_ctor_set(uint64_t o, uint32_t i, uint64_t v);
extern void lk_ctor_set_uint8(uint64_t o, uint32_t off, uint32_t v);
extern uint64_t lk_expr_mk_const(void* rt, uint64_t name, uint64_t us);
extern uint64_t lk_expr_mk_proj(void* rt, uint64_t sname, uint64_t idx, uint64_t struct_e);

// Live upstream Lean 4.38.0 (libleanshared.so) symbols
extern void lean_initialize(void);
extern void lean_init_task_manager(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object* initialize_Lean(uint8_t builtin);
extern lean_object* l_Lean_initSearchPath(lean_object* sysroot, lean_object* sp);
extern lean_object* l_Lean_mkEmptyEnvironment(uint32_t trust_level);
extern lean_object* l_Lean_importModules(
    lean_object* imports, lean_object* opts, uint32_t trust_level,
    lean_object* plugins, uint8_t leak_env, uint8_t load_exts,
    uint8_t level, lean_object* arts);
extern lean_object* l_Lean_Environment_addDeclCore(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk, uint8_t do_check);
extern lean_object* lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
extern lean_object* lean_add_decl_without_checking(
    lean_object* env, b_lean_obj_arg decl);
extern lean_object* lean_environment_find(lean_object* env, lean_object* name);
extern lean_object* lean_kernel_whnf(lean_object* env, lean_object* lctx, lean_object* e);
extern lean_object* lean_kernel_is_def_eq(
    lean_object* env, lean_object* lctx, lean_object* a, lean_object* b);
extern lean_object* lean_kernel_check(lean_object* env, lean_object* lctx, lean_object* e);

extern uint8_t lean_level_geq(lean_object* u, lean_object* v);
extern uint8_t lean_level_is_equiv(lean_object* u, lean_object* v);
extern uint8_t lean_level_eq(b_lean_obj_arg u, b_lean_obj_arg v);
extern lean_object* l_Lean_Level_normalize(lean_object* u);
extern lean_object* lean_level_mk_zero(lean_object* unit);
extern lean_object* lean_level_mk_succ(lean_object* u);
extern lean_object* lean_level_mk_max(lean_object* u, lean_object* v);
extern lean_object* lean_level_mk_imax(lean_object* u, lean_object* v);
extern lean_object* lean_level_mk_param(lean_object* n);
extern lean_object* l_Lean_mkLevelMVar(lean_object* n);

extern lean_object* lean_name_mk_string(lean_object* pre, lean_object* s);
extern lean_object* lean_name_mk_numeral(lean_object* pre, lean_object* num);
extern lean_object* lean_expr_mk_bvar(lean_object* idx);
extern lean_object* lean_expr_mk_fvar(lean_object* fvar_id);
extern lean_object* l_Lean_mkMVar(lean_object* mvar_id);
extern lean_object* lean_expr_mk_sort(lean_object* lvl);
extern lean_object* lean_expr_mk_const(lean_object* nm, lean_object* lvls);
extern lean_object* lean_expr_mk_app(lean_object* fn, lean_object* arg);
extern lean_object* lean_expr_mk_lambda(lean_object* n, lean_object* d, lean_object* b, uint8_t bi);
extern lean_object* lean_expr_mk_forall(lean_object* n, lean_object* d, lean_object* b, uint8_t bi);
extern lean_object* lean_expr_mk_let(lean_object* n, lean_object* t, lean_object* v, lean_object* b, uint8_t nondep);
extern lean_object* lean_expr_mk_lit(lean_object* lit);
extern lean_object* lean_expr_mk_mdata(lean_object* mdata, lean_object* e);
extern lean_object* lean_expr_mk_proj(lean_object* sname, lean_object* idx, lean_object* e);

extern lean_object* lean_mk_axiom_val(
    lean_object* name, lean_object* lparams, lean_object* type, uint8_t is_unsafe);
extern lean_object* lean_mk_definition_val(
    lean_object* name, lean_object* lparams, lean_object* type, lean_object* value,
    lean_object* hints, uint8_t safety, lean_object* all);
extern lean_object* lean_mk_inductive_type(
    lean_object* name, lean_object* type, lean_object* ctors,
    uint8_t is_impredicative, uint8_t is_k, uint8_t has_projections,
    uint8_t has_eta, uint8_t has_large_elim);
extern lean_object* lean_mk_inductive_decl(
    lean_object* lparams, lean_object* nparams, lean_object* types, uint8_t is_unsafe);

extern lean_object* l_IO_CancelToken_new(void);
extern lean_object* l_IO_CancelToken_set(lean_object* tk);
extern uint8_t lean_io_cancel_token_is_set(lean_object* tk);

extern lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* e);
extern lean_object* lean_mk_empty_local_ctx(lean_object* unit);
extern lean_object* lean_options_get_empty(lean_object* unit);
extern lean_object* lean_cstr_to_nat(const char* s);
} // extern "C"

// ---- Deterministic SplitMix64 PRNG ----
struct Rng {
  uint64_t state;
  explicit Rng(uint64_t seed) : state(seed) {}
  uint64_t next_u64() {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }
  uint32_t next_u32(uint32_t bound) {
    return bound == 0 ? 0 : (uint32_t)(next_u64() % bound);
  }
  bool coin(uint32_t num = 1, uint32_t den = 2) {
    return next_u32(den) < num;
  }
};

static inline double mono_sec() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

// ---- Owned RAII wrapper for upstream lean_object* ----
struct LObj {
  lean_object* p = nullptr;
  LObj() = default;
  explicit LObj(lean_object* raw) : p(raw) {}
  LObj(const LObj& o) : p(o.p) { if (p) lean_inc(p); }
  LObj(LObj&& o) noexcept : p(o.p) { o.p = nullptr; }
  LObj& operator=(const LObj& o) {
    if (this != &o) {
      if (o.p) lean_inc(o.p);
      if (p) lean_dec(p);
      p = o.p;
    }
    return *this;
  }
  LObj& operator=(LObj&& o) noexcept {
    if (this != &o) {
      if (p) lean_dec(p);
      p = o.p;
      o.p = nullptr;
    }
    return *this;
  }
  ~LObj() { if (p) lean_dec(p); }
  lean_object* get() const { return p; }
  lean_object* inc() const { if (p) lean_inc(p); return p; }
  lean_object* release() { lean_object* r = p; p = nullptr; return r; }
};

// ---- Kernel.Exception tag names (0..16) ----
static inline const char* kex_tag_name(unsigned tag) {
  static const char* const kNames[17] = {
    "unknownConstant", "alreadyDeclared", "declTypeMismatch", "declHasMVars",
    "declHasFVars", "funExpected", "typeExpected", "letTypeMismatch",
    "exprTypeMismatch", "appTypeMismatch", "invalidProj", "thmTypeIsNotProp",
    "other", "deterministicTimeout", "excessiveMemory", "deepRecursion",
    "interrupted"
  };
  return (tag < 17u) ? kNames[tag] : "INVALID_TAG";
}

static inline unsigned lk_err_to_kex_tag(uint32_t rc) {
  if (rc >= 1u && rc <= 17u) return (unsigned)(rc - 1u);
  return 12u;
}

static inline unsigned up_except_ex_tag(lean_object* res) {
  if (!res || lean_is_scalar(res) || lean_obj_tag(res) != 0u) return 255u;
  lean_object* ex = lean_ctor_get(res, 0u);
  return lean_is_scalar(ex) ? (unsigned)lean_unbox(ex) : lean_obj_tag(ex);
}

static inline std::string expr_dbg(const LObj& e) {
  LObj s(l_Lean_Expr_dbgToString___boxed(e.inc()));
  return std::string(lean_string_cstr(s.get()));
}

// ---- Mismatch & Suite Accounting ----
struct Mismatch {
  std::string suite;
  std::string case_id;
  std::string kind;
  std::string detail;
};

struct SuiteStats {
  std::string name;
  uint64_t total = 0;
  uint64_t passed = 0;
  uint64_t mismatches = 0;
  uint64_t leaks = 0;
  uint64_t cinfo_checked = 0;
  uint64_t accepted = 0;
  uint64_t rejected = 0;
  double elapsed_s = 0.0;
  std::array<uint64_t, 17> ex_tag_hits{};
  std::vector<Mismatch> sample_mismatches;

  void record_mismatch(const std::string& cid, const std::string& kind, const std::string& detail) {
    mismatches++;
    if (sample_mismatches.size() < 60) {
      sample_mismatches.push_back({name, cid, kind, detail});
    }
    if (mismatches <= 10) {
      fprintf(stderr, "[MISMATCH][%s][%s] %s: %s\n",
              name.c_str(), cid.c_str(), kind.c_str(), detail.c_str());
    }
  }
};

// ---- Multi-Slab C0MultiHeap Runtime Pool ----
struct FkPool {
  static constexpr size_t MAX_SLABS = 16;
  LkFkRuntimeBuf rt;
  void* slabs[MAX_SLABS]{};
  size_t slab_lens[MAX_SLABS]{};
  size_t num_slabs = 0;
  bool inited = false;
  uint64_t env_gen = 1;
  std::unordered_set<const void*> forced_iconsts;

  bool ensure_init() {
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

  bool add_slab(size_t bytes) {
    if (num_slabs >= MAX_SLABS) return false;
    void* p = mmap(nullptr, bytes, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return false;
    if (lk_fk_rt_add_slab(&rt, (uint64_t)(uintptr_t)p, (uint64_t)bytes) == 0ULL) {
      munmap(p, bytes);
      return false;
    }
    slabs[num_slabs] = p;
    slab_lens[num_slabs] = bytes;
    num_slabs++;
    return true;
  }

  ~FkPool() {
    if (inited) lk_fk_rt_destroy(&rt);
    for (size_t i = 0; i < num_slabs; i++) {
      if (slabs[i]) munmap(slabs[i], slab_lens[i]);
    }
  }

  static void force_itree_persistent(lean_object* tree) {
    if (!tree || lean_is_scalar(tree)) return;
    unsigned tag = lean_obj_tag(tree);
    if (tag == 1u || tag == 2u) {
      lean_object* cs = lean_ctor_get(tree, 2u);
      if (tag == 2u && cs && !lean_is_scalar(cs) && lean_obj_tag(cs) == LeanThunk) {
        cs = lean_thunk_get(cs);
        if (cs && !lean_is_scalar(cs)) lean_mark_persistent(cs);
      }
      if (cs && !lean_is_scalar(cs) && lean_obj_tag(cs) == LeanArray) {
        size_t n = lean_array_size(cs);
        for (size_t i = 0; i < n; i++) {
          force_itree_persistent(lean_array_get_core(cs, i));
        }
      }
    }
  }

  void prepare_upstream_env(lean_object* kenv) {
    if (!kenv || lean_is_scalar(kenv) || lean_obj_tag(kenv) != 0u ||
        lean_ctor_num_objs(kenv) < 4u) return;
    lean_object* cmap = lean_ctor_get(kenv, 0u);
    if (!cmap || lean_is_scalar(cmap) || lean_ctor_num_objs(cmap) < 2u) return;
    lean_object* iconsts = lean_ctor_get(cmap, 0u);
    if (iconsts && !lean_is_scalar(iconsts) && lean_ctor_num_objs(iconsts) >= 2u) {
      if (forced_iconsts.find(iconsts) == forced_iconsts.end()) {
        force_itree_persistent(lean_ctor_get(iconsts, 1u));
        lean_mark_persistent(iconsts);
        forced_iconsts.insert(iconsts);
      }
    }
    lean_object* local_map = lean_ctor_get(cmap, 1u);
    if (local_map && !lean_is_scalar(local_map) && !lean_is_persistent(local_map)) {
      lean_mark_persistent(local_map);
    }
  }

  uint64_t check_leaks(SuiteStats& st, const std::string& cid) {
    uint64_t live = lk_fk_rt_live_objs(&rt);
    if (live != 0ULL) {
      st.leaks += live;
      st.record_mismatch(cid, "LEAK", "live_objs=" + std::to_string(live));
    }
    return live;
  }
};

// ---- Lean Object Construction Helpers ----
namespace L {

static inline LObj nil() { return LObj(lean_box(0)); }

static inline LObj cons(const LObj& hd, const LObj& tl) {
  lean_object* c = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(c, 0u, hd.inc());
  lean_ctor_set(c, 1u, tl.inc());
  return LObj(c);
}

static inline LObj list(const std::vector<LObj>& xs) {
  LObj acc = nil();
  for (size_t i = xs.size(); i > 0; i--) {
    acc = cons(xs[i - 1], acc);
  }
  return acc;
}

static inline LObj mk_nat(uint64_t n) {
  return LObj(lean_uint64_to_nat(n));
}

static inline LObj mk_nat_dec(const char* s) {
  return LObj(lean_cstr_to_nat(s));
}

static inline LObj mk_str(const std::string& s) {
  return LObj(lean_mk_string_from_bytes(s.data(), s.size()));
}

static inline LObj nm(const char* s) {
  // Splits dotted names like "Nat.add" into Name.str chain
  LObj cur(lean_box(0));
  const char* p = s;
  while (*p) {
    const char* dot = strchr(p, '.');
    size_t len = dot ? (size_t)(dot - p) : strlen(p);
    lean_object* seg = lean_mk_string_from_bytes(p, len);
    cur = LObj(lean_name_mk_string(cur.release(), seg));
    if (!dot) break;
    p = dot + 1;
  }
  return cur;
}

static inline LObj nm_s(const std::string& s) { return nm(s.c_str()); }

static inline LObj lvl_zero() { return LObj(lean_box(0)); }
static inline LObj lvl_succ(const LObj& u) { return LObj(lean_level_mk_succ(u.inc())); }
static inline LObj lvl_one() { return lvl_succ(lvl_zero()); }
static inline LObj lvl_two() { return lvl_succ(lvl_one()); }
static inline LObj lvl_max(const LObj& u, const LObj& v) {
  return LObj(lean_level_mk_max(u.inc(), v.inc()));
}
static inline LObj lvl_imax(const LObj& u, const LObj& v) {
  return LObj(lean_level_mk_imax(u.inc(), v.inc()));
}
static inline LObj lvl_param(const char* s) { return LObj(lean_level_mk_param(nm(s).release())); }
static inline LObj lvl_mvar(const char* s) { return LObj(l_Lean_mkLevelMVar(nm(s).release())); }

static inline LObj bvar(uint64_t i) { return LObj(lean_expr_mk_bvar(mk_nat(i).release())); }
static inline LObj fvar(const char* s) { return LObj(lean_expr_mk_fvar(nm(s).release())); }
static inline LObj mvar(const char* s) { return LObj(l_Lean_mkMVar(nm(s).release())); }
static inline LObj sort(const LObj& u) { return LObj(lean_expr_mk_sort(u.inc())); }
static inline LObj prop() { return sort(lvl_zero()); }
static inline LObj type0() { return sort(lvl_one()); }
static inline LObj type1() { return sort(lvl_two()); }

static inline LObj cnst(const char* s, const std::vector<LObj>& lvls = {}) {
  return LObj(lean_expr_mk_const(nm(s).release(), list(lvls).release()));
}
static inline LObj cnst_s(const std::string& s, const std::vector<LObj>& lvls = {}) {
  return cnst(s.c_str(), lvls);
}

static inline LObj app(const LObj& f, const LObj& a) {
  return LObj(lean_expr_mk_app(f.inc(), a.inc()));
}
static inline LObj appn(const LObj& f, const std::vector<LObj>& args) {
  LObj cur = f;
  for (const auto& a : args) cur = app(cur, a);
  return cur;
}

static inline LObj lam(const char* n, const LObj& d, const LObj& b, uint8_t bi = 0) {
  return LObj(lean_expr_mk_lambda(nm(n).release(), d.inc(), b.inc(), bi));
}
static inline LObj pi(const char* n, const LObj& d, const LObj& b, uint8_t bi = 0) {
  return LObj(lean_expr_mk_forall(nm(n).release(), d.inc(), b.inc(), bi));
}
static inline LObj arrow(const LObj& a, const LObj& b) {
  return pi("_", a, b, 0);
}
static inline LObj letE(const char* n, const LObj& t, const LObj& v, const LObj& b, uint8_t nondep = 0) {
  return LObj(lean_expr_mk_let(nm(n).release(), t.inc(), v.inc(), b.inc(), nondep));
}
static inline LObj lit_nat(const LObj& n) {
  lean_object* lit = lean_alloc_ctor(0u, 1u, 0u);
  lean_ctor_set(lit, 0u, n.inc());
  return LObj(lean_expr_mk_lit(lit));
}
static inline LObj lit_nat_u64(uint64_t n) { return lit_nat(mk_nat(n)); }
static inline LObj lit_nat_dec(const char* s) { return lit_nat(mk_nat_dec(s)); }
static inline LObj lit_str(const std::string& s) {
  lean_object* lit = lean_alloc_ctor(1u, 1u, 0u);
  lean_ctor_set(lit, 0u, mk_str(s).release());
  return LObj(lean_expr_mk_lit(lit));
}
static inline LObj proj(const char* sname, uint64_t idx, const LObj& e) {
  return LObj(lean_expr_mk_proj(nm(sname).release(), mk_nat(idx).release(), e.inc()));
}
static inline LObj proj_nat(const char* sname, const LObj& idx_nat, const LObj& e) {
  return LObj(lean_expr_mk_proj(nm(sname).release(), idx_nat.inc(), e.inc()));
}
static inline LObj mdata_empty(const LObj& e) {
  return LObj(lean_expr_mk_mdata(lean_box(0), e.inc()));
}

// ReducibilityHints: opaque = box(0), abbrev = box(1), regular(h) = ctor(2, 0, 4)
static inline LObj hints_opaque() { return LObj(lean_box(0)); }
static inline LObj hints_abbrev() { return LObj(lean_box(1)); }
static inline LObj hints_regular(uint32_t h) {
  lean_object* o = lean_alloc_ctor(2u, 0u, 4u);
  lean_ctor_set_uint32(o, 0u, h);
  return LObj(o);
}

// Declaration builders
static inline LObj mk_cval(const std::string& name, const std::vector<LObj>& lps, const LObj& ty) {
  lean_object* cv = lean_alloc_ctor(0u, 3u, 0u);
  lean_ctor_set(cv, 0u, nm_s(name).release());
  lean_ctor_set(cv, 1u, list(lps).release());
  lean_ctor_set(cv, 2u, ty.inc());
  return LObj(cv);
}

static inline LObj decl_axiom(const std::string& name, const std::vector<LObj>& lps,
                              const LObj& ty, bool is_unsafe = false) {
  lean_object* av = lean_mk_axiom_val(
      nm_s(name).release(), list(lps).release(), ty.inc(), is_unsafe ? 1u : 0u);
  lean_object* d = lean_alloc_ctor(0u /* axiomDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, av);
  return LObj(d);
}

static inline LObj mk_defn_val(const std::string& name, const std::vector<LObj>& lps,
                               const LObj& ty, const LObj& val, const LObj& hints,
                               uint8_t safety, const std::vector<LObj>& all_nms) {
  return LObj(lean_mk_definition_val(
      nm_s(name).release(), list(lps).release(), ty.inc(), val.inc(),
      hints.inc(), safety, list(all_nms).release()));
}

static inline LObj decl_defn(const std::string& name, const std::vector<LObj>& lps,
                             const LObj& ty, const LObj& val,
                             const LObj& hints = hints_regular(1),
                             uint8_t safety = 1 /* safe */) {
  LObj dv = mk_defn_val(name, lps, ty, val, hints, safety, {nm_s(name)});
  lean_object* d = lean_alloc_ctor(1u /* defnDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, dv.release());
  return LObj(d);
}

static inline LObj decl_thm(const std::string& name, const std::vector<LObj>& lps,
                            const LObj& ty, const LObj& val) {
  LObj cv = mk_cval(name, lps, ty);
  lean_object* tv = lean_alloc_ctor(0u, 3u, 0u);
  lean_ctor_set(tv, 0u, cv.release());
  lean_ctor_set(tv, 1u, val.inc());
  lean_ctor_set(tv, 2u, list({nm_s(name)}).release());
  lean_object* d = lean_alloc_ctor(2u /* thmDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, tv);
  return LObj(d);
}

static inline LObj decl_opaque(const std::string& name, const std::vector<LObj>& lps,
                               const LObj& ty, const LObj& val, bool is_unsafe = false) {
  LObj cv = mk_cval(name, lps, ty);
  lean_object* ov = lean_alloc_ctor(0u, 3u, 1u);
  lean_ctor_set(ov, 0u, cv.release());
  lean_ctor_set(ov, 1u, val.inc());
  lean_ctor_set(ov, 2u, list({nm_s(name)}).release());
  lean_ctor_set_uint8(ov, 3u * sizeof(void*), is_unsafe ? 1u : 0u);
  lean_object* d = lean_alloc_ctor(3u /* opaqueDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, ov);
  return LObj(d);
}

static inline LObj decl_quot() { return LObj(lean_box(4u)); }

static inline LObj decl_mutual(const std::vector<LObj>& dvals) {
  lean_object* d = lean_alloc_ctor(5u /* mutualDefnDecl */, 1u, 0u);
  lean_ctor_set(d, 0u, list(dvals).release());
  return LObj(d);
}

static inline LObj mk_ctor(const std::string& name, const LObj& ty) {
  lean_object* c = lean_alloc_ctor(0u, 2u, 0u);
  lean_ctor_set(c, 0u, nm_s(name).release());
  lean_ctor_set(c, 1u, ty.inc());
  return LObj(c);
}

static inline LObj mk_ind_type(const std::string& name, const LObj& ty,
                               const std::vector<LObj>& ctors,
                               bool is_impred = false, bool is_k = false,
                               bool has_proj = false, bool has_eta = false,
                               bool has_large_elim = false) {
  return LObj(lean_mk_inductive_type(
      nm_s(name).release(), ty.inc(), list(ctors).release(),
      is_impred ? 1u : 0u, is_k ? 1u : 0u, has_proj ? 1u : 0u,
      has_eta ? 1u : 0u, has_large_elim ? 1u : 0u));
}

static inline LObj decl_induct(const std::vector<LObj>& lps, uint64_t nparams,
                               const std::vector<LObj>& types, bool is_unsafe = false) {
  return LObj(lean_mk_inductive_decl(
      list(lps).release(), mk_nat(nparams).release(),
      list(types).release(), is_unsafe ? 1u : 0u));
}

} // namespace L

// ---- Environment Helpers ----
static inline LObj kenv_of_env(const LObj& lean_env) {
  lean_object* task = lean_ctor_get(lean_env.get(), 2u);
  lean_inc(task);
  return LObj(lean_task_get_own(task));
}

static inline LObj load_init_env(const char* sysroot, const std::vector<const char*>& mod_names) {
  lean_object* sp_res = l_Lean_initSearchPath(L::mk_str(sysroot).release(), lean_box(0));
  if (lean_io_result_is_error(sp_res)) {
    lean_io_result_show_error(sp_res);
    lean_dec(sp_res);
    abort();
  }
  lean_dec(sp_res);

  lean_object* arr = lean_alloc_array(mod_names.size(), mod_names.size());
  for (size_t i = 0; i < mod_names.size(); i++) {
    lean_object* imp = lean_alloc_ctor(0u, 1u, 3u);
    lean_ctor_set(imp, 0u, L::nm(mod_names[i]).release());
    lean_ctor_set_uint8(imp, sizeof(void*) + 0u, 0u); // importAll = false
    lean_ctor_set_uint8(imp, sizeof(void*) + 1u, 1u); // isExported = true
    lean_ctor_set_uint8(imp, sizeof(void*) + 2u, 0u); // isMeta = false
    lean_array_set_core(arr, i, imp);
  }
  lean_object* plugins = lean_alloc_array(0, 0);
  lean_object* opts = lean_options_get_empty(lean_box(0));
  lean_object* res = l_Lean_importModules(
      arr, opts, 0u /* trustLevel */,
      plugins, 0u /* leakEnv */, 0u /* loadExts */,
      2u /* OLeanLevel.private */, lean_box(1) /* NameMap.empty = DTreeMap.Impl.leaf = box(1) */);
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec(res);
    abort();
  }
  LObj env(lean_ctor_get(res, 0u));
  lean_inc(env.get());
  lean_dec(res);
  return env;
}

static inline LObj make_empty_env() {
  lean_object* res = l_Lean_mkEmptyEnvironment(0u);
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec(res);
    abort();
  }
  LObj env(lean_ctor_get(res, 0u));
  lean_inc(env.get());
  lean_dec(res);
  return env;
}

// ---- Strict Structural ConstantInfo Comparator (exact 1:1 parity) ----
static inline bool cmp_name_list_c0(uint64_t a, uint64_t b) {
  while ((a & 1ULL) == 0ULL && (b & 1ULL) == 0ULL) {
    if (lk_name_eq(nullptr, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 1u) return false;
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL);
}

static inline bool cmp_hints_c0(uint64_t a, uint64_t b) {
  if (a == b) return true;
  if (((a & 1ULL) != 0ULL) || ((b & 1ULL) != 0ULL)) return false;
  if (lk_obj_tag(a) != lk_obj_tag(b)) return false;
  if (lk_obj_tag(a) == 2u) {
    uint32_t ha = *(const uint32_t*)((const uint8_t*)(uintptr_t)a + 8u);
    uint32_t hb = *(const uint32_t*)((const uint8_t*)(uintptr_t)b + 8u);
    return ha == hb;
  }
  return true;
}

static inline bool cmp_cinfo_exact(void* rt, uint64_t ours, uint64_t up, std::string& diff_out) {
  if (ours == 0ULL || up == 0ULL) { diff_out = "null cinfo"; return false; }
  uint32_t k = lk_cinfo_kind(ours);
  if (k != lk_cinfo_kind(up)) {
    diff_out = "kind " + std::to_string(k) + " vs " + std::to_string(lk_cinfo_kind(up));
    return false;
  }
  uint64_t ov = lk_cinfo_val(ours), uv = lk_cinfo_val(up);
  if (lk_name_eq(nullptr, lk_ctor_get(lk_ctor_get(ov, 0u), 0u),
                 lk_ctor_get(lk_ctor_get(uv, 0u), 0u)) != 1u) {
    diff_out = "name mismatch";
    return false;
  }
  if (!cmp_name_list_c0(lk_cinfo_lparams(ours), lk_cinfo_lparams(up))) {
    diff_out = "lparams mismatch";
    return false;
  }
  if (lk_fk_expr_equal(rt, lk_cinfo_type(ours), lk_cinfo_type(up)) != 1u) {
    diff_out = "type mismatch (kind=" + std::to_string(k) + ")";
    return false;
  }
  if (k == 0u) {
    if (lk_ax_val_is_unsafe(ov) != lk_ax_val_is_unsafe(uv)) { diff_out = "ax isUnsafe"; return false; }
    return true;
  } else if (k == 1u) {
    if (lk_defn_val_safety(ov) != lk_defn_val_safety(uv)) { diff_out = "defn safety"; return false; }
    if (lk_fk_expr_equal(rt, lk_defn_val_value(ov), lk_defn_val_value(uv)) != 1u) { diff_out = "defn value"; return false; }
    if (!cmp_hints_c0(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u))) { diff_out = "defn hints"; return false; }
    if (!cmp_name_list_c0(lk_ctor_get(ov, 3u), lk_ctor_get(uv, 3u))) { diff_out = "defn all"; return false; }
    return true;
  } else if (k == 2u) {
    if (lk_fk_expr_equal(rt, lk_thm_val_value(ov), lk_thm_val_value(uv)) != 1u) { diff_out = "thm value"; return false; }
    if (!cmp_name_list_c0(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u))) { diff_out = "thm all"; return false; }
    return true;
  } else if (k == 3u) {
    uint8_t o_u = *(const uint8_t*)((const uint8_t*)(uintptr_t)ov + 32u);
    uint8_t u_u = *(const uint8_t*)((const uint8_t*)(uintptr_t)uv + 32u);
    if (o_u != u_u) { diff_out = "opaque isUnsafe"; return false; }
    if (lk_fk_expr_equal(rt, lk_opaque_val_value(ov), lk_opaque_val_value(uv)) != 1u) { diff_out = "opaque value"; return false; }
    if (!cmp_name_list_c0(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u))) { diff_out = "opaque all"; return false; }
    return true;
  } else if (k == 4u) {
    if (lk_quot_val_kind(ov) != lk_quot_val_kind(uv)) { diff_out = "quot kind"; return false; }
    return true;
  } else if (k == 5u) {
    auto chk = [&](const char* f, uint64_t a, uint64_t b) {
      if (a != b) { diff_out = std::string("induct.") + f + " " + std::to_string(a) + " vs " + std::to_string(b); return false; }
      return true;
    };
    return chk("nparams", lk_unbox(lk_induct_val_nparams(ov)), lk_unbox(lk_induct_val_nparams(uv))) &&
           chk("nindices", lk_unbox(lk_induct_val_nindices(ov)), lk_unbox(lk_induct_val_nindices(uv))) &&
           chk("nnested", lk_unbox(lk_induct_val_nnested(ov)), lk_unbox(lk_induct_val_nnested(uv))) &&
           chk("isRec", lk_induct_val_is_rec(ov), lk_induct_val_is_rec(uv)) &&
           chk("isUnsafe", lk_induct_val_is_unsafe(ov), lk_induct_val_is_unsafe(uv)) &&
           chk("isImpredicative", lk_induct_val_is_impredicative(ov), lk_induct_val_is_impredicative(uv)) &&
           chk("isK", lk_induct_val_is_k(ov), lk_induct_val_is_k(uv)) &&
           chk("hasProjections", lk_induct_val_has_projections(ov), lk_induct_val_has_projections(uv)) &&
           chk("hasEta", lk_induct_val_has_eta(ov), lk_induct_val_has_eta(uv)) &&
           chk("hasLargeElim", lk_induct_val_has_large_elim(ov), lk_induct_val_has_large_elim(uv)) &&
           (cmp_name_list_c0(lk_induct_val_all(ov), lk_induct_val_all(uv)) || (diff_out = "induct.all", false)) &&
           (cmp_name_list_c0(lk_induct_val_ctors(ov), lk_induct_val_ctors(uv)) || (diff_out = "induct.ctors", false));
  } else if (k == 6u) {
    if (lk_name_eq(nullptr, lk_ctor_val_induct(ov), lk_ctor_val_induct(uv)) != 1u) { diff_out = "ctor.induct"; return false; }
    if (lk_unbox(lk_ctor_val_cidx(ov)) != lk_unbox(lk_ctor_val_cidx(uv))) { diff_out = "ctor.cidx"; return false; }
    if (lk_unbox(lk_ctor_val_nparams(ov)) != lk_unbox(lk_ctor_val_nparams(uv))) { diff_out = "ctor.nparams"; return false; }
    if (lk_unbox(lk_ctor_val_nfields(ov)) != lk_unbox(lk_ctor_val_nfields(uv))) { diff_out = "ctor.nfields"; return false; }
    if (lk_ctor_val_is_unsafe(ov) != lk_ctor_val_is_unsafe(uv)) { diff_out = "ctor.isUnsafe"; return false; }
    return true;
  } else if (k == 7u) {
    if (lk_unbox(lk_rec_val_nparams(ov)) != lk_unbox(lk_rec_val_nparams(uv)) ||
        lk_unbox(lk_rec_val_nindices(ov)) != lk_unbox(lk_rec_val_nindices(uv)) ||
        lk_unbox(lk_rec_val_nmotives(ov)) != lk_unbox(lk_rec_val_nmotives(uv)) ||
        lk_unbox(lk_rec_val_nminors(ov)) != lk_unbox(lk_rec_val_nminors(uv)) ||
        lk_rec_val_k(ov) != lk_rec_val_k(uv) ||
        lk_rec_val_is_unsafe(ov) != lk_rec_val_is_unsafe(uv) ||
        !cmp_name_list_c0(lk_rec_val_all(ov), lk_rec_val_all(uv))) {
      diff_out = "rec header mismatch";
      return false;
    }
    uint64_t r1 = lk_rec_val_rules(ov), r2 = lk_rec_val_rules(uv);
    while ((r1 & 1ULL) == 0ULL && (r2 & 1ULL) == 0ULL) {
      uint64_t x1 = lk_ctor_get(r1, 0u), x2 = lk_ctor_get(r2, 0u);
      if (lk_name_eq(nullptr, lk_rec_rule_ctor(x1), lk_rec_rule_ctor(x2)) != 1u ||
          lk_unbox(lk_rec_rule_nfields(x1)) != lk_unbox(lk_rec_rule_nfields(x2)) ||
          lk_fk_expr_equal(rt, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2)) != 1u) {
        diff_out = "rec rule mismatch";
        return false;
      }
      r1 = lk_ctor_get(r1, 1u);
      r2 = lk_ctor_get(r2, 1u);
    }
    if (!((r1 & 1ULL) != 0ULL && (r2 & 1ULL) != 0ULL)) { diff_out = "rec rules len"; return false; }
    return true;
  }
  diff_out = "unknown cinfo kind";
  return false;
}

// PersistentHashMap node count for symmetric cardinality parity
static inline uint64_t phm_count_node(lean_object* node) {
  if (!node || lean_is_scalar(node)) return 0ULL;
  unsigned tag = lean_obj_tag(node);
  if (tag == 1u) return (uint64_t)lean_array_size(lean_ctor_get(node, 0u));
  if (tag != 0u) return 0ULL;
  lean_object* arr = lean_ctor_get(node, 0u);
  size_t n = lean_array_size(arr);
  uint64_t cnt = 0;
  for (size_t i = 0; i < n; i++) {
    lean_object* e = lean_array_get_core(arr, i);
    if (lean_is_scalar(e)) continue;
    unsigned et = lean_obj_tag(e);
    if (et == 0u) cnt += 1;
    else if (et == 1u) cnt += phm_count_node(lean_ctor_get(e, 0u));
  }
  return cnt;
}

static inline int64_t phm_count_delta(lean_object* after, lean_object* before) {
  if (after == before) return 0;
  if (!before || lean_is_scalar(before)) return (int64_t)phm_count_node(after);
  if (!after || lean_is_scalar(after)) return -(int64_t)phm_count_node(before);
  if (lean_obj_tag(after) == 0u && lean_obj_tag(before) == 0u) {
    lean_object* aa = lean_ctor_get(after, 0u);
    lean_object* ba = lean_ctor_get(before, 0u);
    if (aa == ba) return 0;
    size_t na = lean_array_size(aa), nb = lean_array_size(ba);
    if (na == nb) {
      int64_t d = 0;
      for (size_t i = 0; i < na; i++) {
        lean_object* ae = lean_array_get_core(aa, i);
        lean_object* be = lean_array_get_core(ba, i);
        if (ae == be) continue;
        if (!lean_is_scalar(ae) && !lean_is_scalar(be) &&
            lean_obj_tag(ae) == 1u && lean_obj_tag(be) == 1u) {
          d += phm_count_delta(lean_ctor_get(ae, 0u), lean_ctor_get(be, 0u));
          continue;
        }
        int64_t ca = lean_is_scalar(ae) ? 0
            : (lean_obj_tag(ae) == 0u ? 1 : (lean_obj_tag(ae) == 1u ? (int64_t)phm_count_node(lean_ctor_get(ae, 0u)) : 0));
        int64_t cb = lean_is_scalar(be) ? 0
            : (lean_obj_tag(be) == 0u ? 1 : (lean_obj_tag(be) == 1u ? (int64_t)phm_count_node(lean_ctor_get(be, 0u)) : 0));
        d += (ca - cb);
      }
      return d;
    }
  }
  return (int64_t)phm_count_node(after) - (int64_t)phm_count_node(before);
}

// Convert C0 Name (inside our runtime) back to temporary Lean Name for lean_environment_find
static inline LObj c0_name_to_lean(uint64_t n) {
  if ((n & 1ULL) != 0ULL) return LObj(lean_box(0));
  uint32_t tag = lk_obj_tag(n);
  LObj pre = c0_name_to_lean(lk_ctor_get(n, 0u));
  if (tag == 1u /* str */) {
    uint64_t s = lk_ctor_get(n, 1u);
    size_t sz = lean_string_size((lean_object*)(uintptr_t)s);
    lean_object* ls = lean_mk_string_from_bytes((const char*)(uintptr_t)s + 32u, sz > 0 ? sz - 1 : 0);
    return LObj(lean_name_mk_string(pre.release(), ls));
  } else if (tag == 2u /* num */) {
    uint64_t k = lk_ctor_get(n, 1u);
    LObj kn = ((k & 1ULL) != 0ULL) ? L::mk_nat(lk_unbox(k)) : L::mk_nat(0);
    return LObj(lean_name_mk_numeral(pre.release(), kn.release()));
  }
  return LObj(lean_box(0));
}

// ---- Core Differential `add_decl` Oracle ----
// Runs BOTH our ELF64 `lk_fk_add_decl_lim` AND upstream `lean_add_decl` on `kenv` + `decl`.
// Checks: verdict parity, exact `ConstantInfo` + cardinality + `quotInit` parity when accepted,
// exact `Kernel.Exception` tag parity when rejected, and `live_objs == 0`.
// Returns upstream new `kenv` wrapped in `LObj` if accepted (and `out_ok = true`), else empty `LObj`.
static inline LObj diff_add_decl(
    FkPool& pool, SuiteStats& st, const std::string& cid,
    const LObj& kenv, const LObj& decl,
    size_t max_hb = 0, size_t max_rec_depth = 1024,
    lean_object* cancel_tk = nullptr,
    bool* out_ok = nullptr, unsigned* out_ex_tag = nullptr,
    bool check_ex_tag = true) {
  st.total++;
  pool.prepare_upstream_env(kenv.get());
  void* rt = &pool.rt;

  LkFkEnvBuf lk_env_buf;
  LkFkTcStateBuf tc_st_buf;
  memset(&lk_env_buf, 0, sizeof(lk_env_buf));
  memset(&tc_st_buf, 0, sizeof(tc_st_buf));
  lk_fk_env_init(&lk_env_buf, 0u);
  lk_fk_env_attach_upstream(&lk_env_buf, (uint64_t)(uintptr_t)kenv.get(), ++pool.env_gen);
  if (lk_fk_tc_state_init(&tc_st_buf, rt, &lk_env_buf) == 0u) {
    lk_fk_env_destroy(rt, &lk_env_buf);
    st.record_mismatch(cid, "INIT_FAIL", "lk_fk_tc_state_init returned 0");
    return LObj();
  }
  uint64_t imp_decl = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)decl.get());
  if (imp_decl == 0ULL) {
    lk_fk_tc_state_destroy(&tc_st_buf);
    lk_fk_env_destroy(rt, &lk_env_buf);
    st.record_mismatch(cid, "IMPORT_FAIL", "lk_fk_import_obj returned 0");
    return LObj();
  }
  uint64_t fuel_lim = (max_hb == 0u) ? 0ULL
      : ((max_hb > UINT64_MAX / 1000ULL) ? UINT64_MAX : (uint64_t)max_hb * 1000ULL);
  bool cancelled = false;
  if (cancel_tk && !lean_is_scalar(cancel_tk) && lean_obj_tag(cancel_tk) == 1u) {
    lean_object* tk = lean_ctor_get(cancel_tk, 0u);
    if (tk && !lean_is_scalar(tk)) {
      lean_inc(tk);
      cancelled = (lean_io_cancel_token_is_set(tk) != 0u);
    }
  }
  uint32_t our_rc = cancelled ? 17u /* LK_ERR_INTERRUPTED -> tag 16 */
      : lk_fk_add_decl_lim(
          &tc_st_buf, imp_decl, 1u, (uint64_t)max_rec_depth, fuel_lim, nullptr);

  bool up_quot_before =
      lean_ctor_get_uint8(kenv.get(), lean_ctor_num_objs(kenv.get()) * sizeof(void*)) != 0u;
  lean_object* map2_before = lean_ctor_get(lean_ctor_get(kenv.get(), 0u), 1u);
  lean_inc(map2_before);

  lean_object* ctk = cancel_tk ? cancel_tk : lean_box(0);
  LObj up_res(lean_add_decl(kenv.inc(), max_hb, max_rec_depth, decl.get(), ctk));
  bool up_ok = (!lean_is_scalar(up_res.get()) && lean_obj_tag(up_res.get()) == 1u);
  bool our_ok = (our_rc == 0u);
  bool case_ok = true;
  LObj new_kenv;

  if (up_ok != our_ok) {
    case_ok = false;
    unsigned up_tag = up_ok ? 255u : up_except_ex_tag(up_res.get());
    unsigned our_tag = our_ok ? 255u : lk_err_to_kex_tag(our_rc);
    char buf[256];
    snprintf(buf, sizeof(buf), "our_ok=%d(rc=%u,tag=%u:%s) vs up_ok=%d(tag=%u:%s)",
             (int)our_ok, our_rc, our_tag, kex_tag_name(our_tag),
             (int)up_ok, up_tag, kex_tag_name(up_tag));
    st.record_mismatch(cid, "VERDICT_MISMATCH", buf);
  } else if (our_ok) {
    st.accepted++;
    lean_object* up_new = lean_ctor_get(up_res.get(), 0u);
    lean_inc(up_new);
    new_kenv = LObj(up_new);
    LkFkEnv* lk_env = (LkFkEnv*)&lk_env_buf;
    bool up_quot_after =
        lean_ctor_get_uint8(up_new, lean_ctor_num_objs(up_new) * sizeof(void*)) != 0u;
    bool our_quot_after = ((lk_env->quot_init & 1u) != 0u) || up_quot_before;
    if (our_quot_after != up_quot_after) {
      case_ok = false;
      st.record_mismatch(cid, "QUOT_INIT_MISMATCH",
                         "ours=" + std::to_string(our_quot_after) + " up=" + std::to_string(up_quot_after));
    }
    lean_object* map2_after = lean_ctor_get(lean_ctor_get(up_new, 0u), 1u);
    int64_t up_added = phm_count_delta(map2_after, map2_before);
    uint64_t ours_added = 0;
    if (lk_env->entries && lk_env->cap > 0) {
      for (uint64_t i = 0; i < lk_env->cap; i++) {
        uint64_t st_i = lk_env->entries[i].state;
        if ((st_i & 3ULL) == 1ULL && (st_i & (1ULL << 33)) == 0ULL) {
          ours_added++;
          LObj nm_lean = c0_name_to_lean(lk_env->entries[i].name);
          LObj opt(lean_environment_find(new_kenv.inc(), nm_lean.inc()));
          if (!opt.get() || lean_is_scalar(opt.get()) || lean_obj_tag(opt.get()) != 1u) {
            case_ok = false;
            st.record_mismatch(cid, "MISSING_UP_CINFO", "ours added constant not in upstream");
            continue;
          }
          uint64_t up_ci = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lean_ctor_get(opt.get(), 0u));
          std::string diff;
          bool eq = (up_ci != 0ULL) && cmp_cinfo_exact(rt, lk_env->entries[i].cinfo, up_ci, diff);
          if (up_ci != 0ULL) lk_fk_dec(rt, up_ci);
          if (!eq) {
            case_ok = false;
            st.record_mismatch(cid, "CINFO_MISMATCH", diff);
          } else {
            st.cinfo_checked++;
          }
        }
      }
    }
    if ((int64_t)ours_added != up_added) {
      case_ok = false;
      st.record_mismatch(cid, "CARDINALITY_MISMATCH",
                         "ours=" + std::to_string(ours_added) + " up=" + std::to_string(up_added));
    }
  } else {
    st.rejected++;
    unsigned our_tag = lk_err_to_kex_tag(our_rc);
    unsigned up_tag = up_except_ex_tag(up_res.get());
    if (out_ex_tag) *out_ex_tag = up_tag;
    if (up_tag < 17u) st.ex_tag_hits[up_tag]++;
    if (check_ex_tag && our_tag != up_tag) {
      case_ok = false;
      char buf[256];
      snprintf(buf, sizeof(buf), "our_tag=%u(%s,rc=%u) vs up_tag=%u(%s)",
               our_tag, kex_tag_name(our_tag), our_rc, up_tag, kex_tag_name(up_tag));
      st.record_mismatch(cid, "EX_TAG_MISMATCH", buf);
    }
  }

  lean_dec(map2_before);
  lk_fk_tc_state_destroy(&tc_st_buf);
  lk_fk_env_destroy(rt, &lk_env_buf);
  lk_fk_dec(rt, imp_decl);
  if (pool.check_leaks(st, cid) != 0ULL) case_ok = false;
  if (case_ok) st.passed++;
  if (out_ok) *out_ok = up_ok;
  return new_kenv;
}

// Suite declarations
SuiteStats run_suite1_levels(FkPool& pool, uint64_t seed);
SuiteStats run_suite2_tc(FkPool& pool, const LObj& init_env, uint64_t seed);
SuiteStats run_suite3_inductive(FkPool& pool, const LObj& init_env, uint64_t seed);
SuiteStats run_suite4_exceptions_mutations(FkPool& pool, const LObj& init_env, uint64_t seed);
