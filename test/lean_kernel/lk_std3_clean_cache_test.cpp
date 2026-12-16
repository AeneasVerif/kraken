// Phase 2/3 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` / `T3-10` Adversarial
// Regressions & Latency Benchmark Harness (links directly against verified ELF64 `.o` objects
// + live Lean 4.38.0 `libleanshared.so` — zero PrintC, zero host-cc on verified kernel code!).

#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <string>
#include <vector>

#include "lk_full_kernel_abi.h"
#include "lk_std3_clean_hints.hpp"

static_assert(sizeof(LkFkEnv) == 64, "sizeof(LkFkEnv) must remain 64 B");
static_assert(sizeof(LkFkEnvEntry) == 32, "sizeof(LkFkEnvEntry) must remain 32 B");
static_assert(sizeof(LkFkHintBlock) == 32, "sizeof(LkFkHintBlock) must remain 32 B");

extern "C" {
void lean_initialize_runtime_module();
void lean_initialize();
void lean_init_task_manager();
void lean_finalize_task_manager();
void lean_io_mark_end_initialization();
}

static int g_failures = 0;

#define CHECK(cond, msg)                                                                   \
  do {                                                                                     \
    if (!(cond)) {                                                                         \
      fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));                    \
      g_failures++;                                                                        \
    }                                                                                      \
  } while (0)

static uint64_t now_ns() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* RAII wrapper for Lean 4 objects built with `libleanshared.so`. */
struct LObj {
  lean_object* p;
  explicit LObj(lean_object* o = nullptr) : p(o) {}
  ~LObj() {
    if (p) lean_dec(p);
  }
  LObj(const LObj&) = delete;
  LObj& operator=(const LObj&) = delete;
  LObj(LObj&& o) noexcept : p(o.p) { o.p = nullptr; }
  LObj& operator=(LObj&& o) noexcept {
    if (this != &o) {
      if (p) lean_dec(p);
      p = o.p;
      o.p = nullptr;
    }
    return *this;
  }
  lean_object* inc() const {
    if (p) lean_inc(p);
    return p;
  }
  lean_object* release() {
    lean_object* r = p;
    p = nullptr;
    return r;
  }
};

/* Minimal Lean 4 AST builders (exact Lean 4.38.0 constructor layouts). */
static lean_object* mk_nil() { return lean_box(0); }
static lean_object* mk_cons(lean_object* h, lean_object* t) {
  lean_object* c = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(c, 0, h);
  lean_ctor_set(c, 1, t);
  return c;
}
static lean_object* mk_list1(lean_object* a) { return mk_cons(a, mk_nil()); }
static lean_object* mk_list2(lean_object* a, lean_object* b) {
  return mk_cons(a, mk_cons(b, mk_nil()));
}

static uint64_t mix_hash(uint64_t h, uint64_t k) {
  uint64_t m = 0xc6a4a7935bd1e995ULL;
  k *= m;
  k ^= k >> 47;
  k *= m;
  h ^= k;
  h *= m;
  return h;
}
static uint64_t str_hash(const char* s) {
  uint64_t h = 11;
  for (const unsigned char* p = (const unsigned char*)s; *p; p++) h = mix_hash(h, *p);
  return h;
}
static uint64_t name_hash_val(lean_object* nm) {
  if (lean_is_scalar(nm)) return 1723ULL;
  return lean_ctor_get_uint64(nm, 2 * sizeof(void*));
}
static lean_object* mk_name_str(lean_object* pre, const char* s) {
  uint64_t h = mix_hash(name_hash_val(pre), str_hash(s));
  lean_object* o = lean_alloc_ctor(1, 2, 8);
  lean_ctor_set(o, 0, pre);
  lean_ctor_set(o, 1, lean_mk_string(s));
  lean_ctor_set_uint64(o, 2 * sizeof(void*), h);
  return o;
}
static lean_object* mk_n1(const char* s) { return mk_name_str(lean_box(0), s); }
static lean_object* mk_n2(const char* a, const char* b) { return mk_name_str(mk_n1(a), b); }

static uint64_t lvl_data(lean_object* l) {
  if (lean_is_scalar(l)) return 0ULL;
  unsigned tag = lean_obj_tag(l);
  unsigned nobjs = (tag == 1 || tag == 4 || tag == 5) ? 1u : 2u;
  return lean_ctor_get_uint64(l, nobjs * sizeof(void*));
}
static uint64_t pack_lvl_data(uint32_t h, uint32_t depth, bool has_mvar, bool has_param) {
  uint64_t d = (uint64_t)h;
  d |= ((uint64_t)(has_mvar ? 1u : 0u)) << 32;
  d |= ((uint64_t)(has_param ? 1u : 0u)) << 33;
  d |= ((uint64_t)(depth & 0xFFFFFFu)) << 40;
  return d;
}
static lean_object* mk_lvl_zero() { return lean_box(0); }
static lean_object* mk_lvl_succ(lean_object* u) {
  uint64_t ud = lvl_data(u);
  uint32_t h = (uint32_t)mix_hash(2243ULL, (uint32_t)ud);
  uint32_t dep = (uint32_t)((ud >> 40) + 1u);
  lean_object* o = lean_alloc_ctor(1, 1, 8);
  lean_ctor_set(o, 0, u);
  lean_ctor_set_uint64(o, sizeof(void*), pack_lvl_data(h, dep, (ud >> 32) & 1, (ud >> 33) & 1));
  return o;
}
static lean_object* mk_lvl_max(lean_object* u, lean_object* v) {
  uint64_t ud = lvl_data(u), vd = lvl_data(v);
  uint32_t h = (uint32_t)mix_hash(mix_hash(2251ULL, (uint32_t)ud), (uint32_t)vd);
  uint32_t du = (uint32_t)(ud >> 40), dv = (uint32_t)(vd >> 40);
  uint32_t dep = (du > dv ? du : dv) + 1u;
  lean_object* o = lean_alloc_ctor(2, 2, 8);
  lean_ctor_set(o, 0, u);
  lean_ctor_set(o, 1, v);
  lean_ctor_set_uint64(o, 2 * sizeof(void*),
                       pack_lvl_data(h, dep, ((ud | vd) >> 32) & 1, ((ud | vd) >> 33) & 1));
  return o;
}
static lean_object* mk_lvl_param(lean_object* nm) {
  uint32_t h = (uint32_t)mix_hash(2239ULL, name_hash_val(nm));
  lean_object* o = lean_alloc_ctor(4, 1, 8);
  lean_ctor_set(o, 0, nm);
  lean_ctor_set_uint64(o, sizeof(void*), pack_lvl_data(h, 0, false, true));
  return o;
}

static uint64_t expr_data(lean_object* e) {
  return lean_ctor_get_uint64(e, lean_ctor_num_objs(e) * sizeof(void*));
}
static uint64_t pack_expr_data(uint32_t h, uint32_t approx_d, bool has_fvar, bool has_emvar,
                               bool has_lmvar, bool has_lparam, uint32_t loose, uint8_t bi = 0) {
  uint64_t d = (uint64_t)h;
  d |= ((uint64_t)(approx_d & 0xFFu)) << 32;
  d |= ((uint64_t)(has_fvar ? 1u : 0u)) << 40;
  d |= ((uint64_t)(has_emvar ? 1u : 0u)) << 41;
  d |= ((uint64_t)(has_lmvar ? 1u : 0u)) << 42;
  d |= ((uint64_t)(has_lparam ? 1u : 0u)) << 43;
  d |= ((uint64_t)(loose & 0xFFFFFu)) << 44;
  (void)bi;
  return d;
}
static lean_object* mk_bvar(uint64_t idx) {
  lean_object* o = lean_alloc_ctor(0, 1, 8);
  lean_ctor_set(o, 0, lean_box(idx));
  lean_ctor_set_uint64(o, sizeof(void*),
                       pack_expr_data((uint32_t)mix_hash(7ULL, idx), 0, false, false, false, false,
                                      (uint32_t)(idx + 1)));
  return o;
}
static lean_object* mk_sort(lean_object* u) {
  uint64_t ud = lvl_data(u);
  lean_object* o = lean_alloc_ctor(3, 1, 8);
  lean_ctor_set(o, 0, u);
  lean_ctor_set_uint64(o, sizeof(void*),
                       pack_expr_data((uint32_t)mix_hash(13ULL, (uint32_t)ud), 0, false, false,
                                      (ud >> 32) & 1, (ud >> 33) & 1, 0));
  return o;
}
static lean_object* mk_const(lean_object* nm, lean_object* ls) {
  bool lm = false, lp = false;
  uint64_t h = mix_hash(17ULL, name_hash_val(nm));
  for (lean_object* cur = ls; !lean_is_scalar(cur); cur = lean_ctor_get(cur, 1)) {
    uint64_t ld = lvl_data(lean_ctor_get(cur, 0));
    h = mix_hash(h, (uint32_t)ld);
    lm |= ((ld >> 32) & 1) != 0;
    lp |= ((ld >> 33) & 1) != 0;
  }
  lean_object* o = lean_alloc_ctor(4, 2, 8);
  lean_ctor_set(o, 0, nm);
  lean_ctor_set(o, 1, ls);
  lean_ctor_set_uint64(o, 2 * sizeof(void*), pack_expr_data((uint32_t)h, 0, false, false, lm, lp, 0));
  return o;
}
static lean_object* mk_app(lean_object* fn, lean_object* arg) {
  uint64_t fd = expr_data(fn), ad = expr_data(arg);
  uint32_t dep = (uint32_t)(((fd >> 32) & 0xFFu) > ((ad >> 32) & 0xFFu) ? ((fd >> 32) & 0xFFu)
                                                                         : ((ad >> 32) & 0xFFu));
  if (dep < 255u) dep++;
  uint32_t l1 = (uint32_t)(fd >> 44), l2 = (uint32_t)(ad >> 44);
  uint32_t loose = l1 > l2 ? l1 : l2;
  uint64_t d = pack_expr_data((uint32_t)mix_hash(mix_hash(19ULL, (uint32_t)fd), (uint32_t)ad), dep,
                              ((fd | ad) >> 40) & 1, ((fd | ad) >> 41) & 1, ((fd | ad) >> 42) & 1,
                              ((fd | ad) >> 43) & 1, loose);
  lean_object* o = lean_alloc_ctor(5, 2, 8);
  lean_ctor_set(o, 0, fn);
  lean_ctor_set(o, 1, arg);
  lean_ctor_set_uint64(o, 2 * sizeof(void*), d);
  return o;
}
static lean_object* mk_lam_or_pi(unsigned tag, lean_object* bn, lean_object* ty, lean_object* bd,
                                 uint8_t bi = 0) {
  uint64_t td = expr_data(ty), bdd = expr_data(bd);
  uint32_t dep = (uint32_t)(((td >> 32) & 0xFFu) > ((bdd >> 32) & 0xFFu) ? ((td >> 32) & 0xFFu)
                                                                          : ((bdd >> 32) & 0xFFu));
  if (dep < 255u) dep++;
  uint32_t lt = (uint32_t)(td >> 44);
  uint32_t lb = (uint32_t)(bdd >> 44);
  if (lb > 0u) lb--;
  uint32_t loose = lt > lb ? lt : lb;
  uint64_t d = pack_expr_data(
      (uint32_t)mix_hash(mix_hash(tag == 6 ? 23ULL : 29ULL, (uint32_t)td), (uint32_t)bdd), dep,
      ((td | bdd) >> 40) & 1, ((td | bdd) >> 41) & 1, ((td | bdd) >> 42) & 1,
      ((td | bdd) >> 43) & 1, loose);
  lean_object* o = lean_alloc_ctor(tag, 3, 9);
  lean_ctor_set(o, 0, bn);
  lean_ctor_set(o, 1, ty);
  lean_ctor_set(o, 2, bd);
  lean_ctor_set_uint64(o, 3 * sizeof(void*), d);
  lean_ctor_set_uint8(o, 3 * sizeof(void*) + 8, bi);
  return o;
}
static lean_object* mk_lam(lean_object* bn, lean_object* ty, lean_object* bd, uint8_t bi = 0) {
  return mk_lam_or_pi(6, bn, ty, bd, bi);
}
static lean_object* mk_pi(lean_object* bn, lean_object* ty, lean_object* bd, uint8_t bi = 0) {
  return mk_lam_or_pi(7, bn, ty, bd, bi);
}
static lean_object* mk_nat_lit_expr(uint64_t n) {
  lean_object* lit = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(lit, 0, lean_box(n));
  lean_object* o = lean_alloc_ctor(9, 1, 8);
  lean_ctor_set(o, 0, lit);
  lean_ctor_set_uint64(o, sizeof(void*),
                       pack_expr_data((uint32_t)mix_hash(37ULL, n), 0, false, false, false, false, 0));
  return o;
}

static lean_object* mk_cval(lean_object* nm, lean_object* lps, lean_object* ty) {
  lean_object* o = lean_alloc_ctor(0, 3, 0);
  lean_ctor_set(o, 0, nm);
  lean_ctor_set(o, 1, lps);
  lean_ctor_set(o, 2, ty);
  return o;
}
static lean_object* mk_ax_decl(lean_object* nm, lean_object* lps, lean_object* ty,
                               bool is_unsafe = false) {
  lean_object* v = lean_alloc_ctor(0, 1, 1);
  lean_ctor_set(v, 0, mk_cval(nm, lps, ty));
  lean_ctor_set_uint8(v, sizeof(void*), is_unsafe ? 1u : 0u);
  lean_object* d = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(d, 0, v);
  return d;
}
static lean_object* mk_defn_decl(lean_object* nm, lean_object* lps, lean_object* ty,
                                 lean_object* val, uint8_t safety = 1u) {
  lean_inc(nm);
  lean_object* v = lean_alloc_ctor(0, 4, 1);
  lean_ctor_set(v, 0, mk_cval(nm, lps, ty));
  lean_ctor_set(v, 1, val);
  lean_ctor_set(v, 2, lean_box(1)); // ReducibilityHints.abbrev
  lean_ctor_set(v, 3, mk_list1(nm));
  lean_ctor_set_uint8(v, 4 * sizeof(void*), safety);
  lean_object* d = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(d, 0, v);
  return d;
}
static lean_object* mk_thm_decl(lean_object* nm, lean_object* lps, lean_object* ty,
                                lean_object* val) {
  lean_inc(nm);
  lean_object* v = lean_alloc_ctor(0, 3, 0);
  lean_ctor_set(v, 0, mk_cval(nm, lps, ty));
  lean_ctor_set(v, 1, val);
  lean_ctor_set(v, 2, mk_list1(nm));
  lean_object* d = lean_alloc_ctor(2, 1, 0);
  lean_ctor_set(d, 0, v);
  return d;
}
static lean_object* mk_opaque_decl(lean_object* nm, lean_object* lps, lean_object* ty,
                                   lean_object* val, bool is_unsafe = false) {
  lean_inc(nm);
  lean_object* v = lean_alloc_ctor(0, 3, 1);
  lean_ctor_set(v, 0, mk_cval(nm, lps, ty));
  lean_ctor_set(v, 1, val);
  lean_ctor_set(v, 2, mk_list1(nm));
  lean_ctor_set_uint8(v, 3 * sizeof(void*), is_unsafe ? 1u : 0u);
  lean_object* d = lean_alloc_ctor(3, 1, 0);
  lean_ctor_set(d, 0, v);
  return d;
}
static lean_object* mk_ctor_decl(lean_object* nm, lean_object* ty) {
  lean_object* c = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(c, 0, nm);
  lean_ctor_set(c, 1, ty);
  return c;
}
static lean_object* mk_ind_type(lean_object* nm, lean_object* ty, lean_object* ctors) {
  /* Lean 4.38.0 InductiveType: 3 objs + 5 scalar bytes (all 0 for fresh decl). */
  lean_object* o = lean_alloc_ctor(0, 3, 5);
  lean_ctor_set(o, 0, nm);
  lean_ctor_set(o, 1, ty);
  lean_ctor_set(o, 2, ctors);
  for (unsigned i = 0; i < 5u; i++) lean_ctor_set_uint8(o, 3 * sizeof(void*) + i, 0u);
  return o;
}
static lean_object* mk_ind_decl(lean_object* lps, uint64_t nparams, lean_object* types,
                                bool is_unsafe = false) {
  lean_object* d = lean_alloc_ctor(6, 3, 1);
  lean_ctor_set(d, 0, lps);
  lean_ctor_set(d, 1, lean_box(nparams));
  lean_ctor_set(d, 2, types);
  lean_ctor_set_uint8(d, 3 * sizeof(void*), is_unsafe ? 1u : 0u);
  return d;
}

/* Helper runtime bundle owning a 64 MB slab. */
struct LkTestRt {
  LkFkRtBuf rt;
  void* slab;
  static constexpr size_t SLAB_SZ = 64u * 1024u * 1024u;
  LkTestRt() : slab(nullptr) {
    memset(&rt, 0, sizeof(rt));
    lk_fk_rt_init(&rt);
    slab = aligned_alloc(4096, SLAB_SZ);
    if (!slab) abort();
    if (lk_fk_rt_add_slab(&rt, (uint64_t)(uintptr_t)slab, SLAB_SZ) == 0ULL) abort();
  }
  ~LkTestRt() {
    lk_fk_rt_destroy(&rt);
    if (slab) free(slab);
  }
  uint64_t imp(lean_object* o) { return lk_fk_import_obj(&rt, (uint64_t)(uintptr_t)o); }
  uint32_t add_decl(LkFkTcStateBuf* st, lean_object* decl, uint32_t check = 1u) {
    uint64_t d = imp(decl);
    uint32_t rc = lk_fk_add_decl_lim(st, d, check, 2048ULL, 1000000ULL, nullptr);
    lk_fk_dec(&rt, d);
    return rc;
  }
  bool is_clean(LkFkEnvBuf* env, const char* n1, const char* n2 = nullptr) {
    LObj ln(n2 ? mk_n2(n1, n2) : mk_n1(n1));
    uint64_t nm = imp(ln.p);
    uint32_t r = lk_env_is_entry_clean(nullptr, env, nm);
    lk_fk_dec(&rt, nm);
    return r != 0u;
  }
};

/* Build standard base prelude declarations (`False`, `True`, `Eq`, `Iff`, `Nonempty`, `Quot`,
 * canonical `std3` axioms `propext`, `Quot.sound`, `Classical.choice`). */
static void add_std_prelude(LkTestRt& tr, LkFkTcStateBuf* st) {
  // inductive False : Prop
  {
    LObj d(mk_ind_decl(mk_nil(), 0, mk_list1(mk_ind_type(mk_n1("False"), mk_sort(mk_lvl_zero()), mk_nil()))));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add False");
  }
  // inductive True : Prop | intro : True
  {
    LObj c(mk_ctor_decl(mk_n2("True", "intro"), mk_const(mk_n1("True"), mk_nil())));
    LObj d(mk_ind_decl(mk_nil(), 0,
                       mk_list1(mk_ind_type(mk_n1("True"), mk_sort(mk_lvl_zero()), mk_list1(c.release())))));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add True");
  }
  // inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a
  {
    lean_object* u = mk_n1("u");
    lean_object* lu = mk_lvl_param(u);
    lean_inc(u);
    lean_object* eq_ty = mk_pi(
        mk_n1("α"), mk_sort(lu),
        mk_pi(mk_n1("a"), mk_bvar(0), mk_pi(mk_n1("b"), mk_bvar(1), mk_sort(mk_lvl_zero()))), 1);
    lean_inc(u);
    lean_object* eq_c = mk_const(mk_n1("Eq"), mk_list1(mk_lvl_param(u)));
    lean_object* refl_ty = mk_pi(
        mk_n1("α"), mk_sort(mk_lvl_param(u)),
        mk_pi(mk_n1("a"), mk_bvar(0),
              mk_app(mk_app(mk_app(eq_c, mk_bvar(1)), mk_bvar(0)), mk_bvar(0))),
        1);
    lean_object* c = mk_ctor_decl(mk_n2("Eq", "refl"), refl_ty);
    LObj d(mk_ind_decl(mk_list1(mk_n1("u")), 2,
                       mk_list1(mk_ind_type(mk_n1("Eq"), eq_ty, mk_list1(c)))));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add Eq");
  }
  // inductive Iff (a b : Prop) : Prop | intro : (a → b) → (b → a) → Iff a b
  {
    lean_object* iff_ty =
        mk_pi(mk_n1("a"), mk_sort(mk_lvl_zero()),
              mk_pi(mk_n1("b"), mk_sort(mk_lvl_zero()), mk_sort(mk_lvl_zero())));
    lean_object* intro_ty = mk_pi(
        mk_n1("a"), mk_sort(mk_lvl_zero()),
        mk_pi(mk_n1("b"), mk_sort(mk_lvl_zero()),
              mk_pi(mk_n1("mp"), mk_pi(mk_n1("h"), mk_bvar(1), mk_bvar(1)),
                    mk_pi(mk_n1("mpr"), mk_pi(mk_n1("h"), mk_bvar(1), mk_bvar(3)),
                          mk_app(mk_app(mk_const(mk_n1("Iff"), mk_nil()), mk_bvar(3)),
                                 mk_bvar(2))))));
    lean_object* c = mk_ctor_decl(mk_n2("Iff", "intro"), intro_ty);
    LObj d(mk_ind_decl(mk_nil(), 2, mk_list1(mk_ind_type(mk_n1("Iff"), iff_ty, mk_list1(c)))));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add Iff");
  }
  // inductive Nonempty.{u} (α : Sort u) : Prop | intro : α → Nonempty α
  {
    lean_object* ne_ty = mk_pi(mk_n1("α"), mk_sort(mk_lvl_param(mk_n1("u"))), mk_sort(mk_lvl_zero()));
    lean_object* intro_ty = mk_pi(
        mk_n1("α"), mk_sort(mk_lvl_param(mk_n1("u"))),
        mk_pi(mk_n1("val"), mk_bvar(0),
              mk_app(mk_const(mk_n1("Nonempty"), mk_list1(mk_lvl_param(mk_n1("u")))), mk_bvar(1))));
    lean_object* c = mk_ctor_decl(mk_n2("Nonempty", "intro"), intro_ty);
    LObj d(mk_ind_decl(mk_list1(mk_n1("u")), 1,
                       mk_list1(mk_ind_type(mk_n1("Nonempty"), ne_ty, mk_list1(c)))));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add Nonempty");
  }
  // quotDecl
  {
    uint32_t rc = lk_fk_add_decl_lim(st, 9ULL /* LK_DECL_QUOT */, 1u, 2048ULL, 1000000ULL, nullptr);
    CHECK(rc == 0u, "add Quot");
  }
  // axiom propext : ∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b
  {
    lean_object* pty = mk_pi(
        mk_n1("a"), mk_sort(mk_lvl_zero()),
        mk_pi(mk_n1("b"), mk_sort(mk_lvl_zero()),
              mk_pi(mk_n1("h"),
                    mk_app(mk_app(mk_const(mk_n1("Iff"), mk_nil()), mk_bvar(1)), mk_bvar(0)),
                    mk_app(mk_app(mk_app(mk_const(mk_n1("Eq"), mk_list1(mk_lvl_succ(mk_lvl_zero()))),
                                         mk_sort(mk_lvl_zero())),
                                  mk_bvar(2)),
                           mk_bvar(1)))));
    LObj d(mk_ax_decl(mk_n1("propext"), mk_nil(), pty));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add propext");
  }
  // axiom Quot.sound.{u}
  {
    lean_object* r_ty = mk_pi(mk_n1("a"), mk_bvar(0), mk_pi(mk_n1("b"), mk_bvar(1), mk_sort(mk_lvl_zero())));
    lean_object* q_ty = mk_app(mk_app(mk_const(mk_n1("Quot"), mk_list1(mk_lvl_param(mk_n1("u")))),
                                      mk_bvar(4)),
                               mk_bvar(3));
    lean_object* mk_a = mk_app(
        mk_app(mk_app(mk_const(mk_n2("Quot", "mk"), mk_list1(mk_lvl_param(mk_n1("u")))), mk_bvar(4)),
               mk_bvar(3)),
        mk_bvar(2));
    lean_object* mk_b = mk_app(
        mk_app(mk_app(mk_const(mk_n2("Quot", "mk"), mk_list1(mk_lvl_param(mk_n1("u")))), mk_bvar(4)),
               mk_bvar(3)),
        mk_bvar(1));
    lean_object* eq_lvl = mk_lvl_max(mk_lvl_succ(mk_lvl_zero()), mk_lvl_param(mk_n1("u")));
    lean_object* eq_ab = mk_app(mk_app(mk_app(mk_const(mk_n1("Eq"), mk_list1(eq_lvl)), q_ty), mk_a), mk_b);
    lean_object* qsty = mk_pi(
        mk_n1("α"), mk_sort(mk_lvl_param(mk_n1("u"))),
        mk_pi(mk_n1("r"), r_ty,
              mk_pi(mk_n1("a"), mk_bvar(1),
                    mk_pi(mk_n1("b"), mk_bvar(2),
                          mk_pi(mk_n1("h"), mk_app(mk_app(mk_bvar(2), mk_bvar(1)), mk_bvar(0)),
                                eq_ab)))));
    LObj d(mk_ax_decl(mk_n2("Quot", "sound"), mk_list1(mk_n1("u")), qsty));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add Quot.sound");
  }
  // axiom Classical.choice.{u} : ∀ {α : Sort u}, Nonempty α → α
  {
    lean_object* cty = mk_pi(
        mk_n1("α"), mk_sort(mk_lvl_param(mk_n1("u"))),
        mk_pi(mk_n1("h"),
              mk_app(mk_const(mk_n1("Nonempty"), mk_list1(mk_lvl_param(mk_n1("u")))), mk_bvar(0)),
              mk_bvar(1)));
    LObj d(mk_ax_decl(mk_n2("Classical", "choice"), mk_list1(mk_n1("u")), cty));
    CHECK(tr.add_decl(st, d.p, 1u) == 0u, "add Classical.choice");
  }
}

/* Suite 1: Incremental `add_decl`, mutual inductive, `EnvPinned` cache, fast path & benchmark. */
static void run_suite_incremental_and_bench() {
  printf("=== Suite 1: Incremental std3Clean, Mutual Inductive, EnvPinned, & Fast-Path Bench ===\n");
  LkTestRt tr;
  LkFkEnvBuf env;
  LkFkTcStateBuf st;
  memset(&env, 0, sizeof(env));
  memset(&st, 0, sizeof(st));
  lk_fk_env_init(&env, 0u);
  CHECK(lk_env_clean_valid(&env) == 1u, "fresh env has clean_valid == 1");
  CHECK(lk_fk_tc_state_init(&st, &tr.rt, &env) == 1u, "tc_state_init");

  add_std_prelude(tr, &st);

  CHECK(tr.is_clean(&env, "False"), "False clean");
  CHECK(tr.is_clean(&env, "True"), "True clean");
  CHECK(tr.is_clean(&env, "True", "intro"), "True.intro clean");
  CHECK(tr.is_clean(&env, "True", "rec"), "True.rec clean");
  CHECK(tr.is_clean(&env, "Eq"), "Eq clean");
  CHECK(tr.is_clean(&env, "Eq", "refl"), "Eq.refl clean");
  CHECK(tr.is_clean(&env, "Eq", "rec"), "Eq.rec clean");
  CHECK(tr.is_clean(&env, "Iff"), "Iff clean");
  CHECK(tr.is_clean(&env, "Nonempty"), "Nonempty clean");
  CHECK(tr.is_clean(&env, "Quot"), "Quot clean");
  CHECK(tr.is_clean(&env, "Quot", "mk"), "Quot.mk clean");
  CHECK(tr.is_clean(&env, "Quot", "lift"), "Quot.lift clean");
  CHECK(tr.is_clean(&env, "Quot", "ind"), "Quot.ind clean");
  CHECK(tr.is_clean(&env, "propext"), "propext clean");
  CHECK(tr.is_clean(&env, "Quot", "sound"), "Quot.sound clean");
  CHECK(tr.is_clean(&env, "Classical", "choice"), "Classical.choice clean");

  // Mutual inductive Even / Odd : Prop
  {
    lean_object* c_ez = mk_ctor_decl(mk_n2("MEven", "zero"), mk_const(mk_n1("MEven"), mk_nil()));
    lean_object* c_es = mk_ctor_decl(
        mk_n2("MEven", "succ"),
        mk_pi(mk_n1("h"), mk_const(mk_n1("MOdd"), mk_nil()), mk_const(mk_n1("MEven"), mk_nil())));
    lean_object* c_os = mk_ctor_decl(
        mk_n2("MOdd", "succ"),
        mk_pi(mk_n1("h"), mk_const(mk_n1("MEven"), mk_nil()), mk_const(mk_n1("MOdd"), mk_nil())));
    lean_object* it1 = mk_ind_type(mk_n1("MEven"), mk_sort(mk_lvl_zero()), mk_list2(c_ez, c_es));
    lean_object* it2 = mk_ind_type(mk_n1("MOdd"), mk_sort(mk_lvl_zero()), mk_list1(c_os));
    LObj d(mk_ind_decl(mk_nil(), 0, mk_list2(it1, it2)));
    CHECK(tr.add_decl(&st, d.p, 1u) == 0u, "add mutual inductive MEven/MOdd");
    CHECK(tr.is_clean(&env, "MEven"), "MEven clean");
    CHECK(tr.is_clean(&env, "MOdd"), "MOdd clean");
    CHECK(tr.is_clean(&env, "MEven", "succ"), "MEven.succ clean");
    CHECK(tr.is_clean(&env, "MOdd", "succ"), "MOdd.succ clean");
    CHECK(tr.is_clean(&env, "MEven", "rec"), "MEven.rec clean");
    CHECK(tr.is_clean(&env, "MOdd", "rec"), "MOdd.rec clean");
  }

  // Unclean declarations added with `check == 1` leave `clean_valid == 1` but entry bit == 0
  {
    LObj d_sorry(mk_ax_decl(mk_n1("sorryAx"), mk_nil(), mk_const(mk_n1("False"), mk_nil())));
    CHECK(tr.add_decl(&st, d_sorry.p, 1u) == 0u, "add sorryAx");
    CHECK(lk_env_clean_valid(&env) == 1u, "clean_valid preserved after checked sorryAx");
    CHECK(!tr.is_clean(&env, "sorryAx"), "sorryAx NOT marked clean");

    LObj d_pol(mk_thm_decl(mk_n1("pollutedThm"), mk_nil(), mk_const(mk_n1("False"), mk_nil()),
                           mk_const(mk_n1("sorryAx"), mk_nil())));
    CHECK(tr.add_decl(&st, d_pol.p, 1u) == 0u, "add pollutedThm");
    CHECK(!tr.is_clean(&env, "pollutedThm"), "pollutedThm NOT marked clean");

    LObj d_opq(mk_opaque_decl(mk_n1("myOpaque"), mk_nil(), mk_const(mk_n1("True"), mk_nil()),
                              mk_const(mk_n2("True", "intro"), mk_nil())));
    CHECK(tr.add_decl(&st, d_opq.p, 1u) == 0u, "add myOpaque");
    CHECK(!tr.is_clean(&env, "myOpaque"), "myOpaque NOT marked clean");
  }

  // Monotonic `EnvPinned` cache test
  {
    uint64_t pins_a = 0x1000200030004000ULL;
    uint64_t pins_b = 0x5000600070008000ULL;
    CHECK(lk_env_pins_cache_hit(&env, pins_a, 4ULL) == 0u, "pins cache initially miss");
    lk_env_pins_cache_set(&env, pins_a, 4ULL);
    CHECK(lk_env_pins_cache_hit(&env, pins_a, 4ULL) == 1u, "pins cache hit after set");
    CHECK(lk_env_pins_cache_hit(&env, pins_a, 5ULL) == 0u, "pins cache miss on count mismatch");
    CHECK(lk_env_pins_cache_hit(&env, pins_b, 4ULL) == 0u, "pins cache miss on ptr mismatch");
  }

  // Build `TargetPred (a b c d : Prop) : Prop` + 64-deep chain of clean defs + clean `fastThm`
  {
    lean_object* nat_ty = mk_sort(mk_lvl_succ(mk_lvl_zero()));
    lean_object* c_z = mk_ctor_decl(mk_n2("Nat", "zero"), mk_const(mk_n1("Nat"), mk_nil()));
    lean_object* c_s = mk_ctor_decl(
        mk_n2("Nat", "succ"),
        mk_pi(mk_n1("n"), mk_const(mk_n1("Nat"), mk_nil()), mk_const(mk_n1("Nat"), mk_nil())));
    LObj d_nat(mk_ind_decl(mk_nil(), 0, mk_list1(mk_ind_type(mk_n1("Nat"), nat_ty, mk_list2(c_z, c_s)))));
    CHECK(tr.add_decl(&st, d_nat.p, 1u) == 0u, "add Nat");

    // inductive CallSafeWithin (p i s f : Nat) : Prop | ok : CallSafeWithin p i s f
    lean_object* nat_c = mk_const(mk_n1("Nat"), mk_nil());
    lean_inc(nat_c);
    lean_inc(nat_c);
    lean_inc(nat_c);
    lean_object* csw_ty = mk_pi(
        mk_n1("p"), nat_c,
        mk_pi(mk_n1("i"), nat_c,
              mk_pi(mk_n1("s"), nat_c, mk_pi(mk_n1("f"), nat_c, mk_sort(mk_lvl_zero())))));
    lean_object* csw_ok_ty = mk_pi(
        mk_n1("p"), mk_const(mk_n1("Nat"), mk_nil()),
        mk_pi(mk_n1("i"), mk_const(mk_n1("Nat"), mk_nil()),
              mk_pi(mk_n1("s"), mk_const(mk_n1("Nat"), mk_nil()),
                    mk_pi(mk_n1("f"), mk_const(mk_n1("Nat"), mk_nil()),
                          mk_app(mk_app(mk_app(mk_app(mk_const(mk_n1("CallSafeWithin"), mk_nil()),
                                                      mk_bvar(3)),
                                               mk_bvar(2)),
                                        mk_bvar(1)),
                                 mk_bvar(0))))));
    lean_object* c_ok = mk_ctor_decl(mk_n2("CallSafeWithin", "ok"), csw_ok_ty);
    LObj d_csw(mk_ind_decl(mk_nil(), 4,
                           mk_list1(mk_ind_type(mk_n1("CallSafeWithin"), csw_ty, mk_list1(c_ok)))));
    CHECK(tr.add_decl(&st, d_csw.p, 1u) == 0u, "add CallSafeWithin");
    CHECK(tr.is_clean(&env, "CallSafeWithin"), "CallSafeWithin clean");

    // 64-deep chain of clean defs ending in `chain_63 : CallSafeWithin 1 2 3 4`
    LObj exp_ty_l(mk_app(mk_app(mk_app(mk_app(mk_const(mk_n1("CallSafeWithin"), mk_nil()),
                                              mk_nat_lit_expr(1)),
                                       mk_nat_lit_expr(2)),
                                mk_nat_lit_expr(3)),
                         mk_nat_lit_expr(4)));
    LObj base_proof(mk_app(mk_app(mk_app(mk_app(mk_const(mk_n2("CallSafeWithin", "ok"), mk_nil()),
                                                mk_nat_lit_expr(1)),
                                         mk_nat_lit_expr(2)),
                                  mk_nat_lit_expr(3)),
                           mk_nat_lit_expr(4)));
    for (int k = 0; k < 64; k++) {
      std::string nm = "chain_" + std::to_string(k);
      lean_object* rhs = (k == 0) ? base_proof.inc()
                                  : mk_const(mk_n1(("chain_" + std::to_string(k - 1)).c_str()), mk_nil());
      LObj d(mk_defn_decl(mk_n1(nm.c_str()), mk_nil(), exp_ty_l.inc(), rhs));
      CHECK(tr.add_decl(&st, d.p, 1u) == 0u, "add chain_k");
    }
    LObj d_thm(mk_thm_decl(mk_n1("fastProofThm"), mk_nil(), exp_ty_l.inc(),
                           mk_const(mk_n1("chain_63"), mk_nil())));
    CHECK(tr.add_decl(&st, d_thm.p, 1u) == 0u, "add fastProofThm");
    CHECK(tr.is_clean(&env, "fastProofThm"), "fastProofThm clean");

    // Monotonicity: pins cache still hits after 66 checked additions!
    CHECK(lk_env_pins_cache_hit(&env, 0x1000200030004000ULL, 4ULL) == 1u,
          "pins cache monotonic across checked additions");

    // Test ~200 ns fast path positive + negative cases
    LObj proof_const_l(mk_const(mk_n1("fastProofThm"), mk_nil()));
    LObj wrong_ty_l(mk_app(mk_app(mk_app(mk_app(mk_const(mk_n1("CallSafeWithin"), mk_nil()),
                                                mk_nat_lit_expr(1)),
                                         mk_nat_lit_expr(2)),
                                  mk_nat_lit_expr(3)),
                           mk_nat_lit_expr(999)));
    LObj pol_const_l(mk_const(mk_n1("pollutedThm"), mk_nil()));

    uint64_t proof_o = tr.imp(proof_const_l.p);
    uint64_t exp_ty_o = tr.imp(exp_ty_l.p);
    uint64_t wrong_ty_o = tr.imp(wrong_ty_l.p);
    uint64_t pol_o = tr.imp(pol_const_l.p);
    uint64_t compound_o = tr.imp(base_proof.p);

    CHECK(lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, proof_o, exp_ty_o) == 1u,
          "fastpath hits on clean const proof");
    CHECK(lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, proof_o, wrong_ty_o) == 0u,
          "fastpath rejects wrong expected_ty");
    CHECK(lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, pol_o, exp_ty_o) == 0u,
          "fastpath rejects polluted const");
    CHECK(lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, compound_o, exp_ty_o) == 0u,
          "fastpath falls back on compound proof");

    // Latency benchmark: cold TC check + transitive chain lookup vs cached fastpath
    constexpr int WARMUP = 2000;
    constexpr int ITERS_COLD = 5000;
    constexpr int ITERS_FAST = 50000;
    for (int i = 0; i < WARMUP; i++) {
      (void)lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, proof_o, exp_ty_o);
    }
    uint64_t t0 = now_ns();
    uint32_t acc = 0u;
    for (int i = 0; i < ITERS_FAST; i++) {
      acc += lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, proof_o, exp_ty_o);
    }
    uint64_t t1 = now_ns();
    CHECK(acc == (uint32_t)ITERS_FAST, "all fastpath benchmark iters succeeded");
    double fast_ns = (double)(t1 - t0) / (double)ITERS_FAST;

    // Pins cache hit latency
    uint64_t p0 = now_ns();
    uint32_t pacc = 0u;
    for (int i = 0; i < ITERS_FAST; i++) {
      pacc += lk_env_pins_cache_hit(&env, 0x1000200030004000ULL, 4ULL);
    }
    uint64_t p1 = now_ns();
    CHECK(pacc == (uint32_t)ITERS_FAST, "all pins cache iters succeeded");
    double pins_ns = (double)(p1 - p0) / (double)ITERS_FAST;

    // Cold path: transitive 64-deep env lookup + lk_fk_check + lk_fk_is_def_eq
    std::vector<uint64_t> chain_nms;
    for (int k = 0; k < 64; k++) {
      LObj ln(mk_n1(("chain_" + std::to_string(k)).c_str()));
      chain_nms.push_back(tr.imp(ln.p));
    }
    uint64_t c0 = now_ns();
    for (int i = 0; i < ITERS_COLD; i++) {
      for (int k = 63; k >= 0; k--) {
        uint64_t ci = lk_fk_env_find(&env, chain_nms[k]);
        if (ci == 0ULL) abort();
      }
      uint32_t err1 = 0u, err2 = 0u;
      uint64_t hty = lk_fk_check(&st, proof_o, 1ULL, 1u, nullptr, &err1);
      uint32_t deq = lk_fk_is_def_eq(&st, hty, exp_ty_o, nullptr, &err2);
      lk_fk_dec(&tr.rt, hty);
      if (deq != 1u || err1 != 0u || err2 != 0u) abort();
    }
    uint64_t c1 = now_ns();
    double cold_ns = (double)(c1 - c0) / (double)ITERS_COLD;
    for (uint64_t nm : chain_nms) lk_fk_dec(&tr.rt, nm);

    printf("[BENCH] cold (64-dep DFS + lk_fk_check + is_def_eq): %.1f ns/op\n", cold_ns);
    printf("[BENCH] cached const-proof fast path:                %.1f ns/op (%.1fx speedup)\n",
           fast_ns, cold_ns / (fast_ns > 0.1 ? fast_ns : 0.1));
    printf("[BENCH] cached EnvPinned hit:                        %.1f ns/op\n", pins_ns);

    // T3-10g: `check == 0` overwrite MUST invalidate `clean_valid` and `pins_verified`!
    LObj d_ow(mk_thm_decl(mk_n1("fastProofThm"), mk_nil(), exp_ty_l.inc(),
                          mk_const(mk_n1("sorryAx"), mk_nil())));
    CHECK(tr.add_decl(&st, d_ow.p, 0u /* check == 0 */) == 0u, "check == 0 overwrite succeeds");
    CHECK(lk_env_clean_valid(&env) == 0u, "T3-10g: check == 0 invalidates clean_valid");
    CHECK(lk_env_pins_cache_hit(&env, 0x1000200030004000ULL, 4ULL) == 0u,
          "T3-10g: check == 0 invalidates pins_verified");
    CHECK(!tr.is_clean(&env, "fastProofThm"), "T3-10g: is_entry_clean returns 0 after overwrite");
    CHECK(lk_env_const_proof_fastpath(&tr.rt, nullptr, &env, proof_o, exp_ty_o) == 0u,
          "T3-10g: fastpath disabled fail-closed after check == 0");

    lk_fk_dec(&tr.rt, proof_o);
    lk_fk_dec(&tr.rt, exp_ty_o);
    lk_fk_dec(&tr.rt, wrong_ty_o);
    lk_fk_dec(&tr.rt, pol_o);
    lk_fk_dec(&tr.rt, compound_o);
  }

  // Attach/detach upstream invalidation check on a fresh env
  {
    LkFkEnvBuf env2;
    memset(&env2, 0, sizeof(env2));
    lk_fk_env_init(&env2, 0u);
    CHECK(lk_env_clean_valid(&env2) == 1u, "env2 initially clean_valid");
    lk_env_pins_cache_set(&env2, 0x12345678ULL, 2ULL);
    CHECK(lk_env_pins_cache_hit(&env2, 0x12345678ULL, 2ULL) == 1u, "env2 pins hit");
    lk_fk_env_attach_upstream(&env2, 0xDEAD0000ULL, 1ULL);
    CHECK(lk_env_clean_valid(&env2) == 0u, "attach_upstream clears clean_valid");
    CHECK(lk_env_pins_cache_hit(&env2, 0x12345678ULL, 2ULL) == 0u, "attach_upstream clears pins");
    lk_env_detach_upstream(&env2);
    CHECK(lk_env_clean_valid(&env2) == 0u, "detach_upstream stays fail-closed (clean_valid == 0)");
    lk_fk_env_destroy(&tr.rt, &env2);
  }

  lk_fk_tc_state_destroy(&st);
  lk_fk_env_destroy(&tr.rt, &env);
  CHECK(lk_fk_rt_live_objs(&tr.rt) == 0ULL, "Suite 1 zero RC leaks");
}

/* Suite 2: `.olean` `Std3CleanExt` (1-bit/const), Mode 3A DAG import, & ALL Mode 3B `T3-10` tests. */
static void run_suite_olean_mode3a_mode3b_t3_10() {
  printf("=== Suite 2: .olean Std3CleanExt, Mode 3A DAG, & Mode 3B T3-10 Adversarial Regressions ===\n");
  LkTestRt tr;

  // Build source verified env & snapshot its constants
  LkFkEnvBuf src_env;
  LkFkTcStateBuf src_st;
  memset(&src_env, 0, sizeof(src_env));
  memset(&src_st, 0, sizeof(src_st));
  lk_fk_env_init(&src_env, 0u);
  CHECK(lk_fk_tc_state_init(&src_st, &tr.rt, &src_env) == 1u, "src tc_state_init");
  add_std_prelude(tr, &src_st);
  {
    LObj d_thm(mk_thm_decl(mk_n1("cleanThm"), mk_nil(), mk_const(mk_n1("True"), mk_nil()),
                           mk_const(mk_n2("True", "intro"), mk_nil())));
    CHECK(tr.add_decl(&src_st, d_thm.p, 1u) == 0u, "add cleanThm");
    LObj d_sorry(mk_ax_decl(mk_n1("sorryAx"), mk_nil(), mk_const(mk_n1("False"), mk_nil())));
    CHECK(tr.add_decl(&src_st, d_sorry.p, 1u) == 0u, "add sorryAx to src");
  }

  // Names to snapshot into `.olean` `Std3CleanExt` (1 bit per constant!)
  const char* const_pairs[][2] = {
      {"False", nullptr},        {"False", "rec"},      {"True", nullptr},
      {"True", "intro"},         {"True", "rec"},       {"Eq", nullptr},
      {"Eq", "refl"},            {"Eq", "rec"},         {"Iff", nullptr},
      {"Iff", "intro"},          {"Iff", "rec"},        {"Nonempty", nullptr},
      {"Nonempty", "intro"},     {"Nonempty", "rec"},   {"Quot", nullptr},
      {"Quot", "mk"},            {"Quot", "lift"},      {"Quot", "ind"},
      {"propext", nullptr},      {"Quot", "sound"},     {"Classical", "choice"},
      {"cleanThm", nullptr},     {"sorryAx", nullptr},
  };
  constexpr size_t N_CONSTS = sizeof(const_pairs) / sizeof(const_pairs[0]);
  std::vector<uint64_t> nms(N_CONSTS, 0ULL);
  for (size_t i = 0; i < N_CONSTS; i++) {
    LObj ln(const_pairs[i][1] ? mk_n2(const_pairs[i][0], const_pairs[i][1])
                              : mk_n1(const_pairs[i][0]));
    nms[i] = tr.imp(ln.p);
  }

  // Build & serialize `.olean` `Std3CleanExt` (exact 1 bit/const: 16 + ceil(23/8) = 19 bytes!)
  LkStd3CleanExt ext;
  CHECK(lk_std3_clean_ext_build_from_env(&src_env, nms.data(), N_CONSTS, &ext),
        "build Std3CleanExt from env");
  CHECK(ext.num_bytes == 3ULL, "23 constants pack into exactly 3 bytes (1 bit/const)");
  CHECK(ext.get_bit(21) == true, "cleanThm bit == 1");
  CHECK(ext.get_bit(22) == false, "sorryAx bit == 0");

  uint8_t wire[64];
  size_t wire_len = 0u;
  CHECK(ext.encode(wire, sizeof(wire), &wire_len) && wire_len == 19u,
        "encode Std3CleanExt into 19-byte ByteArray");

  // Mode 3A: Populate fresh env via raw `lk_env_add_const` (all bits 0), then replay DAG ext!
  {
    LkFkEnvBuf m3a_env;
    memset(&m3a_env, 0, sizeof(m3a_env));
    lk_fk_env_init(&m3a_env, 0u);
    for (size_t i = 0; i < N_CONSTS; i++) {
      uint64_t ci = lk_fk_env_find(&src_env, nms[i]);
      CHECK(ci != 0ULL && lk_env_add_const(&tr.rt, nullptr, &m3a_env, ci) == 0u,
            "m3a copy const");
    }
    CHECK(!tr.is_clean(&m3a_env, "cleanThm"), "m3a initially clean bit == 0");
    LkStd3CleanModRecord rec = {nms.data(), N_CONSTS, wire, wire_len};
    uint32_t marked = lk_std3_clean_mode3a_import_dag(&m3a_env, &rec, 1u);
    CHECK(marked == 22u, "Mode 3A marked exact 22 clean constants (excluding sorryAx)");
    CHECK(tr.is_clean(&m3a_env, "cleanThm"), "Mode 3A restored cleanThm");
    CHECK(!tr.is_clean(&m3a_env, "sorryAx"), "Mode 3A kept sorryAx unclean");

    // Corrupted/truncated ByteArray fails closed and clears `clean_valid`!
    LkStd3CleanModRecord bad_rec = {nms.data(), N_CONSTS, wire, wire_len - 1u};
    CHECK(lk_std3_clean_mode3a_import_dag(&m3a_env, &bad_rec, 1u) == 0u,
          "Mode 3A rejects truncated ext");
    CHECK(lk_env_clean_valid(&m3a_env) == 0u, "Mode 3A invalidates env on corrupt ext");
    lk_fk_env_destroy(&tr.rt, &m3a_env);
  }

  // Mode 3B: Zero-trust linear hint verification (valid blocks + ALL T3-10 forged attacks!)
  {
    LkFkEnvBuf m3b_env;
    memset(&m3b_env, 0, sizeof(m3b_env));
    lk_fk_env_init(&m3b_env, 0u);
    for (size_t i = 0; i < N_CONSTS; i++) {
      uint64_t ci = lk_fk_env_find(&src_env, nms[i]);
      CHECK(lk_env_add_const(&tr.rt, nullptr, &m3b_env, ci) == 0u, "m3b copy const");
    }

    uint64_t b_false[] = {nms[0], nms[1]};
    uint64_t b_true[] = {nms[2], nms[3], nms[4]};
    uint64_t b_eq[] = {nms[5], nms[6], nms[7]};
    uint64_t b_iff[] = {nms[8], nms[9], nms[10]};
    uint64_t b_ne[] = {nms[11], nms[12], nms[13]};
    uint64_t b_propext[] = {nms[18]};
    uint64_t b_qsound[] = {nms[19]};
    uint64_t b_choice[] = {nms[20]};
    uint64_t b_thm[] = {nms[21]};
    uint64_t b_sorry[] = {nms[22]};
    uint64_t thm_ci = lk_fk_env_find(&m3b_env, nms[21]);
    uint64_t thm_val = lk_thm_val_value(lk_cinfo_val(thm_ci));

    LkFkHintBlock valid_blks[] = {
        {LK_FK_HINT_BLK_INDUCT, 1u, b_false, 2ULL, 0ULL},
        {LK_FK_HINT_BLK_INDUCT, 1u, b_true, 3ULL, 0ULL},
        {LK_FK_HINT_BLK_INDUCT, 1u, b_eq, 3ULL, 0ULL},
        {LK_FK_HINT_BLK_INDUCT, 1u, b_iff, 3ULL, 0ULL},
        {LK_FK_HINT_BLK_INDUCT, 1u, b_ne, 3ULL, 0ULL},
        {LK_FK_HINT_BLK_QUOT, 1u, nullptr, 0ULL, 0ULL},
        {LK_FK_HINT_BLK_SINGLE, 1u, b_propext, 1ULL, 0ULL},
        {LK_FK_HINT_BLK_SINGLE, 1u, b_qsound, 1ULL, 0ULL},
        {LK_FK_HINT_BLK_SINGLE, 1u, b_choice, 1ULL, 0ULL},
        {LK_FK_HINT_BLK_SINGLE, 1u, b_thm, 1ULL, thm_val},
        /* T3-10a: Forged hint=1 on sorryAx MUST be rejected! */
        {LK_FK_HINT_BLK_SINGLE, 1u, b_sorry, 1ULL, 0ULL},
    };
    LkStd3CleanExt m3b_ext;
    CHECK(m3b_ext.init(11ULL), "init m3b_ext");
    for (uint64_t i = 0; i < 11ULL; i++) m3b_ext.set_bit(i, true);
    uint8_t m3b_wire[64];
    size_t m3b_len = 0u;
    CHECK(m3b_ext.encode(m3b_wire, sizeof(m3b_wire), &m3b_len), "encode m3b_ext");
    uint32_t verified =
        lk_std3_clean_mode3b_verify_ext(&tr.rt, &m3b_env, m3b_wire, m3b_len, valid_blks, 11ULL);
    CHECK(verified == 10u, "Mode 3B verified 10 clean blocks and rejected T3-10a forged sorryAx");
    CHECK(tr.is_clean(&m3b_env, "cleanThm"), "Mode 3B marked cleanThm");
    CHECK(!tr.is_clean(&m3b_env, "sorryAx"), "T3-10a: Mode 3B rejected forged sorryAx");

    /* T3-10c: Pruned / tampered theorem body (`body_obj == 0` and mismatched `body_obj`) */
    LObj d_thm2(mk_thm_decl(mk_n1("prunedThm"), mk_nil(), mk_const(mk_n1("True"), mk_nil()),
                            mk_const(mk_n2("True", "intro"), mk_nil())));
    uint64_t thm2_ci = tr.imp(d_thm2.p); // decl tag 2 has identical layout to ConstantInfo.thmInfo
    CHECK(lk_env_add_const(&tr.rt, nullptr, &m3b_env, thm2_ci) == 0u, "insert prunedThm");
    LObj nm_p_l(mk_n1("prunedThm"));
    uint64_t nm_p = tr.imp(nm_p_l.p);
    LObj fake_body_l(mk_const(mk_n1("False"), mk_nil()));
    uint64_t fake_body = tr.imp(fake_body_l.p);
    uint64_t b_pruned[] = {nm_p};
    LkFkHintBlock blk_pruned_null = {LK_FK_HINT_BLK_SINGLE, 1u, b_pruned, 1ULL, 0ULL};
    LkFkHintBlock blk_pruned_tamper = {LK_FK_HINT_BLK_SINGLE, 1u, b_pruned, 1ULL, fake_body};
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &m3b_env, &blk_pruned_null, 1ULL) == 0u,
          "T3-10c: Mode 3B rejects pruned body_obj == 0");
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &m3b_env, &blk_pruned_tamper, 1ULL) == 0u,
          "T3-10c: Mode 3B rejects tampered body_obj != val");
    CHECK(!tr.is_clean(&m3b_env, "prunedThm"), "T3-10c: prunedThm remains unclean");

    /* T3-10d: Forged self-cyclic def (`def loop : Prop := loop`) */
    LObj d_loop(mk_defn_decl(mk_n1("loop"), mk_nil(), mk_sort(mk_lvl_zero()),
                             mk_const(mk_n1("loop"), mk_nil())));
    uint64_t loop_ci = tr.imp(d_loop.p);
    CHECK(lk_env_add_const(&tr.rt, nullptr, &m3b_env, loop_ci) == 0u, "insert cyclic loop");
    LObj nm_loop_l(mk_n1("loop"));
    uint64_t nm_loop = tr.imp(nm_loop_l.p);
    uint64_t loop_val = lk_defn_val_value(lk_cinfo_val(loop_ci));
    uint64_t b_loop[] = {nm_loop};
    LkFkHintBlock blk_loop = {LK_FK_HINT_BLK_SINGLE, 1u, b_loop, 1ULL, loop_val};
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &m3b_env, &blk_loop, 1ULL) == 0u,
          "T3-10d: Mode 3B rejects self-cyclic def");
    CHECK(!tr.is_clean(&m3b_env, "loop"), "T3-10d: loop remains unclean");

    /* T3-10e: Mutual cyclic defs (`f -> g -> f`) smuggled into LK_FK_HINT_BLK_INDUCT! */
    LObj d_mf(mk_defn_decl(mk_n1("cycF"), mk_nil(), mk_sort(mk_lvl_zero()),
                           mk_const(mk_n1("cycG"), mk_nil())));
    LObj d_mg(mk_defn_decl(mk_n1("cycG"), mk_nil(), mk_sort(mk_lvl_zero()),
                           mk_const(mk_n1("cycF"), mk_nil())));
    uint64_t mf_ci = tr.imp(d_mf.p), mg_ci = tr.imp(d_mg.p);
    CHECK(lk_env_add_const(&tr.rt, nullptr, &m3b_env, mf_ci) == 0u, "insert cycF");
    CHECK(lk_env_add_const(&tr.rt, nullptr, &m3b_env, mg_ci) == 0u, "insert cycG");
    LObj nm_f_l(mk_n1("cycF")), nm_g_l(mk_n1("cycG"));
    uint64_t nm_f = tr.imp(nm_f_l.p), nm_g = tr.imp(nm_g_l.p);
    uint64_t b_cyc[] = {nm_f, nm_g};
    LkFkHintBlock blk_cyc_ind = {LK_FK_HINT_BLK_INDUCT, 1u, b_cyc, 2ULL, 0ULL};
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &m3b_env, &blk_cyc_ind, 1ULL) == 0u,
          "T3-10e: Mode 3B rejects cyclic defn smuggled in INDUCT block");
    CHECK(!tr.is_clean(&m3b_env, "cycF") && !tr.is_clean(&m3b_env, "cycG"),
          "T3-10e: cycF & cycG remain unclean");

    lk_fk_dec(&tr.rt, thm2_ci);
    lk_fk_dec(&tr.rt, nm_p);
    lk_fk_dec(&tr.rt, fake_body);
    lk_fk_dec(&tr.rt, loop_ci);
    lk_fk_dec(&tr.rt, nm_loop);
    lk_fk_dec(&tr.rt, mf_ci);
    lk_fk_dec(&tr.rt, mg_ci);
    lk_fk_dec(&tr.rt, nm_f);
    lk_fk_dec(&tr.rt, nm_g);
    lk_fk_env_destroy(&tr.rt, &m3b_env);
  }

  /* T3-10b & T3-10f: Spoofed `axiom propext : False` & shadowed `def Quot : Prop := True`! */
  {
    LkFkEnvBuf adv_env;
    LkFkTcStateBuf adv_st;
    memset(&adv_env, 0, sizeof(adv_env));
    memset(&adv_st, 0, sizeof(adv_st));
    lk_fk_env_init(&adv_env, 0u);
    CHECK(lk_fk_tc_state_init(&adv_st, &tr.rt, &adv_env) == 1u, "adv tc_state_init");
    LObj d_f(mk_ind_decl(mk_nil(), 0, mk_list1(mk_ind_type(mk_n1("False"), mk_sort(mk_lvl_zero()), mk_nil()))));
    CHECK(tr.add_decl(&adv_st, d_f.p, 1u) == 0u, "adv add False");
    LObj c_t(mk_ctor_decl(mk_n2("True", "intro"), mk_const(mk_n1("True"), mk_nil())));
    LObj d_t(mk_ind_decl(mk_nil(), 0,
                         mk_list1(mk_ind_type(mk_n1("True"), mk_sort(mk_lvl_zero()), mk_list1(c_t.release())))));
    CHECK(tr.add_decl(&adv_st, d_t.p, 1u) == 0u, "adv add True");

    // T3-10b: Spoofed `axiom propext : False`
    LObj d_spoof(mk_ax_decl(mk_n1("propext"), mk_nil(), mk_const(mk_n1("False"), mk_nil())));
    CHECK(tr.add_decl(&adv_st, d_spoof.p, 1u) == 0u, "adv add spoofed propext");
    CHECK(!tr.is_clean(&adv_env, "propext"), "T3-10b: incremental rejects spoofed propext : False");
    LObj nm_pe_l(mk_n1("propext"));
    uint64_t nm_pe = tr.imp(nm_pe_l.p);
    uint64_t b_pe[] = {nm_pe};
    LkFkHintBlock blk_pe = {LK_FK_HINT_BLK_SINGLE, 1u, b_pe, 1ULL, 0ULL};
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &adv_env, &blk_pe, 1ULL) == 0u,
          "T3-10b: Mode 3B rejects spoofed propext : False");

    // T3-10f: Shadowed `def Quot : Prop := True`
    LObj d_qsh(mk_defn_decl(mk_n1("Quot"), mk_nil(), mk_sort(mk_lvl_zero()),
                            mk_const(mk_n1("True"), mk_nil())));
    CHECK(tr.add_decl(&adv_st, d_qsh.p, 1u) == 0u, "adv add shadowed def Quot");
    CHECK(!tr.is_clean(&adv_env, "Quot"), "T3-10f: incremental rejects shadowed def Quot");
    LkFkHintBlock blk_q = {LK_FK_HINT_BLK_QUOT, 1u, nullptr, 0ULL, 0ULL};
    CHECK(lk_verify_module_clean_hints(&tr.rt, nullptr, &adv_env, &blk_q, 1ULL) == 0u,
          "T3-10f: Mode 3B rejects shadowed Quot block");

    lk_fk_dec(&tr.rt, nm_pe);
    lk_fk_tc_state_destroy(&adv_st);
    lk_fk_env_destroy(&tr.rt, &adv_env);
  }

  for (uint64_t nm : nms) lk_fk_dec(&tr.rt, nm);
  lk_fk_tc_state_destroy(&src_st);
  lk_fk_env_destroy(&tr.rt, &src_env);
  CHECK(lk_fk_rt_live_objs(&tr.rt) == 0ULL, "Suite 2 zero RC leaks");
}

int main() {
  lean_initialize_runtime_module();
  lean_initialize();
  lean_init_task_manager();
  lean_io_mark_end_initialization();

  run_suite_incremental_and_bench();
  run_suite_olean_mode3a_mode3b_t3_10();

  lean_finalize_task_manager();
  if (g_failures != 0) {
    fprintf(stderr, "FAILED: %d failure(s)\n", g_failures);
    return 1;
  }
  printf("=== ALL std3Clean / EnvPinned / Mode 3A / Mode 3B / T3-10 TESTS PASSED (0 leaks) ===\n");
  return 0;
}
