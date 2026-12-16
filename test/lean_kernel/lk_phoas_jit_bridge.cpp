// Compiled PHOAS-to-Native x86-64 JIT Compiler + Assembler C-ABI Bridge implementation.
// Zero-STL C++17 (no libstdc++ / libc++ ABI coupling) so `lk_phoas_jit_bridge.o` links cleanly
// with both host `g++`/`clang++` and `build_full_kernel_toolchain.sh`'s static `-lc++`.

#include "lk_phoas_jit_bridge.h"

#if !defined(__x86_64__)
#error "lk_phoas_jit_bridge.cpp currently targets Linux x86-64 SysV ABI"
#endif

#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

namespace {

struct LkRawMpz {
  int _mp_alloc;
  int _mp_size;
  uint64_t* _mp_d;
};

static_assert(sizeof(lean_object) == 8u, "lean_object header size");

template <typename T>
struct PodBuf {
  T* ptr = nullptr;
  size_t len = 0u;
  size_t cap = 0u;

  PodBuf() noexcept = default;
  ~PodBuf() noexcept { free(ptr); }
  PodBuf(const PodBuf&) = delete;
  PodBuf& operator=(const PodBuf&) = delete;
  PodBuf(PodBuf&& o) noexcept : ptr(o.ptr), len(o.len), cap(o.cap) {
    o.ptr = nullptr; o.len = 0u; o.cap = 0u;
  }
  PodBuf& operator=(PodBuf&& o) noexcept {
    if (this != &o) {
      free(ptr);
      ptr = o.ptr; len = o.len; cap = o.cap;
      o.ptr = nullptr; o.len = 0u; o.cap = 0u;
    }
    return *this;
  }
  bool reserve(size_t n) noexcept {
    if (n <= cap) return true;
    size_t nc = !cap ? 16u : (cap > SIZE_MAX / 2u ? n : cap * 2u);
    while (nc < n) {
      if (nc > (SIZE_MAX / 2u)) { nc = n; break; }
      nc *= 2u;
    }
    if (nc > SIZE_MAX / sizeof(T)) return false;
    T* next = static_cast<T*>(realloc(ptr, nc * sizeof(T)));
    if (!next) return false;
    ptr = next;
    cap = nc;
    return true;
  }
  bool resize(size_t n) noexcept {
    if (!reserve(n)) return false;
    len = n;
    return true;
  }
  bool push(T v) noexcept {
    if (!reserve(len + 1u)) return false;
    ptr[len++] = v;
    return true;
  }
  void clear() noexcept { len = 0u; }
};

struct StrBuf {
  char* ptr = nullptr;
  size_t len = 0u;
  size_t cap = 0u;

  StrBuf() noexcept = default;
  ~StrBuf() noexcept { free(ptr); }
  StrBuf(const StrBuf&) = delete;
  StrBuf& operator=(const StrBuf&) = delete;
  StrBuf(StrBuf&& o) noexcept : ptr(o.ptr), len(o.len), cap(o.cap) {
    o.ptr = nullptr; o.len = 0u; o.cap = 0u;
  }
  StrBuf& operator=(StrBuf&& o) noexcept {
    if (this != &o) {
      free(ptr);
      ptr = o.ptr; len = o.len; cap = o.cap;
      o.ptr = nullptr; o.len = 0u; o.cap = 0u;
    }
    return *this;
  }
  bool reserve(size_t n) noexcept {
    if (n >= SIZE_MAX) return false;
    if (n + 1u <= cap) return true;
    size_t nc = !cap ? 64u : (cap > SIZE_MAX / 2u ? n + 1u : cap * 2u);
    while (nc < n + 1u) {
      if (nc > (SIZE_MAX / 2u)) { nc = n + 1u; break; }
      nc *= 2u;
    }
    char* next = static_cast<char*>(realloc(ptr, nc));
    if (!next) return false;
    ptr = next;
    cap = nc;
    return true;
  }
  bool append(const char* s, size_t n) noexcept {
    if (n > 0u && !s) return false;
    if (n > SIZE_MAX - len) return false;
    if (!reserve(len + n)) return false;
    if (n > 0u) memcpy(ptr + len, s, n);
    len += n;
    ptr[len] = '\0';
    return true;
  }
  bool push_char(char c) noexcept { return append(&c, 1u); }
  bool assign_bytes(const char* s, size_t n) noexcept {
    len = 0u;
    return append(s, n);
  }
  bool eq(const StrBuf& o) const noexcept {
    return len == o.len && (len == 0u || memcmp(ptr, o.ptr, len) == 0);
  }
};

} /* namespace */

extern "C" {
extern lean_object* l_Lean_Options_empty;
extern lean_object* lean_eval_const(
    b_lean_obj_arg env, b_lean_obj_arg opts, b_lean_obj_arg const_name);
extern lean_object* lean_elab_environment_to_kernel_env(lean_object* env);
extern lean_object* lean_name_mk_string(lean_object* pre, lean_object* str);
extern lean_object* lean_expr_mk_const(lean_object* nm, lean_object* lvls);
extern lean_object* lean_expr_mk_app(lean_object* fn, lean_object* arg);
extern lean_object* lean_expr_mk_lit(lean_object* lit);
extern void __gmpz_init(LkRawMpz* z);
extern void __gmpz_clear(LkRawMpz* z);
extern void __gmpz_set_ui(LkRawMpz* rop, unsigned long op);
extern void* __gmpz_realloc(LkRawMpz* z, long new_alloc);
extern lean_object* lean_alloc_mpz(LkRawMpz* z);
}

namespace {

constexpr size_t kMaxCodeBytes = (size_t)1ULL << 40;
constexpr size_t kQbe3MaxBytes = (size_t)LK_QBE3_MAX_BYTES; /* 64 GiB = Qbe3Wp.qbe3MaxBytes */
constexpr size_t kMaxGmpEncodeBytes = (size_t)0x3FFFFFFF8ULL; /* < 16 GiB - 8 (int _mp_size) */
constexpr size_t kMaxLookupEntries = 256u;
constexpr uint64_t kMaxAddr63 = 1ULL << 63;

using LeanInitFn = lean_object* (*)(uint8_t);
using LeanGateEnvFn = lean_object* (*)(lean_object*, lean_object*, uint8_t, uint64_t);
using LeanGateQbe3Fn = lean_object* (*)(
    lean_object*, lean_object*, lean_object*, lean_object*, uint64_t);
using LeanCompileDirectFn = lean_object* (*)(lean_object*, lean_object*, uint8_t);
using NativeCall6Fn = uint64_t (*)(
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static uint8_t read_opt_level() noexcept {
  const char* v = getenv("LK_PHOAS_JIT_OPT");
  if (!v || v[0] == '\0') return 0u; /* OptConfig.o0 default (>500x faster JIT compile) */
  if (strcmp(v, "o0") == 0 || strcmp(v, "O0") == 0 || strcmp(v, "0") == 0) return 0u;
  if (strcmp(v, "o1") == 0 || strcmp(v, "O1") == 0 || strcmp(v, "1") == 0) return 1u;
  if (strcmp(v, "o2") == 0 || strcmp(v, "O2") == 0 || strcmp(v, "2") == 0) return 2u;
  return 0u;
}

struct MutexGuard {
  pthread_mutex_t* mu;
  explicit MutexGuard(pthread_mutex_t* m) noexcept : mu(m) { pthread_mutex_lock(mu); }
  ~MutexGuard() noexcept { pthread_mutex_unlock(mu); }
  MutexGuard(const MutexGuard&) = delete;
  MutexGuard& operator=(const MutexGuard&) = delete;
};

struct MpzGuard {
  LkRawMpz z{};
  MpzGuard() noexcept { __gmpz_init(&z); }
  ~MpzGuard() noexcept { __gmpz_clear(&z); }
  MpzGuard(const MpzGuard&) = delete;
  MpzGuard& operator=(const MpzGuard&) = delete;
};

static uint64_t monotonic_ns() noexcept {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void set_err(char* buf, size_t cap, const char* fmt, ...) noexcept {
  if (!buf || cap == 0u) return;
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(buf, cap, fmt, ap);
  va_end(ap);
}

static uint64_t fnv1a_64(const uint8_t* data, size_t len) noexcept {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0u; i < len; i++) {
    h ^= (uint64_t)data[i];
    h *= 1099511628211ULL;
  }
  return h;
}

/* Overflow-safe arena stride (caller MUST validate `n <= kQbe3MaxBytes` first!). */
static inline size_t arena_stride_checked(size_t n) noexcept {
  return ((n / 4096u) + 1u) * 4096u;
}

/* P1-2: Validate `b0 + b1 + b2 <= kQbe3MaxBytes` BEFORE computing page-aligned strides. */
static bool validate_qbe3_lengths(
    size_t b0_len, size_t b1_len, size_t b2_len,
    size_t& s0, size_t& s1, size_t& s2, size_t& total) noexcept {
  if (b0_len > kQbe3MaxBytes) return false;
  if (b1_len > kQbe3MaxBytes - b0_len) return false;
  if (b2_len > kQbe3MaxBytes - b0_len - b1_len) return false;
  s0 = arena_stride_checked(b0_len);
  s1 = arena_stride_checked(b1_len);
  s2 = arena_stride_checked(b2_len);
  total = s0 + s1 + s2;
  return total > 0u && total <= kQbe3MaxBytes + 3u * 4096u;
}

/* R193-P0-2: Provably injective, tagged, length-prefixed byte encoding of `Lean.Name`.
 * Prefix-free grammar (uniquely decodable left-to-right):
 *   anonymous   := "A"
 *   str pre s   := enc(pre) "S" <dec byte_len> ":" <exact byte_len raw bytes of s>
 *   num pre k   := enc(pre) "Nu" <dec k> ";"  (scalar Nat only; big GMP/mpz fails closed!)
 * Handles '.', ':', ';', digits, empty strings "", and embedded '\0' bytes verbatim. */
static bool lean_name_to_injective_key_rec(lean_object* nm, StrBuf& out, int depth) noexcept {
  if (!nm || depth > 256) return false;
  if (lean_is_scalar(nm)) {
    if (lean_unbox(nm) != 0u) return false; /* only Name.anonymous (0) */
    return out.push_char('A');
  }
  unsigned tag = lean_obj_tag(nm);
  if (tag == 1u) { /* Name.str */
    if (lean_ctor_num_objs(nm) < 2u) return false;
    lean_object* pre = lean_ctor_get(nm, 0u);
    lean_object* str = lean_ctor_get(nm, 1u);
    if (!str || lean_is_scalar(str) || !lean_is_string(str)) return false;
    size_t ssz = lean_string_size(str);
    if (ssz < 1u) return false;
    size_t slen = ssz - 1u;
    if (!lean_name_to_injective_key_rec(pre, out, depth + 1)) return false;
    char hdr[32];
    int hn = snprintf(hdr, sizeof(hdr), "S%zu:", slen);
    if (hn <= 0 || static_cast<size_t>(hn) >= sizeof(hdr)) return false;
    if (!out.append(hdr, static_cast<size_t>(hn))) return false;
    return out.append(lean_string_cstr(str), slen);
  }
  if (tag == 2u) { /* Name.num */
    if (lean_ctor_num_objs(nm) < 2u) return false;
    lean_object* pre = lean_ctor_get(nm, 0u);
    lean_object* num = lean_ctor_get(nm, 1u);
    if (!num || !lean_is_scalar(num)) return false; /* fail closed on big GMP/mpz Nat */
    if (!lean_name_to_injective_key_rec(pre, out, depth + 1)) return false;
    char hdr[40];
    int hn = snprintf(hdr, sizeof(hdr), "Nu%zu;", lean_unbox(num));
    if (hn <= 0 || static_cast<size_t>(hn) >= sizeof(hdr)) return false;
    return out.append(hdr, static_cast<size_t>(hn));
  }
  return false;
}

static bool lean_name_to_injective_key(lean_object* nm, StrBuf& out) noexcept {
  out.len = 0u;
  return lean_name_to_injective_key_rec(nm, out, 0);
}

/* Exact structural match of `Lean.Name` against dot-separated `Name.str` components
 * (immune to embedded-dot spoofs like `«LeanQbe.T.Native.zeroByteArray»`, `Name.num`,
 * empty components, and embedded NUL bytes). */
static bool lean_name_eq_dotted(lean_object* nm, const char* dotted) noexcept {
  if (!nm || !dotted || dotted[0] == '\0') return false;
  size_t end = strlen(dotted);
  while (end > 0u) {
    if (!nm || lean_is_scalar(nm) || lean_obj_tag(nm) != 1u /* Name.str */) return false;
    if (lean_ctor_num_objs(nm) < 2u) return false;
    size_t start = end;
    while (start > 0u && dotted[start - 1u] != '.') start--;
    size_t comp_len = end - start;
    if (comp_len == 0u) return false;
    lean_object* str = lean_ctor_get(nm, 1u);
    if (!str || lean_is_scalar(str) || !lean_is_string(str)) return false;
    if (lean_string_size(str) != comp_len + 1u) return false;
    if (memcmp(lean_string_cstr(str), dotted + start, comp_len) != 0) return false;
    nm = lean_ctor_get(nm, 0u);
    if (start == 0u) break;
    end = start - 1u;
    if (end == 0u) return false;
  }
  return lean_is_scalar(nm) && lean_unbox(nm) == 0u /* Name.anonymous */;
}

static lean_object* mk_name_dotted(const char* dotted) {
  lean_object* nm = lean_box(0);
  const char* p = dotted;
  while (*p) {
    const char* dot = strchr(p, '.');
    size_t len = dot ? static_cast<size_t>(dot - p) : strlen(p);
    lean_object* s = lean_mk_string_from_bytes(p, len);
    nm = lean_name_mk_string(nm, s);
    if (!dot) break;
    p = dot + 1;
  }
  return nm;
}

static lean_object* mk_nat_u64(uint64_t v) {
  if (v <= LEAN_MAX_SMALL_NAT) {
    return lean_box(static_cast<size_t>(v));
  }
  MpzGuard mg;
  __gmpz_set_ui(&mg.z, static_cast<unsigned long>(v));
  return lean_alloc_mpz(&mg.z);
}

static lean_object* mk_nat_lit_expr(lean_object* nat_obj) {
  lean_object* lit = lean_alloc_ctor(0u /* Literal.natVal */, 1u, 0u);
  lean_ctor_set(lit, 0u, nat_obj);
  return lean_expr_mk_lit(lit);
}

static lean_object* mk_nat_lit_u64(uint64_t v) {
  return mk_nat_lit_expr(mk_nat_u64(v));
}

/* Encode `bytes[0..len)` as length-sentineled `Nat` (`littleEndian(bytes) + 2^(8*len)`).
 * P1-2 / P2-6: bounds `len <= kMaxGmpEncodeBytes` and NULL-checks `__gmpz_realloc`. */
static lean_object* encode_bytes_to_nat_lit(const uint8_t* bytes, size_t len) {
  if (len <= 7u) {
    uint64_t val = 1ULL << (8u * len);
    for (size_t i = 0u; i < len; i++) {
      val |= static_cast<uint64_t>(bytes[i]) << (8u * i);
    }
    return mk_nat_lit_u64(val);
  }
  if (len > kMaxGmpEncodeBytes) return nullptr;
  size_t nlimbs = (len + 8u) / 8u;
  if (nlimbs > static_cast<size_t>(INT32_MAX)) return nullptr;
  MpzGuard mg;
  uint64_t* limbs = static_cast<uint64_t*>(__gmpz_realloc(&mg.z, static_cast<long>(nlimbs)));
  if (!limbs) return nullptr;
  memset(limbs, 0, nlimbs * sizeof(uint64_t));
  memcpy(limbs, bytes, len);
  reinterpret_cast<uint8_t*>(limbs)[len] = 1u;
  mg.z._mp_size = static_cast<int>(nlimbs);
  return mk_nat_lit_expr(lean_alloc_mpz(&mg.z));
}

static lean_object* mk_const_expr0(const char* dotted) {
  return lean_expr_mk_const(mk_name_dotted(dotted), lean_box(0));
}

static lean_object* mk_lvl_zero_list2() {
  lean_object* l2 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(l2, 0u, lean_box(0));
  lean_ctor_set(l2, 1u, lean_box(0));
  lean_object* l1 = lean_alloc_ctor(1u, 2u, 0u);
  lean_ctor_set(l1, 0u, lean_box(0));
  lean_ctor_set(l1, 1u, l2);
  return l1;
}

static lean_object* mk_app2(lean_object* f, lean_object* a, lean_object* b) {
  return lean_expr_mk_app(lean_expr_mk_app(f, a), b);
}

static lean_object* mk_app3(lean_object* f, lean_object* a, lean_object* b, lean_object* c) {
  return lean_expr_mk_app(mk_app2(f, a, b), c);
}

static lean_object* mk_app4(
    lean_object* f, lean_object* a, lean_object* b, lean_object* c, lean_object* d) {
  return lean_expr_mk_app(mk_app3(f, a, b, c), d);
}

static lean_object* mk_app5(
    lean_object* f, lean_object* a, lean_object* b, lean_object* c, lean_object* d,
    lean_object* e) {
  return lean_expr_mk_app(mk_app4(f, a, b, c, d), e);
}

static lean_object* strip_mdata(lean_object* e) noexcept {
  while (e && !lean_is_scalar(e) && lean_obj_tag(e) == 10u) {
    e = lean_ctor_get(e, 1u);
  }
  return e;
}

static bool lvls_is_single_zero(lean_object* lvls) noexcept {
  if (!lvls || lean_is_scalar(lvls) || lean_obj_tag(lvls) != 1u /* List.cons */) return false;
  lean_object* hd = lean_ctor_get(lvls, 0u);
  lean_object* tl = lean_ctor_get(lvls, 1u);
  return hd == lean_box(0) /* Level.zero */ && tl == lean_box(0) /* List.nil */;
}

static bool expr_is_const_named(
    lean_object* e, const char* want, bool require_no_lvls = false) noexcept {
  e = strip_mdata(e);
  if (!e || lean_is_scalar(e) || lean_obj_tag(e) != 4u) return false;
  if (require_no_lvls && lean_ctor_get(e, 1u) != lean_box(0)) return false;
  return lean_name_eq_dotted(lean_ctor_get(e, 0u), want);
}

static bool expr_is_const_lvl0(lean_object* e, const char* want) noexcept {
  e = strip_mdata(e);
  if (!e || lean_is_scalar(e) || lean_obj_tag(e) != 4u) return false;
  if (!lvls_is_single_zero(lean_ctor_get(e, 1u))) return false;
  return lean_name_eq_dotted(lean_ctor_get(e, 0u), want);
}

static lean_object* get_app_fn_args(lean_object* e, PodBuf<lean_object*>& args) noexcept {
  args.clear();
  e = strip_mdata(e);
  while (e && !lean_is_scalar(e) && lean_obj_tag(e) == 5u) {
    if (!args.push(lean_ctor_get(e, 1u))) return nullptr;
    e = strip_mdata(lean_ctor_get(e, 0u));
  }
  for (size_t i = 0u, j = args.len; i + 1u < j; i++, j--) {
    lean_object* tmp = args.ptr[i];
    args.ptr[i] = args.ptr[j - 1u];
    args.ptr[j - 1u] = tmp;
  }
  return e;
}

/* Raw `Expr.lit (.natVal n)` extractor (returns BORROWED Nat object, or NULL). */
static lean_object* expr_as_raw_nat_lit(lean_object* e) noexcept {
  e = strip_mdata(e);
  if (!e || lean_is_scalar(e) || lean_obj_tag(e) != 9u) return nullptr;
  lean_object* lit = lean_ctor_get(e, 0u);
  if (!lit || lean_is_scalar(lit) || lean_obj_tag(lit) != 0u) return nullptr;
  return lean_ctor_get(lit, 0u);
}

/* Exact structural equality of two Lean `Nat` objects (scalar or GMP MPZ). */
static bool nat_obj_eq(lean_object* a, lean_object* b) noexcept {
  if (a == b) return true;
  if (!a || !b) return false;
  bool sa = lean_is_scalar(a);
  bool sb = lean_is_scalar(b);
  if (sa && sb) return lean_unbox(a) == lean_unbox(b);
  if (sa != sb) return false;
  if (lean_obj_tag(a) != LeanMPZ || lean_obj_tag(b) != LeanMPZ) return false;
  const LkRawMpz* ma = reinterpret_cast<const LkRawMpz*>(
      reinterpret_cast<const uint8_t*>(a) + sizeof(lean_object));
  const LkRawMpz* mb = reinterpret_cast<const LkRawMpz*>(
      reinterpret_cast<const uint8_t*>(b) + sizeof(lean_object));
  if (ma->_mp_size != mb->_mp_size || ma->_mp_size < 0) return false;
  size_t nl = static_cast<size_t>(ma->_mp_size);
  return nl == 0u || memcmp(ma->_mp_d, mb->_mp_d, nl * sizeof(uint64_t)) == 0;
}

/* P0-3: Accept ONLY raw `Expr.lit (.natVal n)`, `Nat.zero`, or exact canonical
 * `OfNat.ofNat.{0} Nat (Lit n) (instOfNatNat (Lit n))` with matching literals. */
static lean_object* expr_as_nat_obj(lean_object* e) noexcept {
  if (lean_object* raw = expr_as_raw_nat_lit(e)) return raw;
  if (expr_is_const_named(e, "Nat.zero", true)) return lean_box(0);
  PodBuf<lean_object*> args;
  lean_object* fn = get_app_fn_args(e, args);
  if (!fn || args.len != 3u) return nullptr;
  if (!expr_is_const_lvl0(fn, "OfNat.ofNat")) return nullptr;
  if (!expr_is_const_named(args.ptr[0], "Nat", true)) return nullptr;
  lean_object* n1 = expr_as_raw_nat_lit(args.ptr[1]);
  if (!n1) return nullptr;
  PodBuf<lean_object*> iargs;
  lean_object* ifn = get_app_fn_args(args.ptr[2], iargs);
  if (!ifn || iargs.len != 1u || !expr_is_const_named(ifn, "instOfNatNat", true)) return nullptr;
  lean_object* n2 = expr_as_raw_nat_lit(iargs.ptr[0]);
  if (!n2 || !nat_obj_eq(n1, n2)) return nullptr;
  return n1;
}

static bool nat_obj_to_u64(lean_object* n, uint64_t& out) noexcept {
  if (!n) return false;
  if (lean_is_scalar(n)) {
    out = static_cast<uint64_t>(lean_unbox(n));
    return true;
  }
  if (lean_obj_tag(n) != LeanMPZ) return false;
  const LkRawMpz* mp = reinterpret_cast<const LkRawMpz*>(
      reinterpret_cast<const uint8_t*>(n) + sizeof(lean_object));
  if (mp->_mp_size < 0 || mp->_mp_size > 1) return false;
  out = (mp->_mp_size == 0) ? 0ULL : mp->_mp_d[0];
  return true;
}

struct DecodedNatBytes {
  size_t len = 0u;
  const uint8_t* ptr = nullptr;
  uint64_t scalar_storage = 0ULL;
};

static bool decode_sentineled_nat(lean_object* n, DecodedNatBytes& out) noexcept {
  if (!n) return false;
  if (lean_is_scalar(n)) {
    uint64_t v = static_cast<uint64_t>(lean_unbox(n));
    if (v == 0ULL) return false;
    unsigned bit = 63u - static_cast<unsigned>(__builtin_clzll(v));
    if ((bit & 7u) != 0u) return false;
    size_t len = bit / 8u;
    if ((v >> bit) != 1ULL) return false;
    out.len = len;
    out.scalar_storage = v;
    out.ptr = reinterpret_cast<const uint8_t*>(&out.scalar_storage);
    return true;
  }
  if (lean_obj_tag(n) != LeanMPZ) return false;
  const LkRawMpz* mp = reinterpret_cast<const LkRawMpz*>(
      reinterpret_cast<const uint8_t*>(n) + sizeof(lean_object));
  if (mp->_mp_size <= 0 || !mp->_mp_d) return false;
  size_t nlimbs = static_cast<size_t>(mp->_mp_size);
  uint64_t top = mp->_mp_d[nlimbs - 1u];
  if (top == 0ULL) return false;
  size_t bit = (nlimbs - 1u) * 64u + (63u - static_cast<size_t>(__builtin_clzll(top)));
  if ((bit & 7u) != 0u) return false;
  out.len = bit / 8u;
  out.ptr = reinterpret_cast<const uint8_t*>(mp->_mp_d);
  return true;
}

struct CompactBufInput {
  lean_object* orig_expr = nullptr;
  size_t total_len = 0u;
  size_t pfx_len = 0u;
  const uint8_t* pfx_ptr = nullptr;
  uint64_t scalar_storage = 0ULL;
  PodBuf<uint8_t> owned_bytes;

  const uint8_t* data() const noexcept {
    return (owned_bytes.len > 0u) ? owned_bytes.ptr : pfx_ptr;
  }
};

/* P0-3: Accept ONLY canonical `UInt8.ofNat <nat>`, exact canonical
 * `OfNat.ofNat.{0} UInt8 (Lit n) (UInt8.instOfNat (Lit n))` (`n < 256`), or
 * `UInt8.ofBitVec (BitVec.ofNat 8 <nat>)`. Reject any custom `OfNat` instance! */
static bool extract_u8_expr(lean_object* e, uint8_t& out) noexcept {
  PodBuf<lean_object*> args;
  lean_object* fn = get_app_fn_args(e, args);
  if (!fn) return false;
  if (expr_is_const_named(fn, "UInt8.ofNat", true) && args.len == 1u) {
    uint64_t v = 0;
    if (!nat_obj_to_u64(expr_as_nat_obj(args.ptr[0]), v)) return false;
    out = static_cast<uint8_t>(v & 0xFFu);
    return true;
  }
  if (expr_is_const_lvl0(fn, "OfNat.ofNat") && args.len == 3u) {
    if (!expr_is_const_named(args.ptr[0], "UInt8", true)) return false;
    lean_object* n1 = expr_as_raw_nat_lit(args.ptr[1]);
    if (!n1) return false;
    PodBuf<lean_object*> iargs;
    lean_object* ifn = get_app_fn_args(args.ptr[2], iargs);
    if (!ifn || iargs.len != 1u || !expr_is_const_named(ifn, "UInt8.instOfNat", true)) {
      return false;
    }
    lean_object* n2 = expr_as_raw_nat_lit(iargs.ptr[0]);
    if (!n2 || !nat_obj_eq(n1, n2)) return false;
    uint64_t v = 0;
    if (!nat_obj_to_u64(n1, v) || v >= 256ULL) return false;
    out = static_cast<uint8_t>(v);
    return true;
  }
  if (expr_is_const_named(fn, "UInt8.ofBitVec", true) && args.len == 1u) {
    PodBuf<lean_object*> bargs;
    lean_object* bfn = get_app_fn_args(args.ptr[0], bargs);
    if (bfn && expr_is_const_named(bfn, "BitVec.ofNat", true) && bargs.len == 2u) {
      uint64_t w = 0, v = 0;
      if (!nat_obj_to_u64(expr_as_nat_obj(bargs.ptr[0]), w) || w != 8ULL) return false;
      if (!nat_obj_to_u64(expr_as_nat_obj(bargs.ptr[1]), v)) return false;
      out = static_cast<uint8_t>(v & 0xFFu);
      return true;
    }
  }
  return false;
}

static bool decode_compact_bytearray_expr(lean_object* e, CompactBufInput& out) noexcept {
  out = CompactBufInput{};
  out.orig_expr = e;
  PodBuf<lean_object*> args;
  lean_object* fn = get_app_fn_args(e, args);
  if (!fn) return false;

  if (args.len == 0u && expr_is_const_named(fn, "ByteArray.empty", true)) {
    out.total_len = 0u;
    out.pfx_len = 0u;
    return true;
  }
  if (args.len == 1u && expr_is_const_named(fn, "LeanQbe.T.Native.zeroByteArray", true)) {
    uint64_t n = 0;
    if (!nat_obj_to_u64(expr_as_nat_obj(args.ptr[0]), n) || n > kQbe3MaxBytes) return false;
    out.total_len = static_cast<size_t>(n);
    out.pfx_len = 0u;
    return true;
  }
  if (args.len == 3u && expr_is_const_named(fn, "LeanQbe.T.Native.paddedByteArray", true)) {
    uint64_t pfx_len = 0, total_len = 0;
    if (!nat_obj_to_u64(expr_as_nat_obj(args.ptr[0]), pfx_len)) return false;
    if (!nat_obj_to_u64(expr_as_nat_obj(args.ptr[2]), total_len)) return false;
    if (pfx_len > total_len || total_len > kQbe3MaxBytes) return false;
    DecodedNatBytes dec;
    if (!decode_sentineled_nat(expr_as_nat_obj(args.ptr[1]), dec)) return false;
    if (dec.len != static_cast<size_t>(pfx_len)) return false;
    out.total_len = static_cast<size_t>(total_len);
    out.pfx_len = dec.len;
    out.scalar_storage = dec.scalar_storage;
    out.pfx_ptr = (dec.ptr == reinterpret_cast<const uint8_t*>(&dec.scalar_storage))
        ? reinterpret_cast<const uint8_t*>(&out.scalar_storage)
        : dec.ptr;
    return true;
  }
  if (args.len == 1u &&
      expr_is_const_named(fn, "LeanQbe.T.Native.SizedBytes.toByteArray", true)) {
    PodBuf<lean_object*> sargs;
    lean_object* sfn = get_app_fn_args(args.ptr[0], sargs);
    if (!sfn || sargs.len != 2u ||
        !expr_is_const_named(sfn, "LeanQbe.T.Native.SizedBytes.mk", true)) {
      return false;
    }
    uint64_t len = 0;
    if (!nat_obj_to_u64(expr_as_nat_obj(sargs.ptr[0]), len) || len > kQbe3MaxBytes) return false;
    DecodedNatBytes dec;
    if (!decode_sentineled_nat(expr_as_nat_obj(sargs.ptr[1]), dec)) return false;
    if (dec.len != static_cast<size_t>(len)) return false;
    out.total_len = dec.len;
    out.pfx_len = dec.len;
    out.scalar_storage = dec.scalar_storage;
    out.pfx_ptr = (dec.ptr == reinterpret_cast<const uint8_t*>(&dec.scalar_storage))
        ? reinterpret_cast<const uint8_t*>(&out.scalar_storage)
        : dec.ptr;
    return true;
  }
  if (args.len == 1u && expr_is_const_named(fn, "LeanQbe.T.Native.decodeByteArray", true)) {
    DecodedNatBytes dec;
    if (!decode_sentineled_nat(expr_as_nat_obj(args.ptr[0]), dec)) return false;
    if (dec.len > kQbe3MaxBytes) return false;
    out.total_len = dec.len;
    out.pfx_len = dec.len;
    out.scalar_storage = dec.scalar_storage;
    out.pfx_ptr = (dec.ptr == reinterpret_cast<const uint8_t*>(&dec.scalar_storage))
        ? reinterpret_cast<const uint8_t*>(&out.scalar_storage)
        : dec.ptr;
    return true;
  }
  if (args.len == 1u && expr_is_const_named(fn, "ByteArray.mk", true)) {
    PodBuf<lean_object*> aargs;
    lean_object* afn = get_app_fn_args(args.ptr[0], aargs);
    if (!afn || aargs.len != 2u || !expr_is_const_lvl0(afn, "Array.mk")) return false;
    if (!expr_is_const_named(aargs.ptr[0], "UInt8", true)) return false;
    lean_object* cur = aargs.ptr[1];
    PodBuf<lean_object*> largs;
    for (;;) {
      lean_object* lfn = get_app_fn_args(cur, largs);
      if (!lfn) return false;
      if (largs.len == 1u && expr_is_const_lvl0(lfn, "List.nil")) {
        if (!expr_is_const_named(largs.ptr[0], "UInt8", true)) return false;
        break;
      }
      if (largs.len == 3u && expr_is_const_lvl0(lfn, "List.cons")) {
        if (!expr_is_const_named(largs.ptr[0], "UInt8", true)) return false;
        uint8_t b = 0;
        if (!extract_u8_expr(largs.ptr[1], b) || !out.owned_bytes.push(b)) return false;
        if (out.owned_bytes.len > kQbe3MaxBytes) return false;
        cur = largs.ptr[2];
        continue;
      }
      return false;
    }
    out.total_len = out.owned_bytes.len;
    out.pfx_len = out.owned_bytes.len;
    return true;
  }
  return false;
}

struct MappedCodeBlob {
  void*    base = nullptr;
  size_t   size = 0u;
  uint64_t hash64 = 0u;
  uint8_t* bytes = nullptr;
};

/* P1-1: Strict 4-pointer + quotInit environment stamp for cache keying. */
struct KEnvStamp {
  lean_object* header_obj = nullptr;
  lean_object* exts_obj   = nullptr;
  lean_object* map1_obj   = nullptr;
  lean_object* map2_obj   = nullptr;
  uint8_t      quot_init  = 0u;

  bool eq(const KEnvStamp& o) const noexcept {
    return header_obj == o.header_obj && exts_obj == o.exts_obj &&
        map1_obj == o.map1_obj && map2_obj == o.map2_obj && quot_init == o.quot_init;
  }
  bool eq_imported(const KEnvStamp& o) const noexcept {
    return header_obj == o.header_obj &&
        map1_obj == o.map1_obj && quot_init == o.quot_init;
  }
  void inc_all() noexcept {
    if (header_obj) lean_inc(header_obj);
    if (exts_obj)   lean_inc(exts_obj);
    if (map1_obj)   lean_inc(map1_obj);
    if (map2_obj)   lean_inc(map2_obj);
  }
  void dec_all() noexcept {
    if (header_obj) { lean_dec(header_obj); header_obj = nullptr; }
    if (exts_obj)   { lean_dec(exts_obj);   exts_obj = nullptr; }
    if (map1_obj)   { lean_dec(map1_obj);   map1_obj = nullptr; }
    if (map2_obj)   { lean_dec(map2_obj);   map2_obj = nullptr; }
    quot_init = 0u;
  }
};

struct LookupEntry {
  KEnvStamp    stamp{};
  uint8_t      req_qbe3 = 0u;
  uint8_t      opt_level = 0u;
  StrBuf       mod_key;
  StrBuf       fn_key;
  LkPhoasJitCode code{};
};

/* P1-1: Monotonic `map₁` identity UIDs held with `lean_inc` to prevent pointer-reuse ABA.
 * Keyed on immutable `(header_obj, map1_obj, quot_init)` so normal `addDecl`s in a file reuse
 * `envPinnedCache`/`std3VerifiedCache` while Lean's `importStamp?` checks extension mutations. */
struct Map1IdEntry {
  lean_object* header_obj = nullptr;
  lean_object* map1_obj   = nullptr;
  uint8_t      quot_init  = 0u;
  uint64_t     uid        = 0ULL;
};

constexpr size_t kMaxMap1Ids = 64u;
static Map1IdEntry g_map1_ids[kMaxMap1Ids];
static size_t g_map1_id_len = 0u;
static uint64_t g_next_map1_uid = 1ULL;

static void release_map1_entry(Map1IdEntry& e) noexcept {
  if (e.header_obj) { lean_dec(e.header_obj); e.header_obj = nullptr; }
  if (e.map1_obj)   { lean_dec(e.map1_obj);   e.map1_obj = nullptr; }
  e.quot_init = 0u;
  e.uid = 0ULL;
}

static uint64_t get_or_assign_map1_uid_locked(const KEnvStamp& st) noexcept {
  for (size_t i = 0u; i < g_map1_id_len; i++) {
    const Map1IdEntry& e = g_map1_ids[i];
    if (e.header_obj == st.header_obj && e.map1_obj == st.map1_obj &&
        e.quot_init == st.quot_init) {
      return e.uid;
    }
  }
  if (g_map1_id_len >= kMaxMap1Ids) {
    release_map1_entry(g_map1_ids[0]);
    for (size_t i = 1u; i < g_map1_id_len; i++) {
      g_map1_ids[i - 1u] = g_map1_ids[i];
    }
    g_map1_id_len--;
  }
  uint64_t uid = g_next_map1_uid++;
  if (uid == 0ULL) uid = g_next_map1_uid++;
  Map1IdEntry& ent = g_map1_ids[g_map1_id_len++];
  ent.header_obj = st.header_obj;
  ent.map1_obj = st.map1_obj;
  ent.quot_init = st.quot_init;
  ent.uid = uid;
  lean_inc(ent.header_obj);
  lean_inc(ent.map1_obj);
  return uid;
}

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_qbe3_arena_mtx = PTHREAD_MUTEX_INITIALIZER;
static void* g_so_handle = nullptr;
static LeanGateEnvFn g_gate_elab_fn = nullptr;
static LeanGateEnvFn g_gate_kernel_fn = nullptr;
static LeanGateQbe3Fn g_gate_qbe3_elab_fn = nullptr;
static LeanGateQbe3Fn g_gate_qbe3_kernel_fn = nullptr;
static LeanCompileDirectFn g_compile_direct_fn = nullptr;
static bool g_initialized = false;

static PodBuf<MappedCodeBlob> g_code_blobs;
/* Tier-1: Exact `(caller kenv stamp, req_qbe3, mod, fn)` lookup cache (non-hwp callers). */
static LookupEntry g_lookup_cache[kMaxLookupEntries];
static size_t g_lookup_len = 0u;
/* Tier-1b: Post-gate `(ir_env kenv stamp, mod, fn)` compiled-code cache (always runs gate!). */
static LookupEntry g_ir_code_cache[kMaxLookupEntries];
static size_t g_ir_code_len = 0u;
static LkPhoasJitStats g_stats{};

static void release_lookup_entry(LookupEntry& e) noexcept {
  e.stamp.dec_all();
  e.mod_key = StrBuf{};
  e.fn_key = StrBuf{};
}

static bool run_lean_init(void* handle, const char* sym, char* err_buf, size_t err_cap) {
  void* raw = dlsym(handle, sym);
  if (!raw) {
    set_err(err_buf, err_cap, "missing initializer symbol '%s': %s", sym, dlerror());
    return false;
  }
  auto fn = reinterpret_cast<LeanInitFn>(raw);
  lean_object* res = fn(0u);
  if (!res) {
    set_err(err_buf, err_cap, "initializer '%s' returned NULL", sym);
    return false;
  }
  if (lean_io_result_is_error(res)) {
    lean_object* err_obj = lean_io_result_get_error(res);
    set_err(err_buf, err_cap, "initializer '%s' returned IO error (tag=%u)",
            sym, lean_is_scalar(err_obj) ? (unsigned)lean_unbox(err_obj) : lean_obj_tag(err_obj));
    lean_dec_ref(res);
    return false;
  }
  lean_dec_ref(res);
  return true;
}

static int init_locked(const char* so_path, char* err_buf, size_t err_cap) {
  if (g_initialized) return LK_PHOAS_JIT_OK;
  const char* path = so_path;
  if (!path || path[0] == '\0') path = getenv("LK_PHOAS_JIT_SO");
  if (!path || path[0] == '\0') path = "libleanqbe_phoas_jit.so";

  void* handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
  if (!handle) {
    set_err(err_buf, err_cap, "dlopen('%s') failed: %s", path, dlerror());
    return LK_PHOAS_JIT_ERR_INIT;
  }

  const char* kInits[] = {
    "runtime_initialize_LeanQbe_LeanQbe_T_Amd64_Native_QbePhoasJitBridge",
    "meta_initialize_LeanQbe_LeanQbe_T_Native_Std3GuardElab",
    "runtime_initialize_LeanQbe_LeanQbe_T_Native_QbePhoasJitBridgeElab",
    "meta_initialize_LeanQbe_LeanQbe_T_Native_QbePhoasJitBridgeElab",
    "meta_initialize_LeanQbe_LeanQbe_T_Amd64_Native_QbePhoasJitBridge",
  };
  for (const char* sym : kInits) {
    if (!run_lean_init(handle, sym, err_buf, err_cap)) {
      dlclose(handle);
      return LK_PHOAS_JIT_ERR_INIT;
    }
  }

  void* sym_elab = dlsym(handle, "lk_phoas_jit_gate_elab_env_x64");
  void* sym_kern = dlsym(handle, "lk_phoas_jit_gate_kernel_env_x64");
  void* sym_q3_e = dlsym(handle, "lk_phoas_jit_gate_qbe3wp_env_x64");
  void* sym_q3_k = dlsym(handle, "lk_phoas_jit_gate_qbe3wp_kenv_x64");
  void* sym_dir  = dlsym(handle, "lk_phoas_jit_compile_direct_x64");
  if (!sym_elab || !sym_kern || !sym_q3_e || !sym_q3_k || !sym_dir) {
    set_err(err_buf, err_cap, "missing exported compiler bridge symbols in '%s'", path);
    dlclose(handle);
    return LK_PHOAS_JIT_ERR_INIT;
  }

  g_so_handle = handle;
  g_gate_elab_fn = reinterpret_cast<LeanGateEnvFn>(sym_elab);
  g_gate_kernel_fn = reinterpret_cast<LeanGateEnvFn>(sym_kern);
  g_gate_qbe3_elab_fn = reinterpret_cast<LeanGateQbe3Fn>(sym_q3_e);
  g_gate_qbe3_kernel_fn = reinterpret_cast<LeanGateQbe3Fn>(sym_q3_k);
  g_compile_direct_fn = reinterpret_cast<LeanCompileDirectFn>(sym_dir);
  g_initialized = true;
  return LK_PHOAS_JIT_OK;
}

static bool extract_kenv_stamp(lean_object* kenv, KEnvStamp& out) noexcept {
  out = KEnvStamp{};
  if (!kenv || lean_is_scalar(kenv)) return false;
  unsigned nobjs = lean_ctor_num_objs(kenv);
  if (nobjs < 8u) return false;
  lean_object* consts = lean_ctor_get(kenv, 0u);
  if (!consts || lean_is_scalar(consts) || lean_ctor_num_objs(consts) < 2u) return false;
  out.map1_obj = lean_ctor_get(consts, 0u);
  out.map2_obj = lean_ctor_get(consts, 1u);
  out.exts_obj = lean_ctor_get(kenv, 3u);
  out.header_obj = lean_ctor_get(kenv, 7u);
  out.quot_init = lean_ctor_get_uint8(kenv, nobjs * sizeof(void*));
  return out.header_obj && out.exts_obj && out.map1_obj && out.map2_obj;
}

static int mmap_code_wx_locked(
    const uint8_t* bytes,
    size_t len,
    void*& out_base,
    uint64_t& out_hash64,
    char* err_buf,
    size_t err_cap) {
  if (!bytes || len == 0u || len >= kMaxCodeBytes) {
    set_err(err_buf, err_cap, "empty or oversized code image (%zu bytes)", len);
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  uint64_t h = fnv1a_64(bytes, len);
  for (size_t i = 0u; i < g_code_blobs.len; i++) {
    const MappedCodeBlob& blob = g_code_blobs.ptr[i];
    if (blob.hash64 == h && blob.size == len && memcmp(blob.bytes, bytes, len) == 0) {
      out_base = blob.base;
      out_hash64 = h;
      return LK_PHOAS_JIT_OK;
    }
  }

  uint64_t t0 = monotonic_ns();
  void* base = mmap(nullptr, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) {
    set_err(err_buf, err_cap, "code mmap(%zu) failed: errno=%d", len, errno);
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  uintptr_t addr = reinterpret_cast<uintptr_t>(base);
  if (addr + len >= kMaxAddr63) {
    munmap(base, len);
    set_err(err_buf, err_cap, "code mapping exceeds 2^63");
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  memcpy(base, bytes, len);
  if (mprotect(base, len, PROT_READ | PROT_EXEC) != 0) {
    int e = errno;
    munmap(base, len);
    set_err(err_buf, err_cap, "mprotect(PROT_READ|PROT_EXEC) denied: errno=%d", e);
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  __builtin___clear_cache(static_cast<char*>(base), static_cast<char*>(base) + len);
  if (memcmp(base, bytes, len) != 0) {
    munmap(base, len);
    set_err(err_buf, err_cap, "code readback verification mismatch");
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  g_stats.total_mmap_ns += (monotonic_ns() - t0);

  uint8_t* copy = static_cast<uint8_t*>(malloc(len));
  if (!copy) {
    munmap(base, len);
    set_err(err_buf, err_cap, "OOM copying code bytes");
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  memcpy(copy, bytes, len);
  MappedCodeBlob blob{ base, len, h, copy };
  if (!g_code_blobs.push(blob)) {
    free(copy);
    munmap(base, len);
    set_err(err_buf, err_cap, "OOM growing code blob table");
    return LK_PHOAS_JIT_ERR_MMAP;
  }
  out_base = base;
  out_hash64 = h;
  return LK_PHOAS_JIT_OK;
}

static bool page_all_zero(const uint8_t* p, size_t n) noexcept {
  size_t i = 0u;
  while (i + 8u <= n) {
    uint64_t w;
    memcpy(&w, p + i, 8u);
    if (w != 0ULL) return false;
    i += 8u;
  }
  while (i < n) {
    if (p[i] != 0u) return false;
    i++;
  }
  return true;
}

/* P0-4: Inspect `/proc/self/pagemap` checking `(entry & ((1ULL << 63) | (1ULL << 62))) != 0`
 * (page present in RAM OR paged out to swap!). An untouched anonymous demand-zero page has
 * BOTH bit 63 = 0 AND bit 62 = 0. Fails safe (marks all pages touched) on any error/short read. */
static void read_pagemap_touched(
    const uint8_t* mapped_ptr, size_t num_pages, PodBuf<uint8_t>& touched) noexcept {
  memset(touched.ptr, 1, num_pages);
  int fd = open("/proc/self/pagemap", O_RDONLY | O_CLOEXEC);
  if (fd < 0) return;
  PodBuf<uint64_t> entries;
  if (!entries.resize(num_pages)) {
    close(fd);
    return;
  }
  uintptr_t vpn = reinterpret_cast<uintptr_t>(mapped_ptr) / 4096u;
  off_t base_off = static_cast<off_t>(vpn * sizeof(uint64_t));
  size_t need = num_pages * sizeof(uint64_t);
  size_t got = 0u;
  uint8_t* dst = reinterpret_cast<uint8_t*>(entries.ptr);
  while (got < need) {
    ssize_t r = pread(fd, dst + got, need - got, base_off + static_cast<off_t>(got));
    if (r < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return;
    }
    if (r == 0) {
      close(fd);
      return; /* short read -> fail-safe full scan */
    }
    got += static_cast<size_t>(r);
  }
  close(fd);
  constexpr uint64_t kPresentOrSwapped = (1ULL << 63) | (1ULL << 62);
  for (size_t pg = 0u; pg < num_pages; pg++) {
    touched.ptr[pg] = ((entries.ptr[pg] & kPresentOrSwapped) != 0ULL) ? 1u : 0u;
  }
}

static lean_object* encode_arena_buf_to_expr(
    const uint8_t* mapped_ptr,
    const CompactBufInput& inp) {
  const size_t len = inp.total_len;
  if (len == 0u) {
    lean_inc(inp.orig_expr);
    return inp.orig_expr;
  }

  const size_t num_pages = (len + 4095u) / 4096u;
  PodBuf<uint8_t> touched;
  if (!touched.resize(num_pages)) return nullptr;
  read_pagemap_touched(mapped_ptr, num_pages, touched);

  bool unchanged = true;
  const uint8_t* in_pfx = inp.data();
  const size_t pfx_len = inp.pfx_len;
  for (size_t pg = 0u; pg < num_pages && unchanged; pg++) {
    size_t off = pg * 4096u;
    size_t chunk = (len - off < 4096u) ? (len - off) : 4096u;
    bool may_be_nz = (touched.ptr[pg] != 0u);
    if (off >= pfx_len) {
      if (may_be_nz && !page_all_zero(mapped_ptr + off, chunk)) unchanged = false;
    } else if (off + chunk <= pfx_len) {
      if (!may_be_nz) {
        if (!page_all_zero(in_pfx + off, chunk)) unchanged = false;
      } else {
        if (memcmp(mapped_ptr + off, in_pfx + off, chunk) != 0) unchanged = false;
      }
    } else {
      size_t head = pfx_len - off;
      size_t tail = chunk - head;
      if (!may_be_nz) {
        if (!page_all_zero(in_pfx + off, head)) unchanged = false;
      } else {
        if (memcmp(mapped_ptr + off, in_pfx + off, head) != 0 ||
            !page_all_zero(mapped_ptr + pfx_len, tail)) {
          unchanged = false;
        }
      }
    }
  }
  if (unchanged) {
    lean_inc(inp.orig_expr);
    return inp.orig_expr;
  }

  size_t nz = 0u;
  for (size_t pg = num_pages; pg > 0u; pg--) {
    if (touched.ptr[pg - 1u] == 0u) continue;
    size_t off = (pg - 1u) * 4096u;
    size_t hi = (len < off + 4096u) ? len : (off + 4096u);
    for (size_t k = hi; k > off; k--) {
      if (mapped_ptr[k - 1u] != 0u) {
        nz = k;
        break;
      }
    }
    if (nz > 0u) break;
  }

  if (nz == 0u) {
    return lean_expr_mk_app(
        mk_const_expr0("LeanQbe.T.Native.zeroByteArray"),
        mk_nat_lit_u64(static_cast<uint64_t>(len)));
  }

  lean_object* pfx_nat_expr = encode_bytes_to_nat_lit(mapped_ptr, nz);
  if (!pfx_nat_expr) return nullptr;
  return mk_app3(
      mk_const_expr0("LeanQbe.T.Native.paddedByteArray"),
      mk_nat_lit_u64(static_cast<uint64_t>(nz)),
      pfx_nat_expr,
      mk_nat_lit_u64(static_cast<uint64_t>(len)));
}

static lean_object* mk_qbe3_result_expr(
    uint64_t rc, lean_object* b0_out, lean_object* b1_out, lean_object* b2_out) {
  lean_object* ba_ty = mk_const_expr0("ByteArray");
  lean_object* u64_ty = mk_const_expr0("UInt64");
  lean_object* prod_c = lean_expr_mk_const(mk_name_dotted("Prod"), mk_lvl_zero_list2());
  lean_object* prod_mk_c = lean_expr_mk_const(mk_name_dotted("Prod.mk"), mk_lvl_zero_list2());

  lean_inc(prod_c);
  lean_inc(ba_ty);
  lean_inc(ba_ty);
  lean_object* ty_ba2 = mk_app2(prod_c, ba_ty, ba_ty);

  lean_inc(ba_ty);
  lean_inc(ty_ba2);
  lean_object* ty_ba3 = mk_app2(prod_c, ba_ty, ty_ba2);

  lean_inc(prod_mk_c);
  lean_inc(ba_ty);
  lean_inc(ba_ty);
  lean_object* p12 = mk_app4(prod_mk_c, ba_ty, ba_ty, b1_out, b2_out);

  lean_inc(prod_mk_c);
  lean_object* p012 = mk_app4(prod_mk_c, ba_ty, ty_ba2, b0_out, p12);

  lean_object* rc_expr = lean_expr_mk_app(
      mk_const_expr0("UInt64.ofNat"), mk_nat_lit_u64(rc));
  return mk_app4(prod_mk_c, u64_ty, ty_ba3, rc_expr, p012);
}

static void cache_insert_locked(
    LookupEntry* tbl, size_t& tbl_len,
    const KEnvStamp& st, uint8_t req_qbe3, uint8_t opt_level,
    const StrBuf& mod_key, const StrBuf& fn_key, const LkPhoasJitCode& code) noexcept {
  for (size_t i = 0u; i < tbl_len; i++) {
    if (tbl[i].stamp.eq(st) && tbl[i].req_qbe3 == req_qbe3 && tbl[i].opt_level == opt_level &&
        tbl[i].mod_key.eq(mod_key) && tbl[i].fn_key.eq(fn_key)) {
      tbl[i].code = code;
      return;
    }
  }
  StrBuf mk, fk;
  if (!mk.assign_bytes(mod_key.ptr, mod_key.len) || !fk.assign_bytes(fn_key.ptr, fn_key.len)) {
    return; /* fail closed on OOM: do not evict or insert truncated key */
  }
  if (tbl_len >= kMaxLookupEntries) {
    release_lookup_entry(tbl[0]);
    for (size_t i = 1u; i < tbl_len; i++) {
      tbl[i - 1u] = static_cast<LookupEntry&&>(tbl[i]);
    }
    tbl_len--;
  }
  LookupEntry& ent = tbl[tbl_len++];
  ent = LookupEntry{};
  ent.stamp = st;
  ent.stamp.inc_all();
  ent.req_qbe3 = req_qbe3;
  ent.opt_level = opt_level;
  ent.mod_key = static_cast<StrBuf&&>(mk);
  ent.fn_key = static_cast<StrBuf&&>(fk);
  ent.code = code;
}

/* Shared compile-and-load core:
 * - When `hwp_expr == NULL`: uses Tier-1 exact 4-pointer env cache, then runs `gate_env`.
 * - When `hwp_expr != NULL`: ALWAYS runs `gate_qbe3wp` (P0-1 `hwp` std3 proof gate +
 *   P0-2 `EnvPinned`/`Quot.init` + P0-5 full-closure IR check!), then checks Tier-1b post-gate
 *   IR-env code cache so compiled x86-64 machine code is still reused across `addDecl`s! */
static int compile_and_load_core(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_const_name,
    const char* fn_name,
    size_t fn_len,
    uint8_t req_qbe3,
    lean_object* hwp_expr,
    lean_object* exp_ty_expr,
    LkPhoasJitCode* out_code,
    char* err_buf,
    size_t err_cap) {
  if (!env || !mod_const_name || !fn_name || fn_len == 0u ||
      memchr(fn_name, '\0', fn_len) != nullptr || !out_code) {
    set_err(err_buf, err_cap, "invalid NULL, empty, or NUL-containing argument");
    return LK_PHOAS_JIT_ERR_ARGS;
  }
  memset(out_code, 0, sizeof(*out_code));

  StrBuf mod_key;
  if (lean_is_scalar(mod_const_name) ||
      !lean_name_to_injective_key(mod_const_name, mod_key) || mod_key.len <= 1u) {
    set_err(err_buf, err_cap, "invalid mod_const_name Lean.Name");
    return LK_PHOAS_JIT_ERR_ARGS;
  }
  StrBuf fn_key;
  if (!fn_key.assign_bytes(fn_name, fn_len)) {
    set_err(err_buf, err_cap, "OOM copying fn_name");
    return LK_PHOAS_JIT_ERR_ARGS;
  }

  lean_object* kenv_owned = nullptr;
  lean_object* kenv_borrow = env;
  if (!is_kernel_env) {
    lean_inc(env);
    kenv_owned = lean_elab_environment_to_kernel_env(env);
    kenv_borrow = kenv_owned;
  }

  KEnvStamp caller_stamp{};
  bool have_stamp = extract_kenv_stamp(kenv_borrow, caller_stamp);
  uint8_t opt_level = read_opt_level();
  uint64_t map1_uid = 0ULL;

  {
    MutexGuard lk(&g_mu);
    g_stats.compile_calls++;
    int init_rc = init_locked(nullptr, err_buf, err_cap);
    if (init_rc != LK_PHOAS_JIT_OK) {
      g_stats.compile_errors++;
      if (kenv_owned) lean_dec(kenv_owned);
      return init_rc;
    }

    if (have_stamp) {
      map1_uid = get_or_assign_map1_uid_locked(caller_stamp);
    }

    if (!hwp_expr && have_stamp) {
      for (size_t i = 0u; i < g_lookup_len; i++) {
        const LookupEntry& e = g_lookup_cache[i];
        if (e.stamp.eq(caller_stamp) && (e.req_qbe3 >= req_qbe3) &&
            e.opt_level == opt_level && e.mod_key.eq(mod_key) && e.fn_key.eq(fn_key)) {
          *out_code = e.code;
          out_code->cache_hit = 1u;
          g_stats.cache_hits++;
          if (kenv_owned) lean_dec(kenv_owned);
          return LK_PHOAS_JIT_OK;
        }
      }
    }
  }

  /* Run Lean gate (`EnvPinned` + `Quot.init` + optional P0-1 `hwp` std3 proof gate +
   * `Std3Guard` on `mod` + P0-5 full-closure IR check). */
  uint64_t t_comp0 = monotonic_ns();
  lean_object* gate_io = nullptr;
  if (hwp_expr != nullptr) {
    lean_inc(env);
    lean_inc(mod_const_name);
    lean_inc(hwp_expr);
    lean_inc(exp_ty_expr);
    LeanGateQbe3Fn gfn = is_kernel_env ? g_gate_qbe3_kernel_fn : g_gate_qbe3_elab_fn;
    gate_io = gfn(env, mod_const_name, hwp_expr, exp_ty_expr, map1_uid);
  } else {
    lean_inc(env);
    lean_inc(mod_const_name);
    LeanGateEnvFn gfn = is_kernel_env ? g_gate_kernel_fn : g_gate_elab_fn;
    gate_io = gfn(env, mod_const_name, req_qbe3, map1_uid);
  }

  if (!gate_io || lean_io_result_is_error(gate_io)) {
    uint64_t compile_dt = monotonic_ns() - t_comp0;
    {
      MutexGuard lk(&g_mu);
      g_stats.cache_misses++;
      g_stats.compile_errors++;
      g_stats.total_compile_ns += compile_dt;
    }
    set_err(err_buf, err_cap, "Lean Std3Guard/EnvPinned gate returned IO error");
    if (gate_io) lean_dec_ref(gate_io);
    if (kenv_owned) lean_dec(kenv_owned);
    return LK_PHOAS_JIT_ERR_GATE;
  }

  lean_object* gate_exc = lean_io_result_get_value(gate_io);
  if (lean_is_scalar(gate_exc) || lean_obj_tag(gate_exc) != 1u) {
    uint64_t compile_dt = monotonic_ns() - t_comp0;
    {
      MutexGuard lk(&g_mu);
      g_stats.cache_misses++;
      g_stats.compile_errors++;
      g_stats.total_compile_ns += compile_dt;
    }
    if (!lean_is_scalar(gate_exc) && lean_obj_tag(gate_exc) == 0u) {
      set_err(err_buf, err_cap, "%s", lean_string_cstr(lean_ctor_get(gate_exc, 0u)));
    } else {
      set_err(err_buf, err_cap, "Lean Std3Guard/EnvPinned gate returned malformed Except");
    }
    lean_dec_ref(gate_io);
    if (kenv_owned) lean_dec(kenv_owned);
    return LK_PHOAS_JIT_ERR_GATE;
  }

  lean_object* gate_pair = lean_ctor_get(gate_exc, 0u);
  lean_object* ir_env = lean_ctor_get(gate_pair, 0u);
  lean_object* gate_tail = lean_ctor_get(gate_pair, 1u);
  lean_object* eval_const_name = lean_ctor_get(gate_tail, 0u);
  lean_object* gate_flags_obj = lean_ctor_get(gate_tail, 1u);
  size_t gate_flags = lean_usize_of_nat(gate_flags_obj);
  uint8_t ir_imp_clean = ((gate_flags & 2u) != 0u) ? 1u : 0u;
  lean_inc(ir_env);
  lean_object* ir_kenv = lean_elab_environment_to_kernel_env(ir_env);
  KEnvStamp ir_stamp{};
  bool have_ir_stamp = extract_kenv_stamp(ir_kenv, ir_stamp);

  /* Tier-1b post-gate code cache: gate + hwp proof check ALREADY PASSED; reuse compiled
   * x86-64 machine code if `ir_env` matches (ignoring unrelated local `map₂` theorems ONLY
   * when `gate_flags & 2` certified `modConst` is purely imported with zero `map₂` shadows). */
  if (have_ir_stamp) {
    MutexGuard lk(&g_mu);
    for (size_t i = 0u; i < g_ir_code_len; i++) {
      const LookupEntry& e = g_ir_code_cache[i];
      bool stamp_ok = (ir_imp_clean && e.req_qbe3 != 0u)
          ? e.stamp.eq_imported(ir_stamp)
          : e.stamp.eq(ir_stamp);
      if (stamp_ok && e.opt_level == opt_level &&
          e.mod_key.eq(mod_key) && e.fn_key.eq(fn_key)) {
        *out_code = e.code;
        out_code->cache_hit = 1u;
        g_stats.cache_hits++;
        if (!hwp_expr && have_stamp) {
          cache_insert_locked(g_lookup_cache, g_lookup_len, caller_stamp, req_qbe3, opt_level,
                              mod_key, fn_key, e.code);
        }
        lean_dec(ir_kenv);
        lean_dec_ref(gate_io);
        if (kenv_owned) lean_dec(kenv_owned);
        return LK_PHOAS_JIT_OK;
      }
    }
    g_stats.cache_misses++;
  } else {
    MutexGuard lk(&g_mu);
    g_stats.cache_misses++;
  }

  lean_object* eval_exc = lean_eval_const(ir_env, l_Lean_Options_empty, eval_const_name);
  lean_dec_ref(gate_io);
  if (!eval_exc || lean_is_scalar(eval_exc) || lean_obj_tag(eval_exc) != 1u) {
    uint64_t compile_dt = monotonic_ns() - t_comp0;
    {
      MutexGuard lk(&g_mu);
      g_stats.compile_errors++;
      g_stats.total_compile_ns += compile_dt;
    }
    if (eval_exc && !lean_is_scalar(eval_exc) && lean_obj_tag(eval_exc) == 0u) {
      set_err(err_buf, err_cap, "phoas-jit: evalConst failed: %s",
              lean_string_cstr(lean_ctor_get(eval_exc, 0u)));
    } else {
      set_err(err_buf, err_cap, "phoas-jit: evalConst returned malformed Except");
    }
    if (eval_exc) lean_dec_ref(eval_exc);
    lean_dec(ir_kenv);
    if (kenv_owned) lean_dec(kenv_owned);
    return LK_PHOAS_JIT_ERR_GATE;
  }

  lean_object* mod_val = lean_ctor_get(eval_exc, 0u);
  lean_inc(mod_val);
  lean_dec_ref(eval_exc);

  lean_object* fn_obj = lean_mk_string_from_bytes(fn_name, fn_len);
  lean_object* exc = g_compile_direct_fn(mod_val, fn_obj, opt_level);
  uint64_t compile_dt = monotonic_ns() - t_comp0;

  if (!exc || lean_is_scalar(exc) || lean_obj_tag(exc) != 1u) {
    {
      MutexGuard lk(&g_mu);
      g_stats.compile_errors++;
      g_stats.total_compile_ns += compile_dt;
    }
    if (exc && !lean_is_scalar(exc) && lean_obj_tag(exc) == 0u) {
      set_err(err_buf, err_cap, "%s", lean_string_cstr(lean_ctor_get(exc, 0u)));
    } else {
      set_err(err_buf, err_cap, "Lean compiler/assembler bridge returned malformed Except");
    }
    if (exc) lean_dec_ref(exc);
    lean_dec(ir_kenv);
    if (kenv_owned) lean_dec(kenv_owned);
    return LK_PHOAS_JIT_ERR_GATE;
  }

  lean_object* p0 = lean_ctor_get(exc, 0u);
  lean_object* text_ba = lean_ctor_get(p0, 0u);
  lean_object* p1 = lean_ctor_get(p0, 1u);
  lean_object* entry_nat = lean_ctor_get(p1, 0u);
  lean_object* p2 = lean_ctor_get(p1, 1u);
  lean_object* arity_nat = lean_ctor_get(p2, 0u);
  lean_object* flags_nat = lean_ctor_get(p2, 1u);

  const uint8_t* text_ptr = lean_sarray_cptr(text_ba);
  size_t text_len = lean_sarray_size(text_ba);
  size_t entry_off = lean_usize_of_nat(entry_nat);
  size_t arity = lean_usize_of_nat(arity_nat);
  size_t flags = lean_usize_of_nat(flags_nat);

  if (entry_off >= text_len || arity > 6u) {
    {
      MutexGuard lk(&g_mu);
      g_stats.compile_errors++;
      g_stats.total_compile_ns += compile_dt;
    }
    set_err(err_buf, err_cap, "bad entry offset (%zu >= %zu) or arity (%zu)",
            entry_off, text_len, arity);
    lean_dec_ref(exc);
    lean_dec(ir_kenv);
    if (kenv_owned) lean_dec(kenv_owned);
    return LK_PHOAS_JIT_ERR_GATE;
  }

  LkPhoasJitCode code{};
  {
    MutexGuard lk(&g_mu);
    g_stats.total_compile_ns += compile_dt;
    void* base = nullptr;
    uint64_t hash64 = 0u;
    int mmap_rc = mmap_code_wx_locked(text_ptr, text_len, base, hash64, err_buf, err_cap);
    if (mmap_rc != LK_PHOAS_JIT_OK) {
      g_stats.compile_errors++;
      lean_dec_ref(exc);
      lean_dec(ir_kenv);
      if (kenv_owned) lean_dec(kenv_owned);
      return mmap_rc;
    }
    code.code_base = base;
    code.code_size = text_len;
    code.entry_off = entry_off;
    code.code_hash64 = hash64;
    code.arity = static_cast<uint8_t>(arity);
    code.is_3bytearray = static_cast<uint8_t>((flags & 1u) != 0u ? 1u : 0u);
    code.cache_hit = 0u;

    if (have_ir_stamp) {
      cache_insert_locked(g_ir_code_cache, g_ir_code_len, ir_stamp, ir_imp_clean, opt_level,
                          mod_key, fn_key, code);
    }
    if (!hwp_expr && have_stamp) {
      cache_insert_locked(g_lookup_cache, g_lookup_len, caller_stamp, req_qbe3, opt_level,
                          mod_key, fn_key, code);
    }
  }

  lean_dec_ref(exc);
  lean_dec(ir_kenv);
  if (kenv_owned) lean_dec(kenv_owned);
  *out_code = code;
  return LK_PHOAS_JIT_OK;
}

} /* namespace */

extern "C" {

int lk_phoas_jit_init(const char* so_path, char* err_buf, size_t err_cap) {
  MutexGuard lk(&g_mu);
  return init_locked(so_path, err_buf, err_cap);
}

int lk_phoas_jit_compile_and_load(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_const_name,
    const char* fn_name,
    LkPhoasJitCode* out_code,
    char* err_buf,
    size_t err_cap) {
  return compile_and_load_core(
      env, is_kernel_env, mod_const_name, fn_name, fn_name ? strlen(fn_name) : 0u,
      0u /* core pins */, nullptr, nullptr, out_code, err_buf, err_cap);
}

int lk_phoas_jit_call_3ba(
    const LkPhoasJitCode* code,
    const uint8_t* b0, size_t b0_len, uint8_t* out_b0,
    const uint8_t* b1, size_t b1_len, uint8_t* out_b1,
    const uint8_t* b2, size_t b2_len, uint8_t* out_b2,
    LkPhoasJit3BufResult* out_res,
    char* err_buf,
    size_t err_cap) {
  if (!code || !code->code_base || code->entry_off >= code->code_size || !out_res) {
    set_err(err_buf, err_cap, "invalid code handle or out_res");
    return LK_PHOAS_JIT_ERR_ARGS;
  }
  if (!code->is_3bytearray || code->arity != 6u) {
    set_err(err_buf, err_cap, "entry is not 3-ByteArray 6-arg signature (arity=%u)",
            (unsigned)code->arity);
    return LK_PHOAS_JIT_ERR_SIG;
  }
  if ((b0_len > 0u && !b0) || (b1_len > 0u && !b1) || (b2_len > 0u && !b2)) {
    set_err(err_buf, err_cap, "non-zero buffer length with NULL data pointer");
    return LK_PHOAS_JIT_ERR_ARGS;
  }

  size_t s0 = 0u, s1 = 0u, s2 = 0u, total = 0u;
  if (!validate_qbe3_lengths(b0_len, b1_len, b2_len, s0, s1, s2, total)) {
    set_err(err_buf, err_cap, "3-ByteArray buffers exceed qbe3MaxBytes (64 GiB)");
    return LK_PHOAS_JIT_ERR_ARENA;
  }

  MutexGuard arena_lk(&g_qbe3_arena_mtx);
  void* want_va = reinterpret_cast<void*>(static_cast<uintptr_t>(LK_QBE3_BASE_ADDR));
  void* arena = mmap(
      want_va, total, PROT_READ | PROT_WRITE,
      MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (arena != want_va) {
    int e = errno;
    if (arena != MAP_FAILED) munmap(arena, total);
    set_err(err_buf, err_cap, "fixed-VA arena mmap(0x%llx, %zu) failed: errno=%d",
            (unsigned long long)LK_QBE3_BASE_ADDR, total, e);
    return LK_PHOAS_JIT_ERR_ARENA;
  }

  uint8_t* p0 = static_cast<uint8_t*>(arena);
  uint8_t* p1 = p0 + s0;
  uint8_t* p2 = p1 + s1;
  if (b0_len > 0u) memcpy(p0, b0, b0_len);
  if (b1_len > 0u) memcpy(p1, b1, b1_len);
  if (b2_len > 0u) memcpy(p2, b2, b2_len);

  auto fn = reinterpret_cast<NativeCall6Fn>(
      static_cast<uint8_t*>(code->code_base) + code->entry_off);
  uint64_t t0 = monotonic_ns();
  uint64_t rc = fn(
      reinterpret_cast<uint64_t>(p0), static_cast<uint64_t>(b0_len),
      reinterpret_cast<uint64_t>(p1), static_cast<uint64_t>(b1_len),
      reinterpret_cast<uint64_t>(p2), static_cast<uint64_t>(b2_len));
  uint64_t exec_ns = monotonic_ns() - t0;

  if (out_b0 && b0_len > 0u) memcpy(out_b0, p0, b0_len);
  if (out_b1 && b1_len > 0u) memcpy(out_b1, p1, b1_len);
  if (out_b2 && b2_len > 0u) memcpy(out_b2, p2, b2_len);
  munmap(arena, total);

  out_res->rc = rc;
  out_res->exec_ns = exec_ns;
  {
    MutexGuard lk(&g_mu);
    g_stats.exec_calls++;
    g_stats.total_exec_ns += exec_ns;
  }
  return LK_PHOAS_JIT_OK;
}

int lk_phoas_jit_run_3ba(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_const_name,
    const char* fn_name,
    const uint8_t* b0, size_t b0_len, uint8_t* out_b0,
    const uint8_t* b1, size_t b1_len, uint8_t* out_b1,
    const uint8_t* b2, size_t b2_len, uint8_t* out_b2,
    LkPhoasJit3BufResult* out_res,
    LkPhoasJitCode* out_code,
    char* err_buf,
    size_t err_cap) {
  LkPhoasJitCode code{};
  int rc = lk_phoas_jit_compile_and_load(
      env, is_kernel_env, mod_const_name, fn_name, &code, err_buf, err_cap);
  if (rc != LK_PHOAS_JIT_OK) return rc;
  if (out_code) *out_code = code;
  return lk_phoas_jit_call_3ba(
      &code, b0, b0_len, out_b0, b1, b1_len, out_b1, b2, b2_len, out_b2,
      out_res, err_buf, err_cap);
}

lean_object* lk_phoas_jit_eval_qbe3wp_expr(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_expr,
    lean_object* fn_expr,
    lean_object* b0_expr,
    lean_object* b1_expr,
    lean_object* b2_expr,
    lean_object* hwp_expr,
    LkPhoasJitCode* out_code,
    LkPhoasJit3BufResult* out_res,
    char* err_buf,
    size_t err_cap) {
  if (!env || !mod_expr || !fn_expr || !b0_expr || !b1_expr || !b2_expr || !hwp_expr) {
    set_err(err_buf, err_cap, "qbe3wp: NULL argument (hwp_expr required)");
    return nullptr;
  }
  lean_object* me = strip_mdata(mod_expr);
  if (!me || lean_is_scalar(me) || lean_obj_tag(me) != 4u ||
      lean_ctor_get(me, 1u) != lean_box(0)) {
    set_err(err_buf, err_cap, "qbe3wp: mod must be a monomorphic constant");
    return nullptr;
  }
  lean_object* mod_name = lean_ctor_get(me, 0u);

  lean_object* fe = strip_mdata(fn_expr);
  if (!fe || lean_is_scalar(fe) || lean_obj_tag(fe) != 9u) {
    set_err(err_buf, err_cap, "qbe3wp: fn must be a string literal");
    return nullptr;
  }
  lean_object* flit = lean_ctor_get(fe, 0u);
  if (!flit || lean_is_scalar(flit) || lean_obj_tag(flit) != 1u) {
    set_err(err_buf, err_cap, "qbe3wp: fn literal is not strVal");
    return nullptr;
  }
  lean_object* fstr = lean_ctor_get(flit, 0u);
  if (!fstr || lean_is_scalar(fstr) || !lean_is_string(fstr)) {
    set_err(err_buf, err_cap, "qbe3wp: malformed fn string literal");
    return nullptr;
  }
  size_t fsz = lean_string_size(fstr);
  const char* fn_name = lean_string_cstr(fstr);
  if (fsz <= 1u || memchr(fn_name, '\0', fsz - 1u) != nullptr) {
    set_err(err_buf, err_cap, "qbe3wp: empty or NUL-containing fn literal");
    return nullptr;
  }
  size_t fn_len = fsz - 1u;

  CompactBufInput inps[3];
  if (!decode_compact_bytearray_expr(b0_expr, inps[0]) ||
      !decode_compact_bytearray_expr(b1_expr, inps[1]) ||
      !decode_compact_bytearray_expr(b2_expr, inps[2])) {
    set_err(err_buf, err_cap, "qbe3wp: unrecognized or non-canonical ByteArray input Expr");
    return nullptr;
  }

  size_t s0 = 0u, s1 = 0u, s2 = 0u, total = 0u;
  if (!validate_qbe3_lengths(
          inps[0].total_len, inps[1].total_len, inps[2].total_len, s0, s1, s2, total)) {
    set_err(err_buf, err_cap, "qbe3wp: input buffers exceed qbe3MaxBytes (64 GiB)");
    return nullptr;
  }

  /* Build expected proof type `Qbe3WpSingleton mod fn b0 b1 b2` for P0-1 std3 proof gate. */
  lean_inc(mod_expr);
  lean_inc(fn_expr);
  lean_inc(b0_expr);
  lean_inc(b1_expr);
  lean_inc(b2_expr);
  lean_object* exp_ty_expr = mk_app5(
      mk_const_expr0("LeanQbe.T.Native.Qbe3WpSingleton"),
      mod_expr, fn_expr, b0_expr, b1_expr, b2_expr);

  LkPhoasJitCode code{};
  int rc = compile_and_load_core(
      env, is_kernel_env, mod_name, fn_name, fn_len, 1u /* full Qbe3Wp pins */,
      hwp_expr, exp_ty_expr, &code, err_buf, err_cap);
  lean_dec(exp_ty_expr);
  if (rc != LK_PHOAS_JIT_OK) return nullptr;
  if (!code.is_3bytearray || code.arity != 6u) {
    set_err(err_buf, err_cap, "qbe3wp: entry '%s' is not 3-ByteArray 6-arg", fn_name);
    return nullptr;
  }
  if (out_code) *out_code = code;

  lean_object* out_expr = nullptr;
  uint64_t exec_ns = 0ULL;
  uint64_t fn_rc = 0ULL;
  {
    MutexGuard arena_lk(&g_qbe3_arena_mtx);
    void* want_va = reinterpret_cast<void*>(static_cast<uintptr_t>(LK_QBE3_BASE_ADDR));
    void* arena = mmap(
        want_va, total, PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (arena != want_va) {
      int e = errno;
      if (arena != MAP_FAILED) munmap(arena, total);
      set_err(err_buf, err_cap, "qbe3wp: fixed-VA mmap(0x%llx, %zu) failed: errno=%d",
              (unsigned long long)LK_QBE3_BASE_ADDR, total, e);
      return nullptr;
    }

    uint8_t* p0 = static_cast<uint8_t*>(arena);
    uint8_t* p1 = p0 + s0;
    uint8_t* p2 = p1 + s1;
    if (inps[0].pfx_len > 0u) memcpy(p0, inps[0].data(), inps[0].pfx_len);
    if (inps[1].pfx_len > 0u) memcpy(p1, inps[1].data(), inps[1].pfx_len);
    if (inps[2].pfx_len > 0u) memcpy(p2, inps[2].data(), inps[2].pfx_len);

    auto fn = reinterpret_cast<NativeCall6Fn>(
        static_cast<uint8_t*>(code.code_base) + code.entry_off);
    uint64_t t0 = monotonic_ns();
    fn_rc = fn(
        reinterpret_cast<uint64_t>(p0), static_cast<uint64_t>(inps[0].total_len),
        reinterpret_cast<uint64_t>(p1), static_cast<uint64_t>(inps[1].total_len),
        reinterpret_cast<uint64_t>(p2), static_cast<uint64_t>(inps[2].total_len));
    exec_ns = monotonic_ns() - t0;

    lean_object* o0 = encode_arena_buf_to_expr(p0, inps[0]);
    lean_object* o1 = encode_arena_buf_to_expr(p1, inps[1]);
    lean_object* o2 = encode_arena_buf_to_expr(p2, inps[2]);
    munmap(arena, total);

    if (o0 && o1 && o2) {
      out_expr = mk_qbe3_result_expr(fn_rc, o0, o1, o2);
    } else {
      if (o0) lean_dec(o0);
      if (o1) lean_dec(o1);
      if (o2) lean_dec(o2);
      set_err(err_buf, err_cap, "qbe3wp: OOM encoding output ByteArray Expr");
    }
  }

  if (out_res) {
    out_res->rc = fn_rc;
    out_res->exec_ns = exec_ns;
  }
  {
    MutexGuard lk(&g_mu);
    g_stats.exec_calls++;
    g_stats.total_exec_ns += exec_ns;
  }
  return out_expr;
}

int lk_phoas_jit_call6(
    const LkPhoasJitCode* code,
    uint64_t a0, uint64_t a1, uint64_t a2,
    uint64_t a3, uint64_t a4, uint64_t a5,
    uint64_t* out_rc,
    uint64_t* out_exec_ns,
    char* err_buf,
    size_t err_cap) {
  if (!code || !code->code_base || code->entry_off >= code->code_size || !out_rc) {
    set_err(err_buf, err_cap, "invalid code handle or out_rc");
    return LK_PHOAS_JIT_ERR_ARGS;
  }
  auto fn = reinterpret_cast<NativeCall6Fn>(
      static_cast<uint8_t*>(code->code_base) + code->entry_off);
  uint64_t t0 = monotonic_ns();
  uint64_t rc = fn(a0, a1, a2, a3, a4, a5);
  uint64_t exec_ns = monotonic_ns() - t0;
  *out_rc = rc;
  if (out_exec_ns) *out_exec_ns = exec_ns;
  {
    MutexGuard lk(&g_mu);
    g_stats.exec_calls++;
    g_stats.total_exec_ns += exec_ns;
  }
  return LK_PHOAS_JIT_OK;
}

void lk_phoas_jit_get_stats(LkPhoasJitStats* out_stats) {
  if (!out_stats) return;
  MutexGuard lk(&g_mu);
  *out_stats = g_stats;
}

void lk_phoas_jit_clear_lookup_cache(void) {
  MutexGuard lk(&g_mu);
  for (size_t i = 0u; i < g_lookup_len; i++) {
    release_lookup_entry(g_lookup_cache[i]);
  }
  g_lookup_len = 0u;
  for (size_t i = 0u; i < g_ir_code_len; i++) {
    release_lookup_entry(g_ir_code_cache[i]);
  }
  g_ir_code_len = 0u;
  for (size_t i = 0u; i < g_map1_id_len; i++) {
    release_map1_entry(g_map1_ids[i]);
  }
  g_map1_id_len = 0u;
}

int lk_phoas_jit_encode_name_key(
    lean_object* nm,
    char* out_buf,
    size_t out_cap,
    size_t* out_len) {
  if (!out_len) return 0;
  *out_len = 0u;
  StrBuf key;
  if (!lean_name_to_injective_key(nm, key)) return 0;
  if (key.len > out_cap || (key.len > 0u && !out_buf)) return 0;
  if (key.len > 0u) memcpy(out_buf, key.ptr, key.len);
  *out_len = key.len;
  return 1;
}

} /* extern "C" */
