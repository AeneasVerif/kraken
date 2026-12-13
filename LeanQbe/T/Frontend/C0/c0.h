#ifndef LEANQBE_T_FRONTEND_C0_H
#define LEANQBE_T_FRONTEND_C0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/*
 * Fixed-width C0 scalar types (SysV LP64)
 *
 * Bitfield portability note (>32-bit bitfields):
 *   Arithmetic directly on a bitfield wider than 32 bits (e.g. `u64 g : 40`)
 *   evaluates in the 64-bit declared integer type in C0 and clang, whereas gcc
 *   uses modular arithmetic at the bitfield width (40 bits). Use an explicit
 *   `(u64)`/`(i64)` cast before arithmetic when >32-bit bitfields must behave
 *   identically under gcc.
 */
typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int8_t   i8;
typedef int16_t  i16;
typedef int32_t  i32;
typedef int64_t  i64;
typedef float    f32;
typedef double   f64;
typedef u32      ref;

/* Explicit switch fallthrough annotation (valid in C99/C11/C++20 under -Wextra -Werror) */
#if defined(__cplusplus) && __cplusplus >= 201703L
#define fallthrough [[fallthrough]]
#elif defined(__GNUC__) || defined(__clang__)
#define fallthrough __attribute__((fallthrough))
#else
#define fallthrough ((void)0)
#endif

/* Assume and checked-abort primitives matching LeanQbe.T (.hlt / .exit "c0_abort") */
#define c0_assume(c)          \
  do {                        \
    if (!(c)) __builtin_trap(); \
  } while (0)

#ifdef C0_EXTERN_ABORT
#ifdef __cplusplus
extern "C" {
#endif
void c0_abort(i32 line);
#ifdef __cplusplus
}
#endif
#else
static inline void c0_abort(i32 line) {
  (void)line;
  __builtin_trap();
}
#endif

#define check(c)                  \
  do {                            \
    if (!(c)) c0_abort((i32)__LINE__); \
  } while (0)

/* Multi-return C99/C++20 struct & tuple helpers */
#define C0_RET2(T0, T1) struct { T0 _0; T1 _1; }
#define C0_RET3(T0, T1, T2) struct { T0 _0; T1 _1; T2 _2; }
#define C0_RET4(T0, T1, T2, T3) struct { T0 _0; T1 _1; T2 _2; T3 _3; }

#ifdef __cplusplus
#define C0_TUP2(Ty, a, b) (Ty{ (a), (b) })
#define C0_TUP3(Ty, a, b, c) (Ty{ (a), (b), (c) })
#define C0_TUP4(Ty, a, b, c, d) (Ty{ (a), (b), (c), (d) })
#define C0_TIE2(x0, x1, expr)             \
  do {                                    \
    auto _c0_r = (expr);                  \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
  } while (0)
#define C0_TIE3(x0, x1, x2, expr)         \
  do {                                    \
    auto _c0_r = (expr);                  \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
    (x2) = _c0_r._2;                      \
  } while (0)
#define C0_TIE4(x0, x1, x2, x3, expr)     \
  do {                                    \
    auto _c0_r = (expr);                  \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
    (x2) = _c0_r._2;                      \
    (x3) = _c0_r._3;                      \
  } while (0)
#else
#define C0_TUP2(Ty, a, b) ((Ty){ (a), (b) })
#define C0_TUP3(Ty, a, b, c) ((Ty){ (a), (b), (c) })
#define C0_TUP4(Ty, a, b, c, d) ((Ty){ (a), (b), (c), (d) })
#define C0_TIE2(x0, x1, expr)             \
  do {                                    \
    __typeof__(expr) _c0_r = (expr);      \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
  } while (0)
#define C0_TIE3(x0, x1, x2, expr)         \
  do {                                    \
    __typeof__(expr) _c0_r = (expr);      \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
    (x2) = _c0_r._2;                      \
  } while (0)
#define C0_TIE4(x0, x1, x2, x3, expr)     \
  do {                                    \
    __typeof__(expr) _c0_r = (expr);      \
    (x0) = _c0_r._0;                      \
    (x1) = _c0_r._1;                      \
    (x2) = _c0_r._2;                      \
    (x3) = _c0_r._3;                      \
  } while (0)
#endif

typedef C0_RET2(u64, bool) c0_u64_bool;
typedef C0_RET2(u64, u64)  c0_u64_u64;
typedef C0_RET2(u32, bool) c0_u32_bool;
typedef C0_RET2(u32, u32)  c0_u32_u32;

/* Core C0 bit/arithmetic/float intrinsics (exact parity with LeanQbe.T.OpCode) */
static inline u32 c0_rotl32(u32 x, u32 s) {
  u32 k = s & 31u;
  return (k == 0u) ? x : ((x << k) | (x >> (32u - k)));
}

static inline u32 c0_rotr32(u32 x, u32 s) {
  u32 k = s & 31u;
  return (k == 0u) ? x : ((x >> k) | (x << (32u - k)));
}

static inline u64 c0_rotl64(u64 x, u64 s) {
  u64 k = s & 63ULL;
  return (k == 0ULL) ? x : ((x << k) | (x >> (64ULL - k)));
}

static inline u64 c0_rotr64(u64 x, u64 s) {
  u64 k = s & 63ULL;
  return (k == 0ULL) ? x : ((x >> k) | (x << (64ULL - k)));
}

static inline u32 c0_clz32(u32 x) {
  return (x == 0u) ? 32u : (u32)__builtin_clz(x);
}

static inline u64 c0_clz64(u64 x) {
  return (x == 0ULL) ? 64ULL : (u64)__builtin_clzll(x);
}

static inline u32 c0_ctz32(u32 x) {
  return (x == 0u) ? 32u : (u32)__builtin_ctz(x);
}

static inline u64 c0_ctz64(u64 x) {
  return (x == 0ULL) ? 64ULL : (u64)__builtin_ctzll(x);
}

static inline u32 c0_popcnt32(u32 x) {
  return (u32)__builtin_popcount(x);
}

static inline u64 c0_popcnt64(u64 x) {
  return (u64)__builtin_popcountll(x);
}

static inline c0_u64_bool c0_addc64(u64 a, u64 b, bool cin) {
  u64 c = cin ? (u64)1 : (u64)0;
  u64 s1 = a + b;
  bool c1 = s1 < a;
  u64 s2 = s1 + c;
  bool c2 = s2 < s1;
  return C0_TUP2(c0_u64_bool, s2, (bool)(c1 || c2));
}

static inline c0_u64_bool c0_subb64(u64 a, u64 b, bool bin) {
  u64 borrow_in = bin ? (u64)1 : (u64)0;
  u64 d = a - b - borrow_in;
  bool b_out = bin ? (a <= b) : (a < b);
  return C0_TUP2(c0_u64_bool, d, b_out);
}

static inline c0_u64_u64 c0_umul128(u64 a, u64 b) {
  u64 a_lo = a & 0xFFFFFFFFULL;
  u64 a_hi = a >> 32;
  u64 b_lo = b & 0xFFFFFFFFULL;
  u64 b_hi = b >> 32;
  u64 p00 = a_lo * b_lo;
  u64 p01 = a_lo * b_hi;
  u64 p10 = a_hi * b_lo;
  u64 p11 = a_hi * b_hi;
  u64 mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  u64 lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
  u64 hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
  return C0_TUP2(c0_u64_u64, lo, hi);
}

static inline u64 c0_f64_to_bits(f64 d) {
  u64 u = 0;
  memcpy(&u, &d, sizeof(u));
  return u;
}

static inline f64 c0_bits_to_f64(u64 u) {
  f64 d = 0.0;
  memcpy(&d, &u, sizeof(d));
  return d;
}

static inline f64 c0_f64_abs(f64 d) {
  return c0_bits_to_f64(c0_f64_to_bits(d) & 0x7FFFFFFFFFFFFFFFULL);
}

static inline f64 c0_f64_sqrt(f64 d) {
  return __builtin_sqrt(d);
}

static inline f64 c0_f64_fma(f64 a, f64 b, f64 c) {
  return __builtin_fma(a, b, c);
}

static inline f64 c0_f64_min(f64 a, f64 b) {
  return (a < b) ? a : b;
}

static inline f64 c0_f64_max(f64 a, f64 b) {
  return (a > b) ? a : b;
}

static inline u64 c0_f64_to_u64_sat(f64 d) {
  if (!(d >= 0.0)) return (u64)0;
  if (!(d < 18446744073709551616.0)) return ~(u64)0;
  return (u64)d;
}

static inline void c0_prefetch0(const void *p) {
  (void)p;
}

static inline void c0_prefetch1(const void *p) {
  (void)p;
}

/* Packed 256-bit 4xf64 vector type and intrinsics (exact parity with LeanQbe.T Ty.vec 2 f64) */
#if defined(__AVX2__)
#include <immintrin.h>
typedef __m256d v4f64;

static inline v4f64 c0_v4f64_zero(void) {
  return _mm256_setzero_pd();
}

static inline v4f64 c0_v4f64_splat(f64 x) {
  return _mm256_set1_pd(x);
}

static inline v4f64 c0_v4f64_loadu(const f64 *p) {
  return _mm256_loadu_pd(p);
}

static inline v4f64 c0_v4f64_loadu_f32(const f32 *p) {
  return _mm256_cvtps_pd(_mm_loadu_ps(p));
}

static inline void c0_v4f64_storeu(f64 *p, v4f64 v) {
  _mm256_storeu_pd(p, v);
}

static inline v4f64 c0_v4f64_add(v4f64 a, v4f64 b) {
  return _mm256_add_pd(a, b);
}

static inline v4f64 c0_v4f64_sub(v4f64 a, v4f64 b) {
  return _mm256_sub_pd(a, b);
}

static inline v4f64 c0_v4f64_mul(v4f64 a, v4f64 b) {
  return _mm256_mul_pd(a, b);
}

static inline v4f64 c0_v4f64_fma(v4f64 a, v4f64 b, v4f64 c) {
#if defined(__FMA__)
  return _mm256_fmadd_pd(a, b, c);
#else
  f64 sa[4], sb[4], sc[4], sr[4];
  _mm256_storeu_pd(sa, a);
  _mm256_storeu_pd(sb, b);
  _mm256_storeu_pd(sc, c);
  sr[0] = c0_f64_fma(sa[0], sb[0], sc[0]);
  sr[1] = c0_f64_fma(sa[1], sb[1], sc[1]);
  sr[2] = c0_f64_fma(sa[2], sb[2], sc[2]);
  sr[3] = c0_f64_fma(sa[3], sb[3], sc[3]);
  return _mm256_loadu_pd(sr);
#endif
}

static inline v4f64 c0_v4f64_abs(v4f64 a) {
  __m256i z = _mm256_setzero_si256();
  __m256i m = _mm256_srli_epi64(_mm256_cmpeq_epi32(z, z), 1);
  return _mm256_and_pd(a, _mm256_castsi256_pd(m));
}

static inline f64 c0_v4f64_hsum(v4f64 v) {
  __m128d lo = _mm256_castpd256_pd128(v);
  __m128d hi = _mm256_extractf128_pd(v, 1);
  f64 s0 = _mm_cvtsd_f64(lo);
  f64 s1 = _mm_cvtsd_f64(_mm_unpackhi_pd(lo, lo));
  f64 s2 = _mm_cvtsd_f64(hi);
  f64 s3 = _mm_cvtsd_f64(_mm_unpackhi_pd(hi, hi));
  return (s0 + s1) + (s2 + s3);
}
#else
typedef struct {
  f64 _0;
  f64 _1;
  f64 _2;
  f64 _3;
} v4f64;

static inline v4f64 c0_v4f64_zero(void) {
  v4f64 r = { 0.0, 0.0, 0.0, 0.0 };
  return r;
}

static inline v4f64 c0_v4f64_splat(f64 x) {
  v4f64 r = { x, x, x, x };
  return r;
}

static inline v4f64 c0_v4f64_loadu(const f64 *p) {
  v4f64 r = { p[0], p[1], p[2], p[3] };
  return r;
}

static inline v4f64 c0_v4f64_loadu_f32(const f32 *p) {
  v4f64 r = { (f64)p[0], (f64)p[1], (f64)p[2], (f64)p[3] };
  return r;
}

static inline void c0_v4f64_storeu(f64 *p, v4f64 v) {
  p[0] = v._0;
  p[1] = v._1;
  p[2] = v._2;
  p[3] = v._3;
}

static inline v4f64 c0_v4f64_add(v4f64 a, v4f64 b) {
  v4f64 r = { a._0 + b._0, a._1 + b._1, a._2 + b._2, a._3 + b._3 };
  return r;
}

static inline v4f64 c0_v4f64_sub(v4f64 a, v4f64 b) {
  v4f64 r = { a._0 - b._0, a._1 - b._1, a._2 - b._2, a._3 - b._3 };
  return r;
}

static inline v4f64 c0_v4f64_mul(v4f64 a, v4f64 b) {
  v4f64 r = { a._0 * b._0, a._1 * b._1, a._2 * b._2, a._3 * b._3 };
  return r;
}

static inline v4f64 c0_v4f64_fma(v4f64 a, v4f64 b, v4f64 c) {
  v4f64 r = {
    c0_f64_fma(a._0, b._0, c._0),
    c0_f64_fma(a._1, b._1, c._1),
    c0_f64_fma(a._2, b._2, c._2),
    c0_f64_fma(a._3, b._3, c._3)
  };
  return r;
}

static inline v4f64 c0_v4f64_abs(v4f64 a) {
  v4f64 r = {
    c0_f64_abs(a._0),
    c0_f64_abs(a._1),
    c0_f64_abs(a._2),
    c0_f64_abs(a._3)
  };
  return r;
}

static inline f64 c0_v4f64_hsum(v4f64 v) {
  return (v._0 + v._1) + (v._2 + v._3);
}
#endif

/*
 * 512-bit packed IEEE-754 binary64 vector (`v8f64` = `8 x f64`).
 * 3-way bit-exact parity:
 *   1. `__AVX512F__`: native `__m512d` (`vmovupd`/`vaddpd`/`vfmadd231pd`/`vpandq`).
 *   2. `__AVX2__` (or scalar fallback): pair of `v4f64` (`lo`, `hi`).
 * Reduction tree for `c0_v8f64_hsum`: `c0_v4f64_hsum(c0_v4f64_add(lo, hi))`, matching
 * `LeanQbe/T/Frontend/C0/Lower.lean` bit-for-bit.
 */
#if defined(__AVX512F__)
typedef __m512d v8f64;

static inline v8f64 c0_v8f64_zero(void) {
  return _mm512_setzero_pd();
}

static inline v8f64 c0_v8f64_splat(f64 x) {
  return _mm512_set1_pd(x);
}

static inline v8f64 c0_v8f64_loadu(const f64 *p) {
  return _mm512_loadu_pd(p);
}

static inline void c0_v8f64_storeu(f64 *p, v8f64 v) {
  _mm512_storeu_pd(p, v);
}

static inline v8f64 c0_v8f64_add(v8f64 a, v8f64 b) {
  return _mm512_add_pd(a, b);
}

static inline v8f64 c0_v8f64_sub(v8f64 a, v8f64 b) {
  return _mm512_sub_pd(a, b);
}

static inline v8f64 c0_v8f64_mul(v8f64 a, v8f64 b) {
  return _mm512_mul_pd(a, b);
}

static inline v8f64 c0_v8f64_fma(v8f64 a, v8f64 b, v8f64 c) {
  return _mm512_fmadd_pd(a, b, c);
}

static inline v8f64 c0_v8f64_abs(v8f64 a) {
  __m512i m = _mm512_set1_epi64((long long)0x7FFFFFFFFFFFFFFFULL);
  return _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(a), m));
}

static inline f64 c0_v8f64_hsum(v8f64 v) {
  __m256d lo = _mm512_castpd512_pd256(v);
  __m256d hi = _mm512_extractf64x4_pd(v, 1);
  return c0_v4f64_hsum(_mm256_add_pd(lo, hi));
}
#else
typedef struct {
  v4f64 lo;
  v4f64 hi;
} v8f64;

static inline v8f64 c0_v8f64_zero(void) {
  v8f64 r = { c0_v4f64_zero(), c0_v4f64_zero() };
  return r;
}

static inline v8f64 c0_v8f64_splat(f64 x) {
  v4f64 v = c0_v4f64_splat(x);
  v8f64 r = { v, v };
  return r;
}

static inline v8f64 c0_v8f64_loadu(const f64 *p) {
  v8f64 r = { c0_v4f64_loadu(p), c0_v4f64_loadu(p + 4) };
  return r;
}

static inline void c0_v8f64_storeu(f64 *p, v8f64 v) {
  c0_v4f64_storeu(p, v.lo);
  c0_v4f64_storeu(p + 4, v.hi);
}

static inline v8f64 c0_v8f64_add(v8f64 a, v8f64 b) {
  v8f64 r = { c0_v4f64_add(a.lo, b.lo), c0_v4f64_add(a.hi, b.hi) };
  return r;
}

static inline v8f64 c0_v8f64_sub(v8f64 a, v8f64 b) {
  v8f64 r = { c0_v4f64_sub(a.lo, b.lo), c0_v4f64_sub(a.hi, b.hi) };
  return r;
}

static inline v8f64 c0_v8f64_mul(v8f64 a, v8f64 b) {
  v8f64 r = { c0_v4f64_mul(a.lo, b.lo), c0_v4f64_mul(a.hi, b.hi) };
  return r;
}

static inline v8f64 c0_v8f64_fma(v8f64 a, v8f64 b, v8f64 c) {
  v8f64 r = { c0_v4f64_fma(a.lo, b.lo, c.lo), c0_v4f64_fma(a.hi, b.hi, c.hi) };
  return r;
}

static inline v8f64 c0_v8f64_abs(v8f64 a) {
  v8f64 r = { c0_v4f64_abs(a.lo), c0_v4f64_abs(a.hi) };
  return r;
}

static inline f64 c0_v8f64_hsum(v8f64 v) {
  return c0_v4f64_hsum(c0_v4f64_add(v.lo, v.hi));
}
#endif

#endif /* LEANQBE_T_FRONTEND_C0_H */
