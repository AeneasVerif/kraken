#ifndef LEANQBE_T_RUNTIME_TQBE_RT_H
#define LEANQBE_T_RUNTIME_TQBE_RT_H

#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Compiler & endianness helpers (ISO C99 + C++20 safe, zero -Wpedantic noise)
 * ========================================================================== */

#if defined(__GNUC__) || defined(__clang__)
#define TQBE_C_UNUSED __attribute__((unused))
#define TQBE_C_PACKED __attribute__((packed))
#define TQBE_C_DIAG_PUSH _Pragma("GCC diagnostic push")
#define TQBE_C_DIAG_POP _Pragma("GCC diagnostic pop")
#if defined(__clang__)
#if __has_warning("-Wcast-function-type")
#define TQBE_C_IGNORE_FNCAST _Pragma("clang diagnostic ignored \"-Wcast-function-type\"")
#else
#define TQBE_C_IGNORE_FNCAST
#endif
#elif defined(__GNUC__) && (__GNUC__ >= 8)
#define TQBE_C_IGNORE_FNCAST _Pragma("GCC diagnostic ignored \"-Wcast-function-type\"")
#else
#define TQBE_C_IGNORE_FNCAST
#endif
#else
#define TQBE_C_UNUSED
#define TQBE_C_PACKED
#define TQBE_C_DIAG_PUSH
#define TQBE_C_DIAG_POP
#define TQBE_C_IGNORE_FNCAST
#endif

static inline uint64_t tqbe_fnptr_to_u64(void (*fn)(void)) {
  uint64_t u = 0ULL;
  memcpy(&u, &fn, sizeof(u) < sizeof(fn) ? sizeof(u) : sizeof(fn));
  return u;
}

#if defined(__cplusplus) && (__cplusplus >= 201103L)
#define TQBE_C_ALIGNAS(n) alignas(n)
#define TQBE_ALIGNED(n) alignas(n)
#elif defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L)
#define TQBE_C_ALIGNAS(n) _Alignas(n)
#define TQBE_ALIGNED(n) _Alignas(n)
#elif defined(__GNUC__) || defined(__clang__)
#define TQBE_C_ALIGNAS(n) __attribute__((aligned(n)))
#define TQBE_ALIGNED(n) __attribute__((aligned(n)))
#else
#define TQBE_C_ALIGNAS(n)
#define TQBE_ALIGNED(n)
#endif

#if defined(__BYTE_ORDER__) && defined(__ORDER_BIG_ENDIAN__) && \
    (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
#error "tqbe_rt.h requires a little-endian host target"
#endif

#ifndef TQBE_C_MAX_WIDE_WORDS
#define TQBE_C_MAX_WIDE_WORDS 128U /* up to 8192-bit software bitvectors */
#endif

/* Rule A6: trap loudly via __builtin_trap() by default (never __builtin_unreachable).
 * Opt-in -DTQBE_C_CATCH_UB=1 allows test harnesses to catch UB via setjmp/longjmp. */
#ifdef TQBE_C_CATCH_UB
void tqbe_c_ub_handler(const char *msg);
#define TQBE_C_UB(msg)         \
  do {                         \
    tqbe_c_ub_handler((msg));  \
    __builtin_trap();          \
  } while (0)
#define TQBE_C_HLT() TQBE_C_UB("hlt")
#else
#define TQBE_C_UB(msg)  \
  do {                  \
    (void)(msg);        \
    __builtin_trap();   \
  } while (0)
#define TQBE_C_HLT() __builtin_trap()
#endif

/* Tier B unspecified-value sanitizer hook (default: deterministic witness 0;
 * -DTQBE_STRICT_UNSPEC traps loudly; -DTQBE_UNSPEC_ALT_WITNESS fills 0x55...
 * for differential sensitivity testing against FlatInterp). */
#ifdef TQBE_STRICT_UNSPEC
#define TQBE_C_UNSPEC(msg) TQBE_C_UB(msg)
#else
#define TQBE_C_UNSPEC(msg) ((void)(msg))
#endif

#ifdef TQBE_C_EXIT_CALLBACK
void tqbe_c_exit_handler(const char *target, size_t nargs,
                         const uint8_t *const *args, const size_t *lens);
#define TQBE_C_EXIT_CALL(target, nargs, args, lens)        \
  do {                                                     \
    tqbe_c_exit_handler((target), (nargs), (args), (lens)); \
    __builtin_trap();                                      \
  } while (0)
#else
#define TQBE_C_EXIT_CALL(target, nargs, args, lens) \
  do {                                              \
    (void)(target);                                 \
    (void)(nargs);                                  \
    (void)(args);                                   \
    (void)(lens);                                   \
    __builtin_trap();                               \
  } while (0)
#endif

/* ============================================================================
 * Shared guard-protected C99 scalar-wrapper value types
 * ========================================================================== */

#ifndef TQBE_TYPE_tqbe_bits_0_t
#define TQBE_TYPE_tqbe_bits_0_t
typedef struct tqbe_bits_0_t {
  uint8_t _dummy;
} tqbe_bits_0_t;
#endif

#ifndef TQBE_TYPE_tqbe_f16_t
#define TQBE_TYPE_tqbe_f16_t
typedef struct tqbe_f16_t {
  uint16_t raw;
} tqbe_f16_t;
#endif

#ifndef TQBE_TYPE_tqbe_f128_t
#define TQBE_TYPE_tqbe_f128_t
typedef struct tqbe_f128_t {
  uint64_t data[2];
} tqbe_f128_t;
#endif

/* ============================================================================
 * Wrapping-safe scalar unsigned arithmetic, shifts, bit ops (1 <= n <= 64)
 * Note: EVERY op widens uint8_t/uint16_t/uint32_t inputs into uint64_t BEFORE
 * computing so C99 integer promotion to `signed int` NEVER causes signed UB.
 * ========================================================================== */

static inline uint64_t tqbe_mask64(size_t n) {
  if (n == 0U) return 0ULL;
  if (n >= 64U) return ~0ULL;
  return (1ULL << n) - 1ULL;
}

static inline uint64_t tqbe_u_norm(size_t n, uint64_t a) {
  return a & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_add(size_t n, uint64_t a, uint64_t b) {
  return (a + b) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_sub(size_t n, uint64_t a, uint64_t b) {
  return (a - b) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_mul(size_t n, uint64_t a, uint64_t b) {
  uint64_t m = tqbe_mask64(n);
  return ((a & m) * (b & m)) & m;
}

static inline uint64_t tqbe_u_neg(size_t n, uint64_t a) {
  return (0ULL - a) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_and(size_t n, uint64_t a, uint64_t b) {
  return (a & b) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_or(size_t n, uint64_t a, uint64_t b) {
  return (a | b) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_xor(size_t n, uint64_t a, uint64_t b) {
  return (a ^ b) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_not(size_t n, uint64_t a) {
  return (~a) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_ternlog(size_t n, uint64_t a, uint64_t b,
                                      uint64_t c, uint8_t imm) {
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m, vc = c & m;
  uint64_t acc = 0ULL;
  unsigned k;
  for (k = 0U; k < 8U; ++k) {
    if (((imm >> k) & 1U) == 0U) continue;
    uint64_t pa = ((k >> 2) & 1U) ? va : ((~va) & m);
    uint64_t pb = ((k >> 1) & 1U) ? vb : ((~vb) & m);
    uint64_t pc = (k & 1U) ? vc : ((~vc) & m);
    acc |= (pa & pb & pc);
  }
  return acc & m;
}

static inline uint64_t tqbe_u_shl(size_t n, uint64_t a, uint64_t s) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t k = (s & m) % n;
  return ((a & m) << k) & m;
}

static inline uint64_t tqbe_u_lshr(size_t n, uint64_t a, uint64_t s) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t k = (s & m) % n;
  return (a & m) >> k;
}

static inline uint64_t tqbe_u_ashr(size_t n, uint64_t a, uint64_t s) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m;
  uint64_t k = (s & m) % n;
  if (k == 0U) return va;
  uint64_t lo = va >> k;
  if (((va >> (n - 1U)) & 1ULL) == 0ULL) return lo;
  return lo | (m & ~tqbe_mask64(n - k));
}

static inline uint64_t tqbe_u_rotl(size_t n, uint64_t a, uint64_t s) {
  if (n <= 1U) return a & tqbe_mask64(n);
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m;
  uint64_t k = (s & m) % n;
  if (k == 0U) return va;
  return ((va << k) | (va >> (n - k))) & m;
}

static inline uint64_t tqbe_u_rotr(size_t n, uint64_t a, uint64_t s) {
  if (n <= 1U) return a & tqbe_mask64(n);
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m;
  uint64_t k = (s & m) % n;
  if (k == 0U) return va;
  return ((va >> k) | (va << (n - k))) & m;
}

static inline uint64_t tqbe_u_fshl(size_t n, uint64_t a, uint64_t b, uint64_t c) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t k = (c & m) % n;
  if (k == 0U) return va;
  return ((va << k) | (vb >> (n - k))) & m;
}

static inline uint64_t tqbe_u_fshr(size_t n, uint64_t a, uint64_t b, uint64_t c) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t k = (c & m) % n;
  if (k == 0U) return vb;
  return ((va << (n - k)) | (vb >> k)) & m;
}

static inline uint64_t tqbe_u_clz(size_t n, uint64_t a) {
  if (n == 0U) return 0ULL;
  uint64_t x = a & tqbe_mask64(n);
  if (x == 0ULL) return (uint64_t)n;
  uint64_t y = x << (64U - n);
  uint64_t cnt = 0ULL;
  if ((y >> 32) == 0ULL) { cnt += 32ULL; y <<= 32; }
  if ((y >> 48) == 0ULL) { cnt += 16ULL; y <<= 16; }
  if ((y >> 56) == 0ULL) { cnt += 8ULL;  y <<= 8;  }
  if ((y >> 60) == 0ULL) { cnt += 4ULL;  y <<= 4;  }
  if ((y >> 62) == 0ULL) { cnt += 2ULL;  y <<= 2;  }
  if ((y >> 63) == 0ULL) { cnt += 1ULL; }
  return cnt & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_ctz(size_t n, uint64_t a) {
  if (n == 0U) return 0ULL;
  uint64_t x = a & tqbe_mask64(n);
  if (x == 0ULL) return (uint64_t)n;
  uint64_t cnt = 0ULL;
  if ((x & 0xFFFFFFFFULL) == 0ULL) { cnt += 32ULL; x >>= 32; }
  if ((x & 0xFFFFULL) == 0ULL)     { cnt += 16ULL; x >>= 16; }
  if ((x & 0xFFULL) == 0ULL)       { cnt += 8ULL;  x >>= 8;  }
  if ((x & 0xFULL) == 0ULL)        { cnt += 4ULL;  x >>= 4;  }
  if ((x & 0x3ULL) == 0ULL)        { cnt += 2ULL;  x >>= 2;  }
  if ((x & 0x1ULL) == 0ULL)        { cnt += 1ULL; }
  return cnt & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_cls(size_t n, uint64_t a) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m;
  uint64_t x = (((va >> (n - 1U)) & 1ULL) != 0ULL) ? ((~va) & m) : va;
  return (tqbe_u_clz(n, x) - 1ULL) & m;
}

static inline uint64_t tqbe_u_rbit(size_t n, uint64_t a) {
  uint64_t x = a & tqbe_mask64(n);
  uint64_t out = 0ULL;
  size_t i;
  for (i = 0U; i < n; ++i) {
    if (((x >> i) & 1ULL) != 0ULL) out |= (1ULL << (n - 1U - i));
  }
  return out;
}

static inline uint64_t tqbe_popcnt64_raw(uint64_t x) {
  x = x - ((x >> 1) & 0x5555555555555555ULL);
  x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
  x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
  return (x * 0x0101010101010101ULL) >> 56;
}

static inline uint64_t tqbe_u_popcnt(size_t n, uint64_t a) {
  return tqbe_popcnt64_raw(a & tqbe_mask64(n)) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_bswap(size_t n, uint64_t a) {
  size_t B = n / 8U;
  uint64_t x = a & tqbe_mask64(n);
  uint64_t out = 0ULL;
  size_t i;
  for (i = 0U; i < B; ++i) {
    uint64_t byte_v = (x >> (8U * i)) & 0xFFULL;
    out |= (byte_v << (8U * (B - 1U - i)));
  }
  return out;
}

/* Comparisons */
enum tqbe_cmp_op {
  TQBE_CMP_EQ = 0,
  TQBE_CMP_NE,
  TQBE_CMP_ULT,
  TQBE_CMP_ULE,
  TQBE_CMP_UGT,
  TQBE_CMP_UGE,
  TQBE_CMP_SLT,
  TQBE_CMP_SLE,
  TQBE_CMP_SGT,
  TQBE_CMP_SGE
};

enum tqbe_fcmp_op {
  TQBE_FCMP_EQ = 0,
  TQBE_FCMP_NE,
  TQBE_FCMP_LT,
  TQBE_FCMP_LE,
  TQBE_FCMP_GT,
  TQBE_FCMP_GE,
  TQBE_FCMP_ORD,
  TQBE_FCMP_UNO
};

static inline bool tqbe_bool_cmp(int op, bool a, bool b) {
  switch (op) {
    case TQBE_CMP_EQ:  return a == b;
    case TQBE_CMP_NE:  return a != b;
    case TQBE_CMP_ULT: return !a && b;
    case TQBE_CMP_ULE: return !a || b;
    case TQBE_CMP_UGT: return a && !b;
    case TQBE_CMP_UGE: return a || !b;
    case TQBE_CMP_SLT: return a && !b; /* true(-1) < false(0) */
    case TQBE_CMP_SLE: return a || !b;
    case TQBE_CMP_SGT: return !a && b;
    default:           return !a || b; /* SGE */
  }
}

static inline bool tqbe_u_cmp(int op, size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) {
    switch (op) {
      case TQBE_CMP_EQ:
      case TQBE_CMP_ULE:
      case TQBE_CMP_UGE:
      case TQBE_CMP_SLE:
      case TQBE_CMP_SGE:
        return true;
      default:
        return false;
    }
  }
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t sbit = 1ULL << (n - 1U);
  switch (op) {
    case TQBE_CMP_EQ:  return va == vb;
    case TQBE_CMP_NE:  return va != vb;
    case TQBE_CMP_ULT: return va < vb;
    case TQBE_CMP_ULE: return va <= vb;
    case TQBE_CMP_UGT: return vb < va;
    case TQBE_CMP_UGE: return vb <= va;
    case TQBE_CMP_SLT: return (va ^ sbit) < (vb ^ sbit);
    case TQBE_CMP_SLE: return (va ^ sbit) <= (vb ^ sbit);
    case TQBE_CMP_SGT: return (vb ^ sbit) < (va ^ sbit);
    default:           return (vb ^ sbit) <= (va ^ sbit);
  }
}

static inline uint64_t tqbe_u_zext(size_t m, size_t n, uint64_t a) {
  return (a & tqbe_mask64(m)) & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_sext(size_t m, size_t n, uint64_t a) {
  if (m == 0U || n == 0U) return 0ULL;
  uint64_t va = a & tqbe_mask64(m);
  if (m >= n) return va & tqbe_mask64(n);
  if (((va >> (m - 1U)) & 1ULL) != 0ULL) {
    return va | (tqbe_mask64(n) & ~tqbe_mask64(m));
  }
  return va & tqbe_mask64(n);
}

static inline uint64_t tqbe_u_trunc(size_t m, size_t n, uint64_t a) {
  return (a & tqbe_mask64(m)) & tqbe_mask64(n);
}

/* Safe unsigned division / remainder / signed div-rem / div0 */
static inline uint64_t tqbe_u_udiv(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) TQBE_C_UB("udiv bits<0>");
  uint64_t m = tqbe_mask64(n);
  uint64_t vb = b & m;
  if (vb == 0ULL) TQBE_C_UB("udiv by zero");
  return (a & m) / vb;
}

static inline uint64_t tqbe_u_urem(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) TQBE_C_UB("urem bits<0>");
  uint64_t m = tqbe_mask64(n);
  uint64_t vb = b & m;
  if (vb == 0ULL) TQBE_C_UB("urem by zero");
  return (a & m) % vb;
}

static inline uint64_t tqbe_u_udiv0(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t vb = b & m;
  if (vb == 0ULL) return 0ULL;
  return (a & m) / vb;
}

static inline uint64_t tqbe_u_sdiv(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) TQBE_C_UB("sdiv bits<0>");
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t sbit = 1ULL << (n - 1U);
  if (vb == 0ULL) TQBE_C_UB("sdiv by zero");
  if (va == sbit && vb == m) TQBE_C_UB("sdiv signed overflow");
  bool sa = ((va >> (n - 1U)) & 1ULL) != 0ULL;
  bool sb = ((vb >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t ua = sa ? ((0ULL - va) & m) : va;
  uint64_t ub = sb ? ((0ULL - vb) & m) : vb;
  uint64_t q = ua / ub;
  return (sa != sb) ? ((0ULL - q) & m) : q;
}

static inline uint64_t tqbe_u_srem(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) TQBE_C_UB("srem bits<0>");
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t sbit = 1ULL << (n - 1U);
  if (vb == 0ULL) TQBE_C_UB("srem by zero");
  if (va == sbit && vb == m) TQBE_C_UB("srem signed overflow");
  bool sa = ((va >> (n - 1U)) & 1ULL) != 0ULL;
  bool sb = ((vb >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t ua = sa ? ((0ULL - va) & m) : va;
  uint64_t ub = sb ? ((0ULL - vb) & m) : vb;
  uint64_t r = ua % ub;
  return sa ? ((0ULL - r) & m) : r;
}

static inline uint64_t tqbe_u_sdiv0(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  if (vb == 0ULL) return 0ULL;
  bool sa = ((va >> (n - 1U)) & 1ULL) != 0ULL;
  bool sb = ((vb >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t ua = sa ? ((0ULL - va) & m) : va;
  uint64_t ub = sb ? ((0ULL - vb) & m) : vb;
  uint64_t q = ua / ub;
  return (sa != sb) ? ((0ULL - q) & m) : q;
}

static inline uint64_t tqbe_u_urem0(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  if (vb == 0ULL) return va;
  return va % vb;
}

static inline uint64_t tqbe_u_srem0(size_t n, uint64_t a, uint64_t b) {
  if (n == 0U) return 0ULL;
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  if (vb == 0ULL) return va;
  bool sa = ((va >> (n - 1U)) & 1ULL) != 0ULL;
  bool sb = ((vb >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t ua = sa ? ((0ULL - va) & m) : va;
  uint64_t ub = sb ? ((0ULL - vb) & m) : vb;
  uint64_t r = ua % ub;
  return sa ? ((0ULL - r) & m) : r;
}

/* Multi-result carry/borrow & widening multiply */
static inline void tqbe_mul64_wide(uint64_t a, uint64_t b,
                                   uint64_t *lo, uint64_t *hi) {
  uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32;
  uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32;
  uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  *lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
  *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

static inline uint64_t tqbe_u_addc(size_t n, uint64_t a, uint64_t b,
                                   bool cin, bool *cout) {
  if (n == 0U) { *cout = cin; return 0ULL; }
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t c = cin ? 1ULL : 0ULL;
  if (n < 64U) {
    uint64_t s = va + vb + c;
    *cout = ((s >> n) & 1ULL) != 0ULL;
    return s & m;
  } else {
    uint64_t s1 = va + vb;
    bool c1 = s1 < va;
    uint64_t s2 = s1 + c;
    bool c2 = s2 < s1;
    *cout = c1 || c2;
    return s2;
  }
}

static inline uint64_t tqbe_u_subb(size_t n, uint64_t a, uint64_t b,
                                   bool bin, bool *bout) {
  if (n == 0U) { *bout = bin; return 0ULL; }
  uint64_t m = tqbe_mask64(n);
  uint64_t va = a & m, vb = b & m;
  uint64_t bv = bin ? 1ULL : 0ULL;
  *bout = bin ? !(vb < va) : (va < vb);
  return ((va - vb) - bv) & m;
}

static inline uint64_t tqbe_u_umulw(size_t n, uint64_t a, uint64_t b,
                                    uint64_t *hi) {
  if (n == 0U) { *hi = 0ULL; return 0ULL; }
  uint64_t m = tqbe_mask64(n);
  uint64_t lo = 0ULL, full_hi = 0ULL;
  tqbe_mul64_wide(a & m, b & m, &lo, &full_hi);
  if (n == 64U) {
    *hi = full_hi;
    return lo;
  } else {
    uint64_t shift_hi = (n <= 32U) ? (lo >> n)
                                   : ((lo >> n) | (full_hi << (64U - n)));
    *hi = shift_hi & m;
    return lo & m;
  }
}

static inline uint64_t tqbe_u_smulw(size_t n, uint64_t a, uint64_t b,
                                    uint64_t *hi) {
  if (n == 0U) { *hi = 0ULL; return 0ULL; }
  uint64_t ea = tqbe_u_sext(n, 64U, a);
  uint64_t eb = tqbe_u_sext(n, 64U, b);
  uint64_t lo = 0ULL, full_hi = 0ULL;
  tqbe_mul64_wide(ea, eb, &lo, &full_hi);
  if ((ea >> 63) != 0ULL) full_hi -= eb;
  if ((eb >> 63) != 0ULL) full_hi -= ea;
  if (n == 64U) {
    *hi = full_hi;
    return lo;
  } else {
    uint64_t m = tqbe_mask64(n);
    uint64_t shift_hi = (lo >> n) | (full_hi << (64U - n));
    *hi = shift_hi & m;
    return lo & m;
  }
}

/* ============================================================================
 * Arbitrary-width multi-word bitvector operations (n > 0)
 * ========================================================================== */

static inline size_t tqbe_words(size_t n) {
  return (n == 0U) ? 1U : ((n + 63U) / 64U);
}

static inline void tqbe_bv_normalize(uint64_t *d, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  size_t nw = (n + 63U) / 64U;
  size_t rem = n % 64U;
  if (rem != 0U) d[nw - 1U] &= ((1ULL << rem) - 1ULL);
}

static inline void tqbe_bv_zero(uint64_t *d, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = 0ULL;
}

static inline void tqbe_bv_copy(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = a[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_from_u64(uint64_t *d, uint64_t v, size_t n) {
  tqbe_bv_zero(d, n);
  if (n > 0U) {
    d[0] = v;
    tqbe_bv_normalize(d, n);
  }
}

static inline bool tqbe_bv_bit(const uint64_t *a, size_t n, size_t idx) {
  if (idx >= n) return false;
  return ((a[idx / 64U] >> (idx % 64U)) & 1ULL) != 0ULL;
}

static inline void tqbe_bv_set_bit(uint64_t *d, size_t n, size_t idx, bool v) {
  if (idx >= n) return;
  uint64_t m = 1ULL << (idx % 64U);
  if (v) d[idx / 64U] |= m; else d[idx / 64U] &= ~m;
}

static inline bool tqbe_bv_is_zero(const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    if (a[i] != 0ULL) return false;
  }
  return true;
}

static inline bool tqbe_bv_eq(const uint64_t *a, const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

static inline bool tqbe_bv_ult(const uint64_t *a, const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = nw; i > 0U; --i) {
    size_t wi = i - 1U;
    if (a[wi] != b[wi]) return a[wi] < b[wi];
  }
  return false;
}

static inline bool tqbe_bv_slt(const uint64_t *a, const uint64_t *b, size_t n) {
  if (n == 0U) return false;
  bool sa = tqbe_bv_bit(a, n, n - 1U);
  bool sb = tqbe_bv_bit(b, n, n - 1U);
  if (sa != sb) return sa;
  return tqbe_bv_ult(a, b, n);
}

static inline bool tqbe_bv_cmp(int op, size_t n,
                               const uint64_t *a, const uint64_t *b) {
  if (n == 0U) return tqbe_u_cmp(op, 0U, 0ULL, 0ULL);
  switch (op) {
    case TQBE_CMP_EQ:  return tqbe_bv_eq(a, b, n);
    case TQBE_CMP_NE:  return !tqbe_bv_eq(a, b, n);
    case TQBE_CMP_ULT: return tqbe_bv_ult(a, b, n);
    case TQBE_CMP_ULE: return tqbe_bv_ult(a, b, n) || tqbe_bv_eq(a, b, n);
    case TQBE_CMP_UGT: return tqbe_bv_ult(b, a, n);
    case TQBE_CMP_UGE: return tqbe_bv_ult(b, a, n) || tqbe_bv_eq(a, b, n);
    case TQBE_CMP_SLT: return tqbe_bv_slt(a, b, n);
    case TQBE_CMP_SLE: return tqbe_bv_slt(a, b, n) || tqbe_bv_eq(a, b, n);
    case TQBE_CMP_SGT: return tqbe_bv_slt(b, a, n);
    default:           return tqbe_bv_slt(b, a, n) || tqbe_bv_eq(a, b, n);
  }
}

static inline void tqbe_bv_add(uint64_t *d, const uint64_t *a,
                               const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t carry = 0ULL;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    uint64_t s1 = a[i] + b[i];
    uint64_t c1 = (s1 < a[i]) ? 1ULL : 0ULL;
    uint64_t s2 = s1 + carry;
    uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
    d[i] = s2;
    carry = c1 + c2;
  }
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_sub(uint64_t *d, const uint64_t *a,
                               const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t borrow = 0ULL;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    uint64_t d1 = a[i] - b[i];
    uint64_t b1 = (a[i] < b[i]) ? 1ULL : 0ULL;
    uint64_t d2 = d1 - borrow;
    uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
    d[i] = d2;
    borrow = b1 + b2;
  }
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_neg(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t z[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_neg overflow");
  tqbe_bv_zero(z, n);
  tqbe_bv_sub(d, z, a, n);
}

static inline void tqbe_bv_and(uint64_t *d, const uint64_t *a,
                               const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = a[i] & b[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_or(uint64_t *d, const uint64_t *a,
                              const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = a[i] | b[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_xor(uint64_t *d, const uint64_t *a,
                               const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = a[i] ^ b[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_not(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) d[i] = ~a[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_ternlog(uint64_t *d, const uint64_t *a,
                                   const uint64_t *b, const uint64_t *c,
                                   uint8_t imm, size_t n) {
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    d[i] = tqbe_u_ternlog(64U, a[i], b[i], c[i], imm);
  }
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_mul(uint64_t *d, const uint64_t *a,
                               const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t r[TQBE_C_MAX_WIDE_WORDS];
  size_t i, j;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_mul overflow");
  tqbe_bv_zero(r, n);
  for (i = 0U; i < nw; ++i) {
    uint64_t carry = 0ULL;
    for (j = 0U; i + j < nw; ++j) {
      uint64_t lo = 0ULL, hi = 0ULL;
      tqbe_mul64_wide(a[i], b[j], &lo, &hi);
      uint64_t s1 = r[i + j] + lo;
      uint64_t c1 = (s1 < r[i + j]) ? 1ULL : 0ULL;
      uint64_t s2 = s1 + carry;
      uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
      r[i + j] = s2;
      carry = hi + c1 + c2;
    }
  }
  tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_shl_amt(uint64_t *d, const uint64_t *a,
                                   uint64_t s, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  if (s == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  if (s >= n) { tqbe_bv_zero(d, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t r[TQBE_C_MAX_WIDE_WORDS];
  size_t ws = (size_t)(s / 64ULL);
  unsigned bs = (unsigned)(s % 64ULL);
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_shl overflow");
  tqbe_bv_zero(r, n);
  if (bs == 0U) {
    for (i = ws; i < nw; ++i) r[i] = a[i - ws];
  } else {
    for (i = ws; i < nw; ++i) {
      uint64_t v = a[i - ws] << bs;
      if (i > ws) v |= (a[i - ws - 1U] >> (64U - bs));
      r[i] = v;
    }
  }
  tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_lshr_amt(uint64_t *d, const uint64_t *a,
                                    uint64_t s, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  if (s == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  if (s >= n) { tqbe_bv_zero(d, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t r[TQBE_C_MAX_WIDE_WORDS];
  size_t ws = (size_t)(s / 64ULL);
  unsigned bs = (unsigned)(s % 64ULL);
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_lshr overflow");
  tqbe_bv_zero(r, n);
  if (bs == 0U) {
    for (i = 0U; i + ws < nw; ++i) r[i] = a[i + ws];
  } else {
    for (i = 0U; i + ws < nw; ++i) {
      uint64_t v = a[i + ws] >> bs;
      if (i + ws + 1U < nw) v |= (a[i + ws + 1U] << (64U - bs));
      r[i] = v;
    }
  }
  tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_ashr_amt(uint64_t *d, const uint64_t *a,
                                    uint64_t s, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  bool neg = tqbe_bv_bit(a, n, n - 1U);
  if (s == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  if (s >= n) {
    if (neg) {
      size_t nw = (n + 63U) / 64U;
      size_t i;
      for (i = 0U; i < nw; ++i) d[i] = ~0ULL;
      tqbe_bv_normalize(d, n);
    } else {
      tqbe_bv_zero(d, n);
    }
    return;
  }
  if (!neg) { tqbe_bv_lshr_amt(d, a, s, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t tmp[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_ashr overflow");
  tqbe_bv_not(tmp, a, n);
  tqbe_bv_lshr_amt(tmp, tmp, s, n);
  tqbe_bv_not(d, tmp, n);
}

static inline uint64_t tqbe_bv_mod_u64(const uint64_t *s, size_t m, uint64_t mod) {
  if (mod == 0ULL || m == 0U) return 0ULL;
  uint64_t acc = 0ULL;
  size_t i;
  for (i = m; i > 0U; --i) {
    uint64_t b = tqbe_bv_bit(s, m, i - 1U) ? 1ULL : 0ULL;
    uint64_t rem = mod - acc;
    if (acc >= rem) {
      acc = (acc - rem) + b;
      if (acc >= mod) acc -= mod;
    } else {
      acc = (acc + acc) + b;
      if (acc >= mod) acc -= mod;
    }
  }
  return acc;
}

static inline void tqbe_bv_shl(uint64_t *d, const uint64_t *a,
                               const uint64_t *s, size_t n) {
  tqbe_bv_shl_amt(d, a, tqbe_bv_mod_u64(s, n, (uint64_t)n), n);
}

static inline void tqbe_bv_lshr(uint64_t *d, const uint64_t *a,
                                const uint64_t *s, size_t n) {
  tqbe_bv_lshr_amt(d, a, tqbe_bv_mod_u64(s, n, (uint64_t)n), n);
}

static inline void tqbe_bv_ashr(uint64_t *d, const uint64_t *a,
                                const uint64_t *s, size_t n) {
  tqbe_bv_ashr_amt(d, a, tqbe_bv_mod_u64(s, n, (uint64_t)n), n);
}

static inline void tqbe_bv_rotl_amt(uint64_t *d, const uint64_t *a,
                                    uint64_t s, size_t n) {
  if (n <= 1U) { tqbe_bv_copy(d, a, n); return; }
  uint64_t k = s % (uint64_t)n;
  if (k == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t hi[TQBE_C_MAX_WIDE_WORDS], lo[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_rotl overflow");
  tqbe_bv_shl_amt(hi, a, k, n);
  tqbe_bv_lshr_amt(lo, a, (uint64_t)n - k, n);
  tqbe_bv_or(d, hi, lo, n);
}

static inline void tqbe_bv_rotr_amt(uint64_t *d, const uint64_t *a,
                                    uint64_t s, size_t n) {
  if (n <= 1U) { tqbe_bv_copy(d, a, n); return; }
  uint64_t k = s % (uint64_t)n;
  if (k == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t lo[TQBE_C_MAX_WIDE_WORDS], hi[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_rotr overflow");
  tqbe_bv_lshr_amt(lo, a, k, n);
  tqbe_bv_shl_amt(hi, a, (uint64_t)n - k, n);
  tqbe_bv_or(d, lo, hi, n);
}

static inline void tqbe_bv_rotl(uint64_t *d, const uint64_t *a,
                                const uint64_t *s, size_t n) {
  tqbe_bv_rotl_amt(d, a, tqbe_bv_mod_u64(s, n, (uint64_t)n), n);
}

static inline void tqbe_bv_rotr(uint64_t *d, const uint64_t *a,
                                const uint64_t *s, size_t n) {
  tqbe_bv_rotr_amt(d, a, tqbe_bv_mod_u64(s, n, (uint64_t)n), n);
}

static inline void tqbe_bv_fshl(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, const uint64_t *c, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  uint64_t k = tqbe_bv_mod_u64(c, n, (uint64_t)n);
  if (k == 0ULL) { tqbe_bv_copy(d, a, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t hi[TQBE_C_MAX_WIDE_WORDS], lo[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_fshl overflow");
  tqbe_bv_shl_amt(hi, a, k, n);
  tqbe_bv_lshr_amt(lo, b, (uint64_t)n - k, n);
  tqbe_bv_or(d, hi, lo, n);
}

static inline void tqbe_bv_fshr(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, const uint64_t *c, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  uint64_t k = tqbe_bv_mod_u64(c, n, (uint64_t)n);
  if (k == 0ULL) { tqbe_bv_copy(d, b, n); return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t hi[TQBE_C_MAX_WIDE_WORDS], lo[TQBE_C_MAX_WIDE_WORDS];
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_fshr overflow");
  tqbe_bv_shl_amt(hi, a, (uint64_t)n - k, n);
  tqbe_bv_lshr_amt(lo, b, k, n);
  tqbe_bv_or(d, hi, lo, n);
}

static inline void tqbe_bv_zext(uint64_t *d, size_t n,
                                const uint64_t *a, size_t m) {
  tqbe_bv_zero(d, n);
  if (m == 0U || n == 0U) return;
  size_t mw = (m + 63U) / 64U;
  size_t nw = (n + 63U) / 64U;
  size_t lim = mw < nw ? mw : nw;
  size_t i;
  for (i = 0U; i < lim; ++i) d[i] = a[i];
  tqbe_bv_normalize(d, n);
}

static inline void tqbe_bv_sext(uint64_t *d, size_t n,
                                const uint64_t *a, size_t m) {
  tqbe_bv_zext(d, n, a, m);
  if (m == 0U || n == 0U || m >= n) return;
  if (tqbe_bv_bit(a, m, m - 1U)) {
    size_t nw = (n + 63U) / 64U;
    size_t fw = m / 64U;
    unsigned rb = (unsigned)(m % 64U);
    size_t i;
    if (rb != 0U) {
      d[fw] |= (~0ULL << rb);
      for (i = fw + 1U; i < nw; ++i) d[i] = ~0ULL;
    } else {
      for (i = fw; i < nw; ++i) d[i] = ~0ULL;
    }
    tqbe_bv_normalize(d, n);
  }
}

static inline void tqbe_bv_trunc(uint64_t *d, size_t n,
                                 const uint64_t *a, size_t m) {
  tqbe_bv_zext(d, n, a, m);
}

static inline void tqbe_bv_clz(uint64_t *d, const uint64_t *a, size_t n) {
  uint64_t cnt = 0ULL;
  size_t i;
  for (i = n; i > 0U; --i) {
    if (tqbe_bv_bit(a, n, i - 1U)) break;
    ++cnt;
  }
  tqbe_bv_from_u64(d, cnt, n);
}

static inline void tqbe_bv_ctz(uint64_t *d, const uint64_t *a, size_t n) {
  uint64_t cnt = 0ULL;
  size_t i;
  for (i = 0U; i < n; ++i) {
    if (tqbe_bv_bit(a, n, i)) break;
    ++cnt;
  }
  tqbe_bv_from_u64(d, cnt, n);
}

static inline void tqbe_bv_cls(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t x[TQBE_C_MAX_WIDE_WORDS], cz[TQBE_C_MAX_WIDE_WORDS];
  uint64_t one[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { d[0] = 0ULL; return; }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_cls overflow");
  if (tqbe_bv_bit(a, n, n - 1U)) tqbe_bv_not(x, a, n);
  else tqbe_bv_copy(x, a, n);
  tqbe_bv_clz(cz, x, n);
  tqbe_bv_from_u64(one, 1ULL, n);
  tqbe_bv_sub(d, cz, one, n);
}

static inline void tqbe_bv_rbit(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t r[TQBE_C_MAX_WIDE_WORDS];
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_rbit overflow");
  tqbe_bv_zero(r, n);
  for (i = 0U; i < n; ++i) {
    if (tqbe_bv_bit(a, n, i)) tqbe_bv_set_bit(r, n, n - 1U - i, true);
  }
  tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_popcnt(uint64_t *d, const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t cnt = 0ULL;
  size_t i;
  for (i = 0U; i < nw; ++i) cnt += tqbe_popcnt64_raw(a[i]);
  tqbe_bv_from_u64(d, cnt, n);
}

static inline void tqbe_bv_bswap(uint64_t *d, const uint64_t *a, size_t n) {
  if (n == 0U) { d[0] = 0ULL; return; }
  size_t nw = (n + 63U) / 64U;
  uint64_t out[TQBE_C_MAX_WIDE_WORDS];
  size_t B = n / 8U;
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_bswap overflow");
  tqbe_bv_zero(out, n);
  for (i = 0U; i < B; ++i) {
    uint64_t bv = (a[i / 8U] >> ((i % 8U) * 8U)) & 0xFFULL;
    size_t j = B - 1U - i;
    out[j / 8U] |= (bv << ((j % 8U) * 8U));
  }
  tqbe_bv_copy(d, out, n);
}

static inline void tqbe_bv_udiv_rem(uint64_t *q, uint64_t *rem,
                                    const uint64_t *a, const uint64_t *b,
                                    size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t lq[TQBE_C_MAX_WIDE_WORDS], lrem[TQBE_C_MAX_WIDE_WORDS];
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_udiv overflow");
  tqbe_bv_zero(lq, n);
  tqbe_bv_zero(lrem, n);
  for (i = n; i > 0U; --i) {
    bool carry = tqbe_bv_bit(lrem, n, n - 1U);
    tqbe_bv_shl_amt(lrem, lrem, 1ULL, n);
    if (tqbe_bv_bit(a, n, i - 1U)) tqbe_bv_set_bit(lrem, n, 0U, true);
    if (carry || !tqbe_bv_ult(lrem, b, n)) {
      tqbe_bv_sub(lrem, lrem, b, n);
      tqbe_bv_set_bit(lq, n, i - 1U, true);
    }
  }
  if (q) tqbe_bv_copy(q, lq, n);
  if (rem) tqbe_bv_copy(rem, lrem, n);
}

static inline void tqbe_bv_udiv(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, size_t n) {
  if (n == 0U) TQBE_C_UB("udiv bits<0>");
  if (tqbe_bv_is_zero(b, n)) TQBE_C_UB("udiv by zero");
  tqbe_bv_udiv_rem(d, NULL, a, b, n);
}

static inline void tqbe_bv_urem(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, size_t n) {
  if (n == 0U) TQBE_C_UB("urem bits<0>");
  if (tqbe_bv_is_zero(b, n)) TQBE_C_UB("urem by zero");
  tqbe_bv_udiv_rem(NULL, d, a, b, n);
}

static inline void tqbe_bv_udiv0(uint64_t *d, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  if (n == 0U || tqbe_bv_is_zero(b, n)) { tqbe_bv_zero(d, n); return; }
  tqbe_bv_udiv_rem(d, NULL, a, b, n);
}

static inline bool tqbe_bv_is_int_min_neg1(const uint64_t *a,
                                           const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t imin[TQBE_C_MAX_WIDE_WORDS], all1[TQBE_C_MAX_WIDE_WORDS];
  size_t i;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sdiv overflow");
  tqbe_bv_zero(imin, n);
  tqbe_bv_set_bit(imin, n, n - 1U, true);
  for (i = 0U; i < nw; ++i) all1[i] = ~0ULL;
  tqbe_bv_normalize(all1, n);
  return tqbe_bv_eq(a, imin, n) && tqbe_bv_eq(b, all1, n);
}

static inline void tqbe_bv_sdiv(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t ua[TQBE_C_MAX_WIDE_WORDS], ub[TQBE_C_MAX_WIDE_WORDS],
           q[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) TQBE_C_UB("sdiv bits<0>");
  if (tqbe_bv_is_zero(b, n)) TQBE_C_UB("sdiv by zero");
  if (tqbe_bv_is_int_min_neg1(a, b, n)) TQBE_C_UB("sdiv signed overflow");
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sdiv overflow");
  bool sa = tqbe_bv_bit(a, n, n - 1U);
  bool sb = tqbe_bv_bit(b, n, n - 1U);
  if (sa) tqbe_bv_neg(ua, a, n); else tqbe_bv_copy(ua, a, n);
  if (sb) tqbe_bv_neg(ub, b, n); else tqbe_bv_copy(ub, b, n);
  tqbe_bv_udiv_rem(q, NULL, ua, ub, n);
  if (sa != sb) tqbe_bv_neg(d, q, n); else tqbe_bv_copy(d, q, n);
}

static inline void tqbe_bv_srem(uint64_t *d, const uint64_t *a,
                                const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t ua[TQBE_C_MAX_WIDE_WORDS], ub[TQBE_C_MAX_WIDE_WORDS],
           r[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) TQBE_C_UB("srem bits<0>");
  if (tqbe_bv_is_zero(b, n)) TQBE_C_UB("srem by zero");
  if (tqbe_bv_is_int_min_neg1(a, b, n)) TQBE_C_UB("srem signed overflow");
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_srem overflow");
  bool sa = tqbe_bv_bit(a, n, n - 1U);
  bool sb = tqbe_bv_bit(b, n, n - 1U);
  if (sa) tqbe_bv_neg(ua, a, n); else tqbe_bv_copy(ua, a, n);
  if (sb) tqbe_bv_neg(ub, b, n); else tqbe_bv_copy(ub, b, n);
  tqbe_bv_udiv_rem(NULL, r, ua, ub, n);
  if (sa) tqbe_bv_neg(d, r, n); else tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_sdiv0(uint64_t *d, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t ua[TQBE_C_MAX_WIDE_WORDS], ub[TQBE_C_MAX_WIDE_WORDS],
           q[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U || tqbe_bv_is_zero(b, n)) { tqbe_bv_zero(d, n); return; }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sdiv0 overflow");
  bool sa = tqbe_bv_bit(a, n, n - 1U);
  bool sb = tqbe_bv_bit(b, n, n - 1U);
  if (sa) tqbe_bv_neg(ua, a, n); else tqbe_bv_copy(ua, a, n);
  if (sb) tqbe_bv_neg(ub, b, n); else tqbe_bv_copy(ub, b, n);
  tqbe_bv_udiv_rem(q, NULL, ua, ub, n);
  if (sa != sb) tqbe_bv_neg(d, q, n); else tqbe_bv_copy(d, q, n);
}

static inline void tqbe_bv_urem0(uint64_t *d, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  if (n == 0U) { tqbe_bv_zero(d, n); return; }
  if (tqbe_bv_is_zero(b, n)) { tqbe_bv_copy(d, a, n); return; }
  tqbe_bv_udiv_rem(NULL, d, a, b, n);
}

static inline void tqbe_bv_srem0(uint64_t *d, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t ua[TQBE_C_MAX_WIDE_WORDS], ub[TQBE_C_MAX_WIDE_WORDS],
           r[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { tqbe_bv_zero(d, n); return; }
  if (tqbe_bv_is_zero(b, n)) { tqbe_bv_copy(d, a, n); return; }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_srem0 overflow");
  bool sa = tqbe_bv_bit(a, n, n - 1U);
  bool sb = tqbe_bv_bit(b, n, n - 1U);
  if (sa) tqbe_bv_neg(ua, a, n); else tqbe_bv_copy(ua, a, n);
  if (sb) tqbe_bv_neg(ub, b, n); else tqbe_bv_copy(ub, b, n);
  tqbe_bv_udiv_rem(NULL, r, ua, ub, n);
  if (sa) tqbe_bv_neg(d, r, n); else tqbe_bv_copy(d, r, n);
}

static inline void tqbe_bv_addc(uint64_t *d, bool *cout, const uint64_t *a,
                                const uint64_t *b, bool cin, size_t n) {
  size_t n1w = ((n + 1U) + 63U) / 64U;
  uint64_t ea[TQBE_C_MAX_WIDE_WORDS], eb[TQBE_C_MAX_WIDE_WORDS],
           ec[TQBE_C_MAX_WIDE_WORDS], es[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { d[0] = 0ULL; *cout = cin; return; }
  if (n1w > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_addc overflow");
  tqbe_bv_zext(ea, n + 1U, a, n);
  tqbe_bv_zext(eb, n + 1U, b, n);
  tqbe_bv_from_u64(ec, cin ? 1ULL : 0ULL, n + 1U);
  tqbe_bv_add(es, ea, eb, n + 1U);
  tqbe_bv_add(es, es, ec, n + 1U);
  *cout = tqbe_bv_bit(es, n + 1U, n);
  tqbe_bv_trunc(d, n, es, n + 1U);
}

static inline void tqbe_bv_subb(uint64_t *d, bool *bout, const uint64_t *a,
                                const uint64_t *b, bool bin, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t eb[TQBE_C_MAX_WIDE_WORDS], diff[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { d[0] = 0ULL; *bout = bin; return; }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_subb overflow");
  tqbe_bv_from_u64(eb, bin ? 1ULL : 0ULL, n);
  tqbe_bv_sub(diff, a, b, n);
  tqbe_bv_sub(d, diff, eb, n);
  *bout = bin ? !tqbe_bv_ult(b, a, n) : tqbe_bv_ult(a, b, n);
}

static inline void tqbe_bv_umulw(uint64_t *lo, uint64_t *hi, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  size_t n2w = ((2U * n) + 63U) / 64U;
  uint64_t ea[TQBE_C_MAX_WIDE_WORDS], eb[TQBE_C_MAX_WIDE_WORDS],
           p[TQBE_C_MAX_WIDE_WORDS], shi[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { lo[0] = 0ULL; hi[0] = 0ULL; return; }
  if (n2w > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_umulw overflow");
  tqbe_bv_zext(ea, 2U * n, a, n);
  tqbe_bv_zext(eb, 2U * n, b, n);
  tqbe_bv_mul(p, ea, eb, 2U * n);
  tqbe_bv_trunc(lo, n, p, 2U * n);
  tqbe_bv_lshr_amt(shi, p, (uint64_t)n, 2U * n);
  tqbe_bv_trunc(hi, n, shi, 2U * n);
}

static inline void tqbe_bv_smulw(uint64_t *lo, uint64_t *hi, const uint64_t *a,
                                 const uint64_t *b, size_t n) {
  size_t n2w = ((2U * n) + 63U) / 64U;
  uint64_t ea[TQBE_C_MAX_WIDE_WORDS], eb[TQBE_C_MAX_WIDE_WORDS],
           p[TQBE_C_MAX_WIDE_WORDS], shi[TQBE_C_MAX_WIDE_WORDS];
  if (n == 0U) { lo[0] = 0ULL; hi[0] = 0ULL; return; }
  if (n2w > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_smulw overflow");
  tqbe_bv_sext(ea, 2U * n, a, n);
  tqbe_bv_sext(eb, 2U * n, b, n);
  tqbe_bv_mul(p, ea, eb, 2U * n);
  tqbe_bv_trunc(lo, n, p, 2U * n);
  tqbe_bv_lshr_amt(shi, p, (uint64_t)n, 2U * n);
  tqbe_bv_trunc(hi, n, shi, 2U * n);
}

/* ============================================================================
 * Bit-packing / unpacking & strict-aliasing-free Memory load / store
 * ========================================================================== */

static inline void tqbe_pk_insert_u64(uint64_t *dst, size_t off, size_t w,
                                      uint64_t val) {
  if (w == 0U) return;
  size_t wi = off / 64U;
  unsigned bi = (unsigned)(off % 64U);
  uint64_t v = val & tqbe_mask64(w);
  dst[wi] |= (v << bi);
  if (bi + w > 64U) {
    dst[wi + 1U] |= (v >> (64U - bi));
  }
}

static inline uint64_t tqbe_pk_extract_u64(const uint64_t *src, size_t off,
                                           size_t w) {
  if (w == 0U) return 0ULL;
  size_t wi = off / 64U;
  unsigned bi = (unsigned)(off % 64U);
  uint64_t lo = src[wi] >> bi;
  uint64_t hi = (bi + w > 64U) ? (src[wi + 1U] << (64U - bi)) : 0ULL;
  return (lo | hi) & tqbe_mask64(w);
}

static inline void tqbe_pk_insert_bv(uint64_t *dst, size_t off, size_t w,
                                     const uint64_t *src) {
  size_t i;
  size_t full = w / 64U;
  size_t rem = w % 64U;
  for (i = 0U; i < full; ++i) {
    tqbe_pk_insert_u64(dst, off + i * 64U, 64U, src[i]);
  }
  if (rem != 0U) {
    tqbe_pk_insert_u64(dst, off + full * 64U, rem, src[full]);
  }
}

static inline void tqbe_pk_extract_bv(uint64_t *dst, size_t w,
                                      const uint64_t *src, size_t off) {
  size_t nw = tqbe_words(w);
  size_t full = w / 64U;
  size_t rem = w % 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) dst[i] = 0ULL;
  for (i = 0U; i < full; ++i) {
    dst[i] = tqbe_pk_extract_u64(src, off + i * 64U, 64U);
  }
  if (rem != 0U) {
    dst[full] = tqbe_pk_extract_u64(src, off + full * 64U, rem);
  }
  tqbe_bv_normalize(dst, w);
}

#ifdef TQBE_C_MEM_CALLBACKS
uint8_t tqbe_c_mem_read(uint64_t addr);
void tqbe_c_mem_write(uint64_t addr, uint8_t val);
bool tqbe_c_mem_is_mapped(uint64_t addr);
#endif

static inline uint8_t tqbe_mem_read_byte(uint64_t addr) {
#ifdef TQBE_C_MEM_CALLBACKS
  return tqbe_c_mem_read(addr);
#else
  const uint8_t *p = (const uint8_t *)(uintptr_t)addr;
  return *p;
#endif
}

static inline void tqbe_mem_check_write_range(uint64_t addr, size_t nbytes) {
#ifdef TQBE_C_MEM_CALLBACKS
  size_t i;
  for (i = 0U; i < nbytes; ++i) {
    if (!tqbe_c_mem_is_mapped(addr + (uint64_t)i)) {
      TQBE_C_UB("store to unmapped byte");
    }
  }
#else
  (void)addr;
  (void)nbytes;
#endif
}

static inline void tqbe_mem_write_byte(uint64_t addr, uint8_t val) {
#ifdef TQBE_C_MEM_CALLBACKS
  tqbe_c_mem_write(addr, val);
#else
  uint8_t *p = (uint8_t *)(uintptr_t)addr;
  *p = val;
#endif
}

static inline bool tqbe_load_bool(uint64_t addr) {
  uint8_t b0 = tqbe_mem_read_byte(addr);
  if (b0 > 1U) TQBE_C_UB("load invalid bool byte");
  return b0 != 0U;
}

static inline uint64_t tqbe_load_u64(uint64_t addr, size_t nbits) {
  if (nbits == 0U) return 0ULL;
  size_t B = (nbits + 7U) / 8U;
  uint64_t acc = 0ULL;
  size_t i;
  for (i = 0U; i < B; ++i) {
    acc |= ((uint64_t)tqbe_mem_read_byte(addr + (uint64_t)i) << (8U * i));
  }
  return acc & tqbe_mask64(nbits);
}

static inline void tqbe_store_u64(uint64_t addr, uint64_t val, size_t nbits) {
  if (nbits == 0U) return;
  size_t B = (nbits + 7U) / 8U;
  uint64_t v = val & tqbe_mask64(nbits);
  size_t i;
  tqbe_mem_check_write_range(addr, B);
  for (i = 0U; i < B; ++i) {
    tqbe_mem_write_byte(addr + (uint64_t)i, (uint8_t)((v >> (8U * i)) & 0xFFULL));
  }
}

static inline void tqbe_load_bv(uint64_t *dst, uint64_t addr, size_t nbits) {
  size_t B = (nbits + 7U) / 8U;
  size_t i;
  tqbe_bv_zero(dst, nbits);
  if (nbits == 0U) return;
  for (i = 0U; i < B; ++i) {
    uint64_t bv = (uint64_t)tqbe_mem_read_byte(addr + (uint64_t)i);
    dst[i / 8U] |= (bv << ((i % 8U) * 8U));
  }
  tqbe_bv_normalize(dst, nbits);
}

static inline void tqbe_store_bv(uint64_t addr, const uint64_t *src,
                                 size_t nbits) {
  size_t B = (nbits + 7U) / 8U;
  size_t i;
  if (nbits == 0U) return;
  tqbe_mem_check_write_range(addr, B);
  for (i = 0U; i < B; ++i) {
    uint8_t bv = (uint8_t)((src[i / 8U] >> ((i % 8U) * 8U)) & 0xFFULL);
    tqbe_mem_write_byte(addr + (uint64_t)i, bv);
  }
}

/* ============================================================================
 * IEEE-754 floating-point conversions and operations (h, s, d, q)
 * ========================================================================== */

static inline float tqbe_u32_to_f32(uint32_t u) {
  float f = 0.0f;
  memcpy(&f, &u, sizeof(f));
  return f;
}

static inline uint32_t tqbe_f32_to_u32(float f) {
  uint32_t u = 0U;
  memcpy(&u, &f, sizeof(u));
  return u;
}

static inline double tqbe_u64_to_f64(uint64_t u) {
  double d = 0.0;
  memcpy(&d, &u, sizeof(d));
  return d;
}

static inline uint64_t tqbe_f64_to_u64(double d) {
  uint64_t u = 0ULL;
  memcpy(&u, &d, sizeof(u));
  return u;
}

static inline tqbe_f16_t tqbe_u16_to_f16(uint16_t raw) {
  tqbe_f16_t r;
  r.raw = raw;
  return r;
}

static inline tqbe_f128_t tqbe_bv_to_f128(const uint64_t *words) {
  tqbe_f128_t r;
  r.data[0] = words[0];
  r.data[1] = words[1];
  return r;
}

static inline float tqbe_f16_bits_to_f32(uint16_t h) {
  uint32_t sign = ((uint32_t)h & 0x8000U) << 16;
  uint32_t exp = ((uint32_t)h >> 10) & 0x1FU;
  uint32_t mant = (uint32_t)h & 0x03FFU;
  uint32_t out = 0U;
  if (exp == 0U) {
    if (mant == 0U) {
      out = sign;
    } else {
      int e = -14;
      while ((mant & 0x0400U) == 0U) { mant <<= 1; --e; }
      mant &= 0x03FFU;
      out = sign | ((uint32_t)(e + 127) << 23) | (mant << 13);
    }
  } else if (exp == 0x1FU) {
    out = (mant == 0U) ? (sign | 0x7F800000U) : (sign | 0x7FC00000U | (mant << 13));
  } else {
    out = sign | ((exp + 112U) << 23) | (mant << 13);
  }
  return tqbe_u32_to_f32(out);
}

static inline uint16_t tqbe_f32_to_f16_bits(float f) {
  uint32_t u = tqbe_f32_to_u32(f);
  uint16_t sign = (uint16_t)((u >> 16) & 0x8000U);
  int exp = (int)((u >> 23) & 0xFFU) - 127;
  uint32_t mant = u & 0x7FFFFFU;
  if (((u >> 23) & 0xFFU) == 0xFFU) {
    if (mant == 0U) return (uint16_t)(sign | 0x7C00U);
    return (uint16_t)(sign | 0x7E00U | (uint16_t)(mant >> 13));
  }
  if (exp > 15) return (uint16_t)(sign | 0x7C00U);
  if (exp >= -14) {
    uint32_t rem = mant & 0x1FFFU;
    uint32_t m16 = mant >> 13;
    uint32_t e16 = (uint32_t)(exp + 15);
    if (rem > 0x1000U || (rem == 0x1000U && (m16 & 1U) != 0U)) {
      ++m16;
      if (m16 == 0x0400U) {
        m16 = 0U;
        ++e16;
        if (e16 >= 0x1FU) return (uint16_t)(sign | 0x7C00U);
      }
    }
    return (uint16_t)(sign | (e16 << 10) | m16);
  }
  if (exp < -25) return sign;
  {
    uint32_t sig = 0x800000U | mant;
    unsigned shift = (unsigned)(-(exp + 1));
    uint32_t m16 = sig >> shift;
    uint32_t rem = sig & ((1U << shift) - 1U);
    uint32_t half = 1U << (shift - 1U);
    if (rem > half || (rem == half && (m16 & 1U) != 0U)) ++m16;
    return (uint16_t)(sign | m16);
  }
}

static inline uint16_t tqbe_f64_to_f16_bits(double d) {
  uint64_t u = tqbe_f64_to_u64(d);
  uint64_t sign64 = u >> 63;
  uint64_t be64 = (u >> 52) & 0x7FFULL;
  uint64_t m64 = u & 0xFFFFFFFFFFFFFULL;
  uint32_t s32;
  int32_t exp;
  uint64_t m24;
  uint32_t u32;
  if (be64 == 0x7FFULL) {
    if (m64 == 0ULL) return (uint16_t)((sign64 << 15) | 0x7C00U);
    return (uint16_t)((sign64 << 15) | 0x7E00U | (m64 >> 42));
  }
  s32 = (uint32_t)sign64 << 31;
  if (be64 == 0ULL && m64 == 0ULL) return (uint16_t)(s32 >> 16);
  exp = (be64 == 0ULL) ? -1022 : ((int32_t)be64 - 1023);
  if (be64 == 0ULL) {
    while ((m64 & (1ULL << 52)) == 0ULL) { m64 <<= 1; --exp; }
  } else {
    m64 |= (1ULL << 52);
  }
  if (exp > 15) return (uint16_t)((sign64 << 15) | 0x7C00U);
  if (exp < -25) return (uint16_t)(sign64 << 15);
  m24 = m64 >> 29;
  if ((m64 & ((1ULL << 29) - 1ULL)) != 0ULL) m24 |= 1ULL;
  u32 = s32 | ((uint32_t)(exp + 127) << 23) | (uint32_t)(m24 & 0x7FFFFFULL);
  return tqbe_f32_to_f16_bits(tqbe_u32_to_f32(u32));
}

#if (defined(__SIZEOF_FLOAT128__) || defined(__FLT128_MANT_DIG__)) && \
    !defined(TQBE_NO_FLOAT128)
#define TQBE_C_HAS_FLOAT128 1
__extension__ typedef __float128 tqbe_c_f128_native_t;
#elif defined(__SIZEOF_LONG_DOUBLE__) && (__SIZEOF_LONG_DOUBLE__ == 16) && \
    defined(__LDBL_MANT_DIG__) && (__LDBL_MANT_DIG__ == 113) &&           \
    !defined(TQBE_NO_FLOAT128)
#define TQBE_C_HAS_FLOAT128 1
typedef long double tqbe_c_f128_native_t;
#else
#define TQBE_C_HAS_FLOAT128 0
#endif

#if TQBE_C_HAS_FLOAT128
static inline tqbe_c_f128_native_t tqbe_f128_to_native(tqbe_f128_t f) {
  tqbe_c_f128_native_t out;
  memcpy(&out, f.data, 16);
  return out;
}
static inline tqbe_f128_t tqbe_native_to_f128(tqbe_c_f128_native_t f) {
  tqbe_f128_t out;
  memcpy(out.data, &f, 16);
  return out;
}
#endif

static inline bool tqbe_f16_is_nan(tqbe_f16_t a) {
  return (a.raw & 0x7FFFU) > 0x7C00U;
}

static inline bool tqbe_f32_is_nan(float a) {
  return (tqbe_f32_to_u32(a) & 0x7FFFFFFFU) > 0x7F800000U;
}

static inline bool tqbe_f64_is_nan(double a) {
  return (tqbe_f64_to_u64(a) & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;
}

static inline bool tqbe_f128_is_nan(tqbe_f128_t b) {
  uint64_t exp = (b.data[1] >> 48) & 0x7FFFULL;
  uint64_t mhi = b.data[1] & 0xFFFFFFFFFFFFULL;
  return exp == 0x7FFFULL && (mhi != 0ULL || b.data[0] != 0ULL);
}

static inline tqbe_f16_t tqbe_fneg_h(tqbe_f16_t a) {
  a.raw ^= 0x8000U;
  return a;
}
static inline tqbe_f16_t tqbe_fabs_h(tqbe_f16_t a) {
  a.raw &= 0x7FFFU;
  return a;
}
static inline float tqbe_fneg_s(float a) {
  return tqbe_u32_to_f32(tqbe_f32_to_u32(a) ^ 0x80000000U);
}
static inline float tqbe_fabs_s(float a) {
  return tqbe_u32_to_f32(tqbe_f32_to_u32(a) & 0x7FFFFFFFU);
}
static inline double tqbe_fneg_d(double a) {
  return tqbe_u64_to_f64(tqbe_f64_to_u64(a) ^ (1ULL << 63));
}
static inline double tqbe_fabs_d(double a) {
  return tqbe_u64_to_f64(tqbe_f64_to_u64(a) & ~(1ULL << 63));
}
static inline tqbe_f128_t tqbe_fneg_q(tqbe_f128_t a) {
  a.data[1] ^= (1ULL << 63);
  return a;
}
static inline tqbe_f128_t tqbe_fabs_q(tqbe_f128_t a) {
  a.data[1] &= ~(1ULL << 63);
  return a;
}

static inline tqbe_f16_t tqbe_fadd_h(tqbe_f16_t a, tqbe_f16_t b) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(
      (double)tqbe_f16_bits_to_f32(a.raw) + (double)tqbe_f16_bits_to_f32(b.raw)));
}
static inline tqbe_f16_t tqbe_fsub_h(tqbe_f16_t a, tqbe_f16_t b) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(
      (double)tqbe_f16_bits_to_f32(a.raw) - (double)tqbe_f16_bits_to_f32(b.raw)));
}
static inline tqbe_f16_t tqbe_fmul_h(tqbe_f16_t a, tqbe_f16_t b) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(
      (double)tqbe_f16_bits_to_f32(a.raw) * (double)tqbe_f16_bits_to_f32(b.raw)));
}
static inline tqbe_f16_t tqbe_fdiv_h(tqbe_f16_t a, tqbe_f16_t b) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(
      (double)tqbe_f16_bits_to_f32(a.raw) / (double)tqbe_f16_bits_to_f32(b.raw)));
}
static inline tqbe_f16_t tqbe_ffma_h(tqbe_f16_t a, tqbe_f16_t b, tqbe_f16_t c) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(
      ((double)tqbe_f16_bits_to_f32(a.raw) * (double)tqbe_f16_bits_to_f32(b.raw)) +
      (double)tqbe_f16_bits_to_f32(c.raw)));
}
static inline tqbe_f16_t tqbe_fsqrt_h(tqbe_f16_t a) {
  return tqbe_u16_to_f16(tqbe_f32_to_f16_bits(
      (float)sqrt((double)tqbe_f16_bits_to_f32(a.raw))));
}

static inline tqbe_f128_t tqbe_f128_sqrt_bits(tqbe_f128_t b) {
  bool sign = (b.data[1] >> 63) != 0ULL;
  uint64_t exp = (b.data[1] >> 48) & 0x7FFFULL;
  uint64_t mhi = b.data[1] & 0xFFFFFFFFFFFFULL;
  uint64_t mlo = b.data[0];
  int32_t e, out_e, pair_idx;
  uint64_t m[2], rad[4], root[4], rem[4], trial[4], sig[2], mask_one[4],
           shifted[4];
  bool round_bit, sticky, lsb;
  if (exp == 0x7FFFULL) {
    if (mhi != 0ULL || mlo != 0ULL) { b.data[1] |= (1ULL << 47); return b; }
    if (sign) {
      uint64_t qn[2] = {0ULL, 0x7FFF800000000000ULL};
      return tqbe_bv_to_f128(qn);
    }
    return b;
  }
  if (exp == 0ULL && mhi == 0ULL && mlo == 0ULL) return b;
  if (sign) {
    uint64_t qn[2] = {0ULL, 0x7FFF800000000000ULL};
    return tqbe_bv_to_f128(qn);
  }
  e = (int32_t)exp - 16383;
  m[0] = mlo; m[1] = mhi;
  if (exp == 0ULL) {
    e = -16382;
    while (!tqbe_bv_bit(m, 128U, 112U)) { tqbe_bv_shl_amt(m, m, 1ULL, 128U); --e; }
  } else {
    tqbe_bv_set_bit(m, 128U, 112U, true);
  }
  if ((e & 1) != 0) { tqbe_bv_shl_amt(m, m, 1ULL, 128U); --e; }
  out_e = (e / 2) + 16383;
  tqbe_bv_zext(rad, 256U, m, 128U);
  tqbe_bv_shl_amt(rad, rad, 114ULL, 256U);
  tqbe_bv_zero(root, 256U);
  tqbe_bv_zero(rem, 256U);
  tqbe_bv_from_u64(mask_one, 1ULL, 256U);
  for (pair_idx = 113; pair_idx >= 0; --pair_idx) {
    tqbe_bv_shl_amt(rem, rem, 2ULL, 256U);
    if (tqbe_bv_bit(rad, 256U, (size_t)(2 * pair_idx + 1))) {
      tqbe_bv_set_bit(rem, 256U, 1U, true);
    }
    if (tqbe_bv_bit(rad, 256U, (size_t)(2 * pair_idx))) {
      tqbe_bv_set_bit(rem, 256U, 0U, true);
    }
    tqbe_bv_shl_amt(trial, root, 2ULL, 256U);
    tqbe_bv_or(trial, trial, mask_one, 256U);
    tqbe_bv_shl_amt(root, root, 1ULL, 256U);
    if (!tqbe_bv_ult(rem, trial, 256U)) {
      tqbe_bv_sub(rem, rem, trial, 256U);
      tqbe_bv_set_bit(root, 256U, 0U, true);
    }
  }
  round_bit = tqbe_bv_bit(root, 256U, 0U);
  sticky = !tqbe_bv_is_zero(rem, 256U);
  tqbe_bv_lshr_amt(shifted, root, 1ULL, 256U);
  tqbe_bv_trunc(sig, 128U, shifted, 256U);
  lsb = tqbe_bv_bit(sig, 128U, 0U);
  if (round_bit && (sticky || lsb)) {
    uint64_t one2[2] = {1ULL, 0ULL};
    tqbe_bv_add(sig, sig, one2, 128U);
    if (tqbe_bv_bit(sig, 128U, 113U)) {
      tqbe_bv_lshr_amt(sig, sig, 1ULL, 128U);
      ++out_e;
    }
  }
  tqbe_bv_set_bit(sig, 128U, 112U, false);
  sig[1] |= ((uint64_t)out_e << 48);
  return tqbe_bv_to_f128(sig);
}

struct tqbe_fp_parts {
  bool sign;
  bool special;
  bool zero;
  bool inf;
  int32_t exp;
  uint64_t sig[2];
};

static inline struct tqbe_fp_parts tqbe_unpack_fp_q(tqbe_f128_t v) {
  struct tqbe_fp_parts p;
  uint64_t be, mhi, mlo;
  memset(&p, 0, sizeof(p));
  p.sign = (v.data[1] >> 63) != 0ULL;
  be = (v.data[1] >> 48) & 0x7FFFULL;
  mhi = v.data[1] & 0xFFFFFFFFFFFFULL;
  mlo = v.data[0];
  if (be == 0x7FFFULL) { p.special = true; p.inf = (mhi == 0ULL && mlo == 0ULL); return p; }
  if (be == 0ULL && mhi == 0ULL && mlo == 0ULL) { p.zero = true; return p; }
  p.sig[0] = mlo; p.sig[1] = mhi;
  if (be == 0ULL) {
    p.exp = -16382;
    while (!tqbe_bv_bit(p.sig, 128U, 112U)) { tqbe_bv_shl_amt(p.sig, p.sig, 1ULL, 128U); --p.exp; }
  } else {
    p.exp = (int32_t)be - 16383;
    tqbe_bv_set_bit(p.sig, 128U, 112U, true);
  }
  return p;
}

static inline struct tqbe_fp_parts tqbe_unpack_fp_d(double d) {
  struct tqbe_fp_parts p;
  uint64_t u = tqbe_f64_to_u64(d), be, m;
  uint64_t tmp[2];
  memset(&p, 0, sizeof(p));
  p.sign = (u >> 63) != 0ULL;
  be = (u >> 52) & 0x7FFULL;
  m = u & 0xFFFFFFFFFFFFFULL;
  if (be == 0x7FFULL) { p.special = true; p.inf = (m == 0ULL); return p; }
  if (be == 0ULL && m == 0ULL) { p.zero = true; return p; }
  if (be == 0ULL) {
    p.exp = -1022;
    while ((m & (1ULL << 52)) == 0ULL) { m <<= 1; --p.exp; }
  } else {
    p.exp = (int32_t)be - 1023;
    m |= (1ULL << 52);
  }
  tmp[0] = m; tmp[1] = 0ULL;
  tqbe_bv_shl_amt(p.sig, tmp, 60ULL, 128U);
  return p;
}

static inline tqbe_f128_t tqbe_f128_fma(tqbe_f128_t a, tqbe_f128_t b,
                                         tqbe_f128_t c) {
  struct tqbe_fp_parts pa = tqbe_unpack_fp_q(a);
  struct tqbe_fp_parts pb = tqbe_unpack_fp_q(b);
  struct tqbe_fp_parts pc = tqbe_unpack_fp_q(c);
  bool p_sign;
  uint64_t ea[8], eb[8], prod[8], p_mant[8], vp[8], vc[8], cm[8], sum[8],
           sig[2];
  int32_t p_exp, top_exp, shift_p, shift_c, msb, res_exp, be, shift_needed;
  bool p_sticky = false, c_sticky = false, res_sign, round_bit = false,
       sticky = false, lsb;
  if (pa.special && !pa.inf) return a;
  if (pb.special && !pb.inf) return b;
  if (pc.special && !pc.inf) return c;
  p_sign = (pa.sign != pb.sign);
  if ((pa.inf && pb.zero) || (pb.inf && pa.zero)) {
    uint64_t qn[2] = {0ULL, 0x7FFF800000000000ULL};
    return tqbe_bv_to_f128(qn);
  }
  if (pa.inf || pb.inf) {
    if (pc.inf && pc.sign != p_sign) {
      uint64_t qn[2] = {0ULL, 0x7FFF800000000000ULL};
      return tqbe_bv_to_f128(qn);
    }
    {
      uint64_t qn[2] = {0ULL, p_sign ? 0xFFFF000000000000ULL : 0x7FFF000000000000ULL};
      return tqbe_bv_to_f128(qn);
    }
  }
  if (pc.inf) return c;
  if (pa.zero || pb.zero) {
    if (pc.zero) {
      bool zs = p_sign && pc.sign;
      uint64_t zr[2] = {0ULL, zs ? (1ULL << 63) : 0ULL};
      return tqbe_bv_to_f128(zr);
    }
    return c;
  }
  tqbe_bv_zext(ea, 512U, pa.sig, 128U);
  tqbe_bv_zext(eb, 512U, pb.sig, 128U);
  tqbe_bv_mul(prod, ea, eb, 512U);
  p_exp = pa.exp + pb.exp;
  if (tqbe_bv_bit(prod, 512U, 225U)) {
    ++p_exp;
    tqbe_bv_copy(p_mant, prod, 512U);
  } else {
    tqbe_bv_shl_amt(p_mant, prod, 1ULL, 512U);
  }
  if (pc.zero) {
    uint64_t s[8], low_part[3], hi_part[8];
    tqbe_bv_shl_amt(s, p_mant, 25ULL, 512U);
    round_bit = tqbe_bv_bit(s, 512U, 137U);
    tqbe_bv_trunc(low_part, 137U, s, 512U);
    sticky = !tqbe_bv_is_zero(low_part, 137U);
    tqbe_bv_lshr_amt(hi_part, s, 138ULL, 512U);
    tqbe_bv_trunc(sig, 128U, hi_part, 512U);
    lsb = tqbe_bv_bit(sig, 128U, 0U);
    if (round_bit && (sticky || lsb)) {
      uint64_t one2[2] = {1ULL, 0ULL};
      tqbe_bv_add(sig, sig, one2, 128U);
      if (tqbe_bv_bit(sig, 128U, 113U)) {
        tqbe_bv_lshr_amt(sig, sig, 1ULL, 128U);
        ++p_exp;
      }
    }
    be = p_exp + 16383;
    if (be >= 0x7FFF) {
      uint64_t infw[2] = {0ULL, p_sign ? 0xFFFF000000000000ULL : 0x7FFF000000000000ULL};
      return tqbe_bv_to_f128(infw);
    }
    if (be <= 0) {
      int32_t sh = 1 - be;
      if (sh >= 115) {
        uint64_t zw[2] = {0ULL, p_sign ? (1ULL << 63) : 0ULL};
        return tqbe_bv_to_f128(zw);
      }
      tqbe_bv_lshr_amt(sig, sig, (uint64_t)sh, 128U);
      tqbe_bv_set_bit(sig, 128U, 112U, false);
      sig[1] |= (p_sign ? (1ULL << 63) : 0ULL);
      return tqbe_bv_to_f128(sig);
    }
    tqbe_bv_set_bit(sig, 128U, 112U, false);
    sig[1] |= (p_sign ? (1ULL << 63) : 0ULL) | ((uint64_t)be << 48);
    return tqbe_bv_to_f128(sig);
  }
  top_exp = (p_exp > pc.exp) ? p_exp : pc.exp;
  shift_p = 480 - 225 - (top_exp - p_exp);
  shift_c = 480 - 112 - (top_exp - pc.exp);
  tqbe_bv_zero(vp, 512U);
  if (shift_p >= 0) {
    tqbe_bv_shl_amt(vp, p_mant, (uint64_t)shift_p, 512U);
  } else {
    uint64_t rsh = (uint64_t)(-shift_p);
    if (rsh >= 512ULL) { p_sticky = !tqbe_bv_is_zero(p_mant, 512U); }
    else {
      uint64_t lost[8];
      tqbe_bv_shl_amt(lost, p_mant, 512ULL - rsh, 512U);
      p_sticky = !tqbe_bv_is_zero(lost, 512U);
      tqbe_bv_lshr_amt(vp, p_mant, rsh, 512U);
    }
  }
  tqbe_bv_zero(vc, 512U);
  tqbe_bv_zext(cm, 512U, pc.sig, 128U);
  if (shift_c >= 0) {
    tqbe_bv_shl_amt(vc, cm, (uint64_t)shift_c, 512U);
  } else {
    uint64_t rsh = (uint64_t)(-shift_c);
    if (rsh >= 512ULL) { c_sticky = !tqbe_bv_is_zero(cm, 512U); }
    else {
      uint64_t lost[8];
      tqbe_bv_shl_amt(lost, cm, 512ULL - rsh, 512U);
      c_sticky = !tqbe_bv_is_zero(lost, 512U);
      tqbe_bv_lshr_amt(vc, cm, rsh, 512U);
    }
  }
  if (p_sticky) tqbe_bv_set_bit(vp, 512U, 0U, true);
  if (c_sticky) tqbe_bv_set_bit(vc, 512U, 0U, true);
  res_sign = p_sign;
  if (p_sign == pc.sign) {
    tqbe_bv_add(sum, vp, vc, 512U);
  } else if (!tqbe_bv_ult(vp, vc, 512U)) {
    tqbe_bv_sub(sum, vp, vc, 512U);
    res_sign = p_sign;
  } else {
    tqbe_bv_sub(sum, vc, vp, 512U);
    res_sign = pc.sign;
  }
  if (tqbe_bv_is_zero(sum, 512U)) {
    uint64_t zw[2] = {0ULL, 0ULL};
    return tqbe_bv_to_f128(zw);
  }
  msb = 511;
  while (msb > 0 && !tqbe_bv_bit(sum, 512U, (size_t)msb)) --msb;
  res_exp = top_exp + (msb - 480);
  be = res_exp + 16383;
  if (be >= 0x7FFF) {
    uint64_t infw[2] = {0ULL, res_sign ? 0xFFFF000000000000ULL : 0x7FFF000000000000ULL};
    return tqbe_bv_to_f128(infw);
  }
  shift_needed = msb - 112;
  if (be <= 0) { shift_needed += (1 - be); be = 0; }
  sig[0] = 0ULL; sig[1] = 0ULL;
  if (shift_needed <= 0) {
    tqbe_bv_trunc(sig, 128U, sum, 512U);
    tqbe_bv_shl_amt(sig, sig, (uint64_t)(-shift_needed), 128U);
  } else if (shift_needed >= 512) {
    sticky = !tqbe_bv_is_zero(sum, 512U);
  } else {
    uint64_t sh[8];
    round_bit = tqbe_bv_bit(sum, 512U, (size_t)(shift_needed - 1));
    if (shift_needed > 1) {
      uint64_t one512[8], one_sh[8], mask_rem[8], andv[8];
      tqbe_bv_from_u64(one512, 1ULL, 512U);
      tqbe_bv_shl_amt(one_sh, one512, (uint64_t)(shift_needed - 1), 512U);
      tqbe_bv_sub(mask_rem, one_sh, one512, 512U);
      tqbe_bv_and(andv, sum, mask_rem, 512U);
      sticky = !tqbe_bv_is_zero(andv, 512U);
    }
    tqbe_bv_lshr_amt(sh, sum, (uint64_t)shift_needed, 512U);
    tqbe_bv_trunc(sig, 128U, sh, 512U);
  }
  lsb = tqbe_bv_bit(sig, 128U, 0U);
  if (round_bit && (sticky || lsb)) {
    uint64_t one2[2] = {1ULL, 0ULL};
    tqbe_bv_add(sig, sig, one2, 128U);
    if (be == 0 && tqbe_bv_bit(sig, 128U, 112U)) {
      be = 1;
    } else if (tqbe_bv_bit(sig, 128U, 113U)) {
      tqbe_bv_lshr_amt(sig, sig, 1ULL, 128U);
      ++be;
      if (be >= 0x7FFF) {
        uint64_t infw[2] = {0ULL, res_sign ? 0xFFFF000000000000ULL : 0x7FFF000000000000ULL};
        return tqbe_bv_to_f128(infw);
      }
    }
  }
  tqbe_bv_set_bit(sig, 128U, 112U, false);
  sig[1] |= (res_sign ? (1ULL << 63) : 0ULL) | ((uint64_t)be << 48);
  return tqbe_bv_to_f128(sig);
}

static inline tqbe_f128_t tqbe_fadd_q(tqbe_f128_t a, tqbe_f128_t b) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128(tqbe_f128_to_native(a) + tqbe_f128_to_native(b));
#else
  (void)a; (void)b; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline tqbe_f128_t tqbe_fsub_q(tqbe_f128_t a, tqbe_f128_t b) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128(tqbe_f128_to_native(a) - tqbe_f128_to_native(b));
#else
  (void)a; (void)b; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline tqbe_f128_t tqbe_fmul_q(tqbe_f128_t a, tqbe_f128_t b) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128(tqbe_f128_to_native(a) * tqbe_f128_to_native(b));
#else
  (void)a; (void)b; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline tqbe_f128_t tqbe_fdiv_q(tqbe_f128_t a, tqbe_f128_t b) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128(tqbe_f128_to_native(a) / tqbe_f128_to_native(b));
#else
  (void)a; (void)b; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

static inline bool tqbe_fcmp_h(int op, tqbe_f16_t a, tqbe_f16_t b) {
  bool nan_either = tqbe_f16_is_nan(a) || tqbe_f16_is_nan(b);
  float xa = tqbe_f16_bits_to_f32(a.raw), xb = tqbe_f16_bits_to_f32(b.raw);
  switch (op) {
    case TQBE_FCMP_ORD: return !nan_either;
    case TQBE_FCMP_UNO: return nan_either;
    case TQBE_FCMP_NE:  return nan_either || (xa != xb);
    case TQBE_FCMP_EQ:  return !nan_either && (xa == xb);
    case TQBE_FCMP_LT:  return !nan_either && (xa < xb);
    case TQBE_FCMP_LE:  return !nan_either && (xa <= xb);
    case TQBE_FCMP_GT:  return !nan_either && (xa > xb);
    default:            return !nan_either && (xa >= xb);
  }
}

static inline bool tqbe_fcmp_s(int op, float xa, float xb) {
  bool nan_either = tqbe_f32_is_nan(xa) || tqbe_f32_is_nan(xb);
  switch (op) {
    case TQBE_FCMP_ORD: return !nan_either;
    case TQBE_FCMP_UNO: return nan_either;
    case TQBE_FCMP_NE:  return nan_either || (xa != xb);
    case TQBE_FCMP_EQ:  return !nan_either && (xa == xb);
    case TQBE_FCMP_LT:  return !nan_either && (xa < xb);
    case TQBE_FCMP_LE:  return !nan_either && (xa <= xb);
    case TQBE_FCMP_GT:  return !nan_either && (xa > xb);
    default:            return !nan_either && (xa >= xb);
  }
}

static inline bool tqbe_fcmp_d(int op, double xa, double xb) {
  bool nan_either = tqbe_f64_is_nan(xa) || tqbe_f64_is_nan(xb);
  switch (op) {
    case TQBE_FCMP_ORD: return !nan_either;
    case TQBE_FCMP_UNO: return nan_either;
    case TQBE_FCMP_NE:  return nan_either || (xa != xb);
    case TQBE_FCMP_EQ:  return !nan_either && (xa == xb);
    case TQBE_FCMP_LT:  return !nan_either && (xa < xb);
    case TQBE_FCMP_LE:  return !nan_either && (xa <= xb);
    case TQBE_FCMP_GT:  return !nan_either && (xa > xb);
    default:            return !nan_either && (xa >= xb);
  }
}

static inline bool tqbe_fcmp_q(int op, tqbe_f128_t a, tqbe_f128_t b) {
  bool nan_either = tqbe_f128_is_nan(a) || tqbe_f128_is_nan(b);
#if TQBE_C_HAS_FLOAT128
  tqbe_c_f128_native_t xa = tqbe_f128_to_native(a);
  tqbe_c_f128_native_t xb = tqbe_f128_to_native(b);
  switch (op) {
    case TQBE_FCMP_ORD: return !nan_either;
    case TQBE_FCMP_UNO: return nan_either;
    case TQBE_FCMP_NE:  return nan_either || (xa != xb);
    case TQBE_FCMP_EQ:  return !nan_either && (xa == xb);
    case TQBE_FCMP_LT:  return !nan_either && (xa < xb);
    case TQBE_FCMP_LE:  return !nan_either && (xa <= xb);
    case TQBE_FCMP_GT:  return !nan_either && (xa > xb);
    default:            return !nan_either && (xa >= xb);
  }
#else
  (void)op; (void)nan_either;
  TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

/* uitofp / sitofp */
static inline tqbe_f16_t tqbe_u_to_f16_u64(uint64_t a) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits((double)a));
}
static inline float tqbe_u_to_f32_u64(uint64_t a) { return (float)a; }
static inline double tqbe_u_to_f64_u64(uint64_t a) { return (double)a; }
static inline tqbe_f128_t tqbe_u_to_f128_u64(uint64_t a) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128((tqbe_c_f128_native_t)a);
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

static inline tqbe_f16_t tqbe_bv_to_f16(const uint64_t *a, size_t n) {
  if (n == 0U) return tqbe_u16_to_f16(0U);
#if TQBE_C_HAS_FLOAT128
  size_t nw = (n + 63U) / 64U;
  tqbe_c_f128_native_t acc = (tqbe_c_f128_native_t)0.0;
  tqbe_c_f128_native_t scale = (tqbe_c_f128_native_t)1.0;
  const tqbe_c_f128_native_t step = (tqbe_c_f128_native_t)18446744073709551616.0;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    acc += (tqbe_c_f128_native_t)a[i] * scale;
    scale *= step;
  }
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits((double)acc));
#else
  (void)a; TQBE_C_UB("wide uitofp requires IEEE binary128 support");
#endif
}

static inline float tqbe_bv_to_f32(const uint64_t *a, size_t n) {
  if (n == 0U) return 0.0f;
#if TQBE_C_HAS_FLOAT128
  size_t nw = (n + 63U) / 64U;
  tqbe_c_f128_native_t acc = (tqbe_c_f128_native_t)0.0;
  tqbe_c_f128_native_t scale = (tqbe_c_f128_native_t)1.0;
  const tqbe_c_f128_native_t step = (tqbe_c_f128_native_t)18446744073709551616.0;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    acc += (tqbe_c_f128_native_t)a[i] * scale;
    scale *= step;
  }
  return (float)acc;
#else
  (void)a; TQBE_C_UB("wide uitofp requires IEEE binary128 support");
#endif
}

static inline double tqbe_bv_to_f64(const uint64_t *a, size_t n) {
  if (n == 0U) return 0.0;
#if TQBE_C_HAS_FLOAT128
  size_t nw = (n + 63U) / 64U;
  tqbe_c_f128_native_t acc = (tqbe_c_f128_native_t)0.0;
  tqbe_c_f128_native_t scale = (tqbe_c_f128_native_t)1.0;
  const tqbe_c_f128_native_t step = (tqbe_c_f128_native_t)18446744073709551616.0;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    acc += (tqbe_c_f128_native_t)a[i] * scale;
    scale *= step;
  }
  return (double)acc;
#else
  (void)a; TQBE_C_UB("wide uitofp requires IEEE binary128 support");
#endif
}

static inline tqbe_f128_t tqbe_bv_to_f128_val(const uint64_t *a, size_t n) {
  if (n == 0U) { uint64_t z[2] = {0ULL, 0ULL}; return tqbe_bv_to_f128(z); }
#if TQBE_C_HAS_FLOAT128
  size_t nw = (n + 63U) / 64U;
  tqbe_c_f128_native_t acc = (tqbe_c_f128_native_t)0.0;
  tqbe_c_f128_native_t scale = (tqbe_c_f128_native_t)1.0;
  const tqbe_c_f128_native_t step = (tqbe_c_f128_native_t)18446744073709551616.0;
  size_t i;
  for (i = 0U; i < nw; ++i) {
    acc += (tqbe_c_f128_native_t)a[i] * scale;
    scale *= step;
  }
  return tqbe_native_to_f128(acc);
#else
  (void)a; TQBE_C_UB("wide uitofp requires IEEE binary128 support");
#endif
}

static inline void tqbe_bv_unspec(uint64_t *dst, size_t n, const char *msg) {
  TQBE_C_UNSPEC(msg);
  if (n == 0U) { dst[0] = 0ULL; return; }
#ifdef TQBE_UNSPEC_ALT_WITNESS
  size_t nw = (n + 63U) / 64U;
  size_t i;
  for (i = 0U; i < nw; ++i) dst[i] = 0x5555555555555555ULL;
  tqbe_bv_normalize(dst, n);
#else
  tqbe_bv_zero(dst, n);
#endif
}

/* fptoui / fptosi over unpacked fp parts -> arbitrary width n */
static inline void tqbe_parts_to_uint(struct tqbe_fp_parts p, uint64_t *dst,
                                      size_t n) {
  if (p.special) { tqbe_bv_unspec(dst, n, "fptoui NaN or Inf"); return; }
  if (p.zero) { tqbe_bv_zero(dst, n); return; }
  if (n == 0U) {
    if (p.exp >= 0) { tqbe_bv_unspec(dst, 0U, "fptoui overflow bits<0>"); return; }
    dst[0] = 0ULL;
    return;
  }
  if (p.sign) {
    if (p.exp >= 0) { tqbe_bv_unspec(dst, n, "fptoui negative"); return; }
    tqbe_bv_zero(dst, n);
    return;
  }
  if (p.exp < 0) { tqbe_bv_zero(dst, n); return; }
  if ((size_t)p.exp >= n) { tqbe_bv_unspec(dst, n, "fptoui overflow"); return; }
  if (n <= 128U) {
    uint64_t tmp[2];
    if (p.exp >= 112) {
      tqbe_bv_shl_amt(tmp, p.sig, (uint64_t)(p.exp - 112), 128U);
    } else {
      tqbe_bv_lshr_amt(tmp, p.sig, (uint64_t)(112 - p.exp), 128U);
    }
    tqbe_bv_trunc(dst, n, tmp, 128U);
  } else {
    size_t nw = (n + 63U) / 64U;
    uint64_t tmp[TQBE_C_MAX_WIDE_WORDS];
    uint32_t sl = (uint32_t)p.exp;
    if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("fptoui wide overflow");
    if (sl >= 112U) {
      tqbe_bv_zext(tmp, n, p.sig, 128U);
      tqbe_bv_shl_amt(dst, tmp, (uint64_t)(sl - 112U), n);
    } else {
      uint64_t s1[2];
      tqbe_bv_lshr_amt(s1, p.sig, (uint64_t)(112U - sl), 128U);
      tqbe_bv_zext(dst, n, s1, 128U);
    }
  }
}

static inline void tqbe_parts_to_sint(struct tqbe_fp_parts p, uint64_t *dst,
                                      size_t n) {
  uint64_t mag[TQBE_C_MAX_WIDE_WORDS];
  size_t nw = (n == 0U) ? 1U : ((n + 63U) / 64U);
  if (n == 0U) { tqbe_bv_unspec(dst, 0U, "fptosi overflow bits<0>"); return; }
  if (p.special) { tqbe_bv_unspec(dst, n, "fptosi NaN or Inf"); return; }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("fptosi wide overflow");
  if (p.zero || p.exp < 0) { tqbe_bv_zero(dst, n); return; }
  if (!p.sign) {
    if ((size_t)p.exp >= n - 1U) { tqbe_bv_unspec(dst, n, "fptosi positive overflow"); return; }
  } else {
    if ((size_t)p.exp > n - 1U) { tqbe_bv_unspec(dst, n, "fptosi negative overflow"); return; }
    if ((size_t)p.exp == n - 1U) {
      uint64_t min_sig[2] = {0ULL, 0ULL}, int_sig[2];
      tqbe_bv_set_bit(min_sig, 128U, 112U, true);
      if (p.exp >= 112) { tqbe_bv_copy(int_sig, p.sig, 128U); } else {
        uint64_t tmp[2]; uint64_t fb = (uint64_t)(112 - p.exp);
        tqbe_bv_lshr_amt(tmp, p.sig, fb, 128U); tqbe_bv_shl_amt(int_sig, tmp, fb, 128U);
      }
      if (!tqbe_bv_eq(int_sig, min_sig, 128U)) {
        tqbe_bv_unspec(dst, n, "fptosi negative overflow");
        return;
      }
      tqbe_bv_zero(dst, n); tqbe_bv_set_bit(dst, n, n - 1U, true); return;
    }
  }
  if (n <= 128U) {
    uint64_t tmp[2];
    if (p.exp >= 112) tqbe_bv_shl_amt(tmp, p.sig, (uint64_t)(p.exp - 112), 128U);
    else tqbe_bv_lshr_amt(tmp, p.sig, (uint64_t)(112 - p.exp), 128U);
    tqbe_bv_trunc(mag, n, tmp, 128U);
  } else {
    uint32_t sl = (uint32_t)p.exp;
    if (sl >= 112U) {
      uint64_t tmp[TQBE_C_MAX_WIDE_WORDS];
      tqbe_bv_zext(tmp, n, p.sig, 128U);
      tqbe_bv_shl_amt(mag, tmp, (uint64_t)(sl - 112U), n);
    } else {
      uint64_t s1[2];
      tqbe_bv_lshr_amt(s1, p.sig, (uint64_t)(112U - sl), 128U);
      tqbe_bv_zext(mag, n, s1, 128U);
    }
  }
  if (p.sign) tqbe_bv_neg(dst, mag, n); else tqbe_bv_copy(dst, mag, n);
}

static inline float tqbe_fadd_s(float a, float b) { return a + b; }
static inline float tqbe_fsub_s(float a, float b) { return a - b; }
static inline float tqbe_fmul_s(float a, float b) { return a * b; }
static inline float tqbe_fdiv_s(float a, float b) { return a / b; }
static inline float tqbe_ffma_s(float a, float b, float c) { return fmaf(a, b, c); }
static inline float tqbe_fsqrt_s(float a) { return sqrtf(a); }

static inline double tqbe_fadd_d(double a, double b) { return a + b; }
static inline double tqbe_fsub_d(double a, double b) { return a - b; }
static inline double tqbe_fmul_d(double a, double b) { return a * b; }
static inline double tqbe_fdiv_d(double a, double b) { return a / b; }
static inline double tqbe_ffma_d(double a, double b, double c) { return fma(a, b, c); }
static inline double tqbe_fsqrt_d(double a) { return sqrt(a); }

static inline tqbe_f128_t tqbe_ffma_q(tqbe_f128_t a, tqbe_f128_t b, tqbe_f128_t c) {
  return tqbe_f128_fma(a, b, c);
}
static inline tqbe_f128_t tqbe_fsqrt_q(tqbe_f128_t a) {
  return tqbe_f128_sqrt_bits(a);
}

static inline tqbe_f16_t tqbe_fcvt_h_h(tqbe_f16_t a) { return a; }
static inline float tqbe_fcvt_h_s(tqbe_f16_t a) { return tqbe_f16_bits_to_f32(a.raw); }
static inline double tqbe_fcvt_h_d(tqbe_f16_t a) { return (double)tqbe_f16_bits_to_f32(a.raw); }
static inline tqbe_f128_t tqbe_fcvt_h_q(tqbe_f16_t a) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128((tqbe_c_f128_native_t)tqbe_f16_bits_to_f32(a.raw));
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

static inline tqbe_f16_t tqbe_fcvt_s_h(float a) {
  return tqbe_u16_to_f16(tqbe_f32_to_f16_bits(a));
}
static inline float tqbe_fcvt_s_s(float a) { return a; }
static inline double tqbe_fcvt_s_d(float a) { return (double)a; }
static inline tqbe_f128_t tqbe_fcvt_s_q(float a) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128((tqbe_c_f128_native_t)a);
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

static inline tqbe_f16_t tqbe_fcvt_d_h(double a) {
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits(a));
}
static inline float tqbe_fcvt_d_s(double a) { return (float)a; }
static inline double tqbe_fcvt_d_d(double a) { return a; }
static inline tqbe_f128_t tqbe_fcvt_d_q(double a) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_native_to_f128((tqbe_c_f128_native_t)a);
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}

static inline tqbe_f16_t tqbe_fcvt_q_h(tqbe_f128_t a) {
#if TQBE_C_HAS_FLOAT128
  return tqbe_u16_to_f16(tqbe_f64_to_f16_bits((double)tqbe_f128_to_native(a)));
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline float tqbe_fcvt_q_s(tqbe_f128_t a) {
#if TQBE_C_HAS_FLOAT128
  return (float)tqbe_f128_to_native(a);
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline double tqbe_fcvt_q_d(tqbe_f128_t a) {
#if TQBE_C_HAS_FLOAT128
  return (double)tqbe_f128_to_native(a);
#else
  (void)a; TQBE_C_UB("f128 operations require IEEE binary128 support");
#endif
}
static inline tqbe_f128_t tqbe_fcvt_q_q(tqbe_f128_t a) { return a; }

static inline tqbe_f16_t tqbe_s_to_f16_u64(size_t n, uint64_t a) {
  if (n == 0U) return tqbe_u16_to_f16(0U);
  bool neg = ((a >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t mag = neg ? tqbe_u_neg(n, a) : (a & tqbe_mask64(n));
  tqbe_f16_t res = tqbe_u_to_f16_u64(mag);
  return neg ? tqbe_fneg_h(res) : res;
}
static inline float tqbe_s_to_f32_u64(size_t n, uint64_t a) {
  if (n == 0U) return 0.0f;
  bool neg = ((a >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t mag = neg ? tqbe_u_neg(n, a) : (a & tqbe_mask64(n));
  float res = tqbe_u_to_f32_u64(mag);
  return neg ? tqbe_fneg_s(res) : res;
}
static inline double tqbe_s_to_f64_u64(size_t n, uint64_t a) {
  if (n == 0U) return 0.0;
  bool neg = ((a >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t mag = neg ? tqbe_u_neg(n, a) : (a & tqbe_mask64(n));
  double res = tqbe_u_to_f64_u64(mag);
  return neg ? tqbe_fneg_d(res) : res;
}
static inline tqbe_f128_t tqbe_s_to_f128_u64(size_t n, uint64_t a) {
  if (n == 0U) { uint64_t z[2] = {0ULL, 0ULL}; return tqbe_bv_to_f128(z); }
  bool neg = ((a >> (n - 1U)) & 1ULL) != 0ULL;
  uint64_t mag = neg ? tqbe_u_neg(n, a) : (a & tqbe_mask64(n));
  tqbe_f128_t res = tqbe_u_to_f128_u64(mag);
  return neg ? tqbe_fneg_q(res) : res;
}

static inline tqbe_f16_t tqbe_bv_sto_f16(const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t mag[TQBE_C_MAX_WIDE_WORDS];
  bool neg;
  tqbe_f16_t res;
  if (n == 0U) return tqbe_u16_to_f16(0U);
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sitofp overflow");
  neg = tqbe_bv_bit(a, n, n - 1U);
  if (neg) tqbe_bv_neg(mag, a, n); else tqbe_bv_copy(mag, a, n);
  res = tqbe_bv_to_f16(mag, n);
  return neg ? tqbe_fneg_h(res) : res;
}
static inline float tqbe_bv_sto_f32(const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t mag[TQBE_C_MAX_WIDE_WORDS];
  bool neg;
  float res;
  if (n == 0U) return 0.0f;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sitofp overflow");
  neg = tqbe_bv_bit(a, n, n - 1U);
  if (neg) tqbe_bv_neg(mag, a, n); else tqbe_bv_copy(mag, a, n);
  res = tqbe_bv_to_f32(mag, n);
  return neg ? tqbe_fneg_s(res) : res;
}
static inline double tqbe_bv_sto_f64(const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t mag[TQBE_C_MAX_WIDE_WORDS];
  bool neg;
  double res;
  if (n == 0U) return 0.0;
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sitofp overflow");
  neg = tqbe_bv_bit(a, n, n - 1U);
  if (neg) tqbe_bv_neg(mag, a, n); else tqbe_bv_copy(mag, a, n);
  res = tqbe_bv_to_f64(mag, n);
  return neg ? tqbe_fneg_d(res) : res;
}
static inline tqbe_f128_t tqbe_bv_sto_f128(const uint64_t *a, size_t n) {
  size_t nw = (n + 63U) / 64U;
  uint64_t mag[TQBE_C_MAX_WIDE_WORDS];
  bool neg;
  tqbe_f128_t res;
  if (n == 0U) { uint64_t z[2] = {0ULL, 0ULL}; return tqbe_bv_to_f128(z); }
  if (nw > TQBE_C_MAX_WIDE_WORDS) TQBE_C_UB("bv_sitofp overflow");
  neg = tqbe_bv_bit(a, n, n - 1U);
  if (neg) tqbe_bv_neg(mag, a, n); else tqbe_bv_copy(mag, a, n);
  res = tqbe_bv_to_f128_val(mag, n);
  return neg ? tqbe_fneg_q(res) : res;
}

static inline uint64_t tqbe_f16_to_u64_w(tqbe_f16_t a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_uint(tqbe_unpack_fp_d((double)tqbe_f16_bits_to_f32(a.raw)), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f32_to_u64_w(float a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_uint(tqbe_unpack_fp_d((double)a), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f64_to_u64_w(double a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_uint(tqbe_unpack_fp_d(a), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f128_to_u64_w(tqbe_f128_t a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_uint(tqbe_unpack_fp_q(a), dst, n);
  return dst[0] & tqbe_mask64(n);
}

static inline uint64_t tqbe_f16_to_s64_w(tqbe_f16_t a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_sint(tqbe_unpack_fp_d((double)tqbe_f16_bits_to_f32(a.raw)), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f32_to_s64_w(float a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_sint(tqbe_unpack_fp_d((double)a), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f64_to_s64_w(double a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_sint(tqbe_unpack_fp_d(a), dst, n);
  return dst[0] & tqbe_mask64(n);
}
static inline uint64_t tqbe_f128_to_s64_w(tqbe_f128_t a, size_t n) {
  uint64_t dst[1] = {0ULL};
  tqbe_parts_to_sint(tqbe_unpack_fp_q(a), dst, n);
  return dst[0] & tqbe_mask64(n);
}

static inline void tqbe_f16_to_bv_u(tqbe_f16_t a, uint64_t *d, size_t n) {
  tqbe_parts_to_uint(tqbe_unpack_fp_d((double)tqbe_f16_bits_to_f32(a.raw)), d, n);
}
static inline void tqbe_f32_to_bv_u(float a, uint64_t *d, size_t n) {
  tqbe_parts_to_uint(tqbe_unpack_fp_d((double)a), d, n);
}
static inline void tqbe_f64_to_bv_u(double a, uint64_t *d, size_t n) {
  tqbe_parts_to_uint(tqbe_unpack_fp_d(a), d, n);
}
static inline void tqbe_f128_to_bv_u(tqbe_f128_t a, uint64_t *d, size_t n) {
  tqbe_parts_to_uint(tqbe_unpack_fp_q(a), d, n);
}

static inline void tqbe_f16_to_bv_s(tqbe_f16_t a, uint64_t *d, size_t n) {
  tqbe_parts_to_sint(tqbe_unpack_fp_d((double)tqbe_f16_bits_to_f32(a.raw)), d, n);
}
static inline void tqbe_f32_to_bv_s(float a, uint64_t *d, size_t n) {
  tqbe_parts_to_sint(tqbe_unpack_fp_d((double)a), d, n);
}
static inline void tqbe_f64_to_bv_s(double a, uint64_t *d, size_t n) {
  tqbe_parts_to_sint(tqbe_unpack_fp_d(a), d, n);
}
static inline void tqbe_f128_to_bv_s(tqbe_f128_t a, uint64_t *d, size_t n) {
  tqbe_parts_to_sint(tqbe_unpack_fp_q(a), d, n);
}

/* ============================================================================
 * SIMD shuffle / align / blendw / SHA-256 operations
 * ========================================================================== */

static inline void tqbe_bv_shufd(uint64_t *dst, const uint64_t *src,
                                 uint8_t imm, size_t n) {
  size_t lanes128, l, i;
  if (n == 0U || n % 128U != 0U) { tqbe_bv_copy(dst, src, n); return; }
  tqbe_bv_zero(dst, n);
  lanes128 = n / 128U;
  for (l = 0U; l < lanes128; ++l) {
    for (i = 0U; i < 4U; ++i) {
      size_t sel = (size_t)((imm >> (2U * i)) & 3U);
      uint64_t dw = (src[l * 2U + sel / 2U] >> ((sel % 2U) * 32U)) & 0xFFFFFFFFULL;
      dst[l * 2U + i / 2U] |= (dw << ((i % 2U) * 32U));
    }
  }
  tqbe_bv_normalize(dst, n);
}

static inline void tqbe_bv_shufb(uint64_t *dst, const uint64_t *src,
                                 const uint64_t *ctrl, size_t n) {
  size_t lanes128, l, i;
  if (n == 0U || n % 128U != 0U) { (void)ctrl; tqbe_bv_copy(dst, src, n); return; }
  tqbe_bv_zero(dst, n);
  lanes128 = n / 128U;
  for (l = 0U; l < lanes128; ++l) {
    for (i = 0U; i < 16U; ++i) {
      size_t cb_idx = l * 16U + i;
      uint8_t c = (uint8_t)((ctrl[cb_idx / 8U] >> ((cb_idx % 8U) * 8U)) & 0xFFULL);
      uint8_t out_b = 0U;
      if ((c & 0x80U) == 0U) {
        size_t sb_idx = l * 16U + (size_t)(c & 0x0FU);
        out_b = (uint8_t)((src[sb_idx / 8U] >> ((sb_idx % 8U) * 8U)) & 0xFFULL);
      }
      dst[cb_idx / 8U] |= ((uint64_t)out_b << ((cb_idx % 8U) * 8U));
    }
  }
}

static inline void tqbe_bv_alignr(uint64_t *dst, const uint64_t *hi,
                                  const uint64_t *lo, uint8_t imm, size_t n) {
  size_t lanes128, l, i;
  if (n == 0U || n % 128U != 0U) { (void)lo; (void)imm; tqbe_bv_copy(dst, hi, n); return; }
  tqbe_bv_zero(dst, n);
  lanes128 = n / 128U;
  for (l = 0U; l < lanes128; ++l) {
    for (i = 0U; i < 16U; ++i) {
      size_t k = (size_t)imm + i;
      uint8_t out_b = 0U;
      size_t dst_b = l * 16U + i;
      if (k < 16U) {
        size_t idx = l * 16U + k;
        out_b = (uint8_t)((lo[idx / 8U] >> ((idx % 8U) * 8U)) & 0xFFULL);
      } else if (k < 32U) {
        size_t idx = l * 16U + (k - 16U);
        out_b = (uint8_t)((hi[idx / 8U] >> ((idx % 8U) * 8U)) & 0xFFULL);
      }
      dst[dst_b / 8U] |= ((uint64_t)out_b << ((dst_b % 8U) * 8U));
    }
  }
}

static inline void tqbe_bv_blendw(uint64_t *dst, const uint64_t *a,
                                  const uint64_t *b, uint8_t imm, size_t n) {
  size_t lanes128, l, i;
  if (n == 0U || n % 128U != 0U) { (void)b; (void)imm; tqbe_bv_copy(dst, a, n); return; }
  tqbe_bv_zero(dst, n);
  lanes128 = n / 128U;
  for (l = 0U; l < lanes128; ++l) {
    for (i = 0U; i < 8U; ++i) {
      bool pick_b = ((imm >> i) & 1U) != 0U;
      const uint64_t *src = pick_b ? b : a;
      size_t w16_idx = l * 8U + i;
      uint64_t v16 = (src[w16_idx / 4U] >> ((w16_idx % 4U) * 16U)) & 0xFFFFULL;
      dst[w16_idx / 4U] |= (v16 << ((w16_idx % 4U) * 16U));
    }
  }
}

static inline uint32_t tqbe_rotr32(uint32_t x, unsigned n) {
  n &= 31U;
  return (n == 0U) ? x : ((x >> n) | (x << (32U - n)));
}

static inline void tqbe_sha256rnds2(uint32_t out[4], const uint32_t cdgh[4],
                                    const uint32_t abef[4], const uint32_t wk[4]) {
  uint32_t A0 = abef[3], B0 = abef[2], E0 = abef[1], F0 = abef[0];
  uint32_t C0 = cdgh[3], D0 = cdgh[2], G0 = cdgh[1], H0 = cdgh[0];
  uint32_t ch1 = (E0 & F0) ^ ((~E0) & G0);
  uint32_t S1_1 = tqbe_rotr32(E0, 6U) ^ tqbe_rotr32(E0, 11U) ^ tqbe_rotr32(E0, 25U);
  uint32_t T1 = ch1 + S1_1 + wk[0] + H0;
  uint32_t maj1 = (A0 & B0) ^ (A0 & C0) ^ (B0 & C0);
  uint32_t S0_1 = tqbe_rotr32(A0, 2U) ^ tqbe_rotr32(A0, 13U) ^ tqbe_rotr32(A0, 22U);
  uint32_t A1 = T1 + maj1 + S0_1;
  uint32_t E1 = T1 + D0;
  uint32_t ch2 = (E1 & E0) ^ ((~E1) & F0);
  uint32_t S1_2 = tqbe_rotr32(E1, 6U) ^ tqbe_rotr32(E1, 11U) ^ tqbe_rotr32(E1, 25U);
  uint32_t T2 = ch2 + S1_2 + wk[1] + G0;
  uint32_t maj2 = (A1 & A0) ^ (A1 & B0) ^ (A0 & B0);
  uint32_t S0_2 = tqbe_rotr32(A1, 2U) ^ tqbe_rotr32(A1, 13U) ^ tqbe_rotr32(A1, 22U);
  uint32_t A2 = T2 + maj2 + S0_2;
  uint32_t E2 = T2 + C0;
  out[0] = E1; out[1] = E2; out[2] = A1; out[3] = A2;
}

static inline void tqbe_sha256msg1(uint32_t out[4], const uint32_t w0123[4],
                                    const uint32_t w4[4]) {
  uint32_t W[5];
  size_t i;
  W[0] = w0123[0]; W[1] = w0123[1]; W[2] = w0123[2]; W[3] = w0123[3]; W[4] = w4[0];
  for (i = 0U; i < 4U; ++i) {
    uint32_t s0 = tqbe_rotr32(W[i + 1U], 7U) ^ tqbe_rotr32(W[i + 1U], 18U) ^ (W[i + 1U] >> 3);
    out[i] = W[i] + s0;
  }
}

static inline void tqbe_sha256msg2(uint32_t out[4], const uint32_t sums[4],
                                    const uint32_t w[4]) {
  uint32_t s1_w2 = tqbe_rotr32(w[2], 17U) ^ tqbe_rotr32(w[2], 19U) ^ (w[2] >> 10);
  uint32_t s1_w3 = tqbe_rotr32(w[3], 17U) ^ tqbe_rotr32(w[3], 19U) ^ (w[3] >> 10);
  uint32_t W16 = sums[0] + s1_w2;
  uint32_t W17 = sums[1] + s1_w3;
  uint32_t s1_16 = tqbe_rotr32(W16, 17U) ^ tqbe_rotr32(W16, 19U) ^ (W16 >> 10);
  uint32_t s1_17 = tqbe_rotr32(W17, 17U) ^ tqbe_rotr32(W17, 19U) ^ (W17 >> 10);
  out[0] = W16; out[1] = W17;
  out[2] = sums[2] + s1_16;
  out[3] = sums[3] + s1_17;
}

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_T_RUNTIME_TQBE_RT_H */
