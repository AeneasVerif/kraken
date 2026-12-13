/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * QuartzSim Header-Only C++23 Runtime (`qz_sim_rt.hpp`)
 *   - UB-free `BitInt23` (`unsigned _BitInt(W)` for 1 <= W <= 128, native
 *     `signed _BitInt(W)` `slt`/`ashr` for 2 <= W <= 128)
 *   - Wide `QBits<W>` (`uint64_t` limbs for W > 128) with O(W/64) word-shifted
 *     `slice` and `concat`
 *   - Compiled 4-state `Bits4<W>` (IEEE 1364 X/Z with bit-merging `ite(X, a, b)`)
 *   - Stateless-rewind femtosecond event-time scheduler (`QzScheduler`) with
 *     O(1) `next_edge_after` (100% XSPICE `qz_restore` rollback-safe!)
 *   - Deterministic SplitMix64 CDC fault-injection PRNG (`QzCdcFuzz`)
 *   - Delta-compressed zero-overhead opt-in VCD writer (`QzVcdWriter`)
 *   - Zero global / thread_local mutable state (multi-instance BIO-Bus8 safe)
 */

#ifndef QUARTZ_SIM_RT_HPP
#define QUARTZ_SIM_RT_HPP

#include "qz_sim_abi.h"

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <type_traits>
#include <vector>

namespace qz {

/* ========================================================================== */
/* 1. Wide Bitvector `QBits<W>` (uint64_t limbs, W >= 1, zero C++ UB)          */
/* ========================================================================== */

template <size_t W>
struct QBits {
  static_assert(W >= 1, "QBits width must be >= 1");
  static constexpr size_t kLimbs = (W + 63) / 64;
  static constexpr uint64_t kTopMask =
      (W % 64 == 0) ? ~UINT64_C(0) : ((UINT64_C(1) << (W % 64)) - UINT64_C(1));

  uint64_t d[kLimbs]{};

  constexpr QBits() = default;
  constexpr explicit QBits(uint64_t lo) {
    d[0] = lo;
    mask_top();
  }

  constexpr void mask_top() { d[kLimbs - 1] &= kTopMask; }

  template <typename... Ts>
  static constexpr QBits of_words(Ts... ws) {
    QBits r;
    const uint64_t arr[] = {static_cast<uint64_t>(ws)...};
    constexpr size_t N = sizeof...(Ts);
    for (size_t i = 0; i < N && i < kLimbs; ++i) r.d[i] = arr[i];
    r.mask_top();
    return r;
  }

  static constexpr QBits zero() { return QBits{}; }
  static constexpr QBits all_ones() {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = ~UINT64_C(0);
    r.mask_top();
    return r;
  }

  static constexpr QBits from_limbs(const uint64_t* src) {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = src[i];
    r.mask_top();
    return r;
  }

  constexpr void to_limbs(uint64_t* dst) const {
    for (size_t i = 0; i < kLimbs; ++i) dst[i] = d[i];
  }

  constexpr bool get_bit(size_t idx) const {
    if (idx >= W) return false;
    return ((d[idx / 64] >> (idx % 64)) & UINT64_C(1)) != 0;
  }

  constexpr bool msb() const { return get_bit(W - 1); }

  constexpr QBits operator~() const {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = ~d[i];
    r.mask_top();
    return r;
  }

  constexpr QBits operator&(const QBits& o) const {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = d[i] & o.d[i];
    return r;
  }

  constexpr QBits operator|(const QBits& o) const {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = d[i] | o.d[i];
    return r;
  }

  constexpr QBits operator^(const QBits& o) const {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = d[i] ^ o.d[i];
    return r;
  }

  constexpr QBits operator+(const QBits& o) const {
    QBits r;
    unsigned __int128 carry = 0;
    for (size_t i = 0; i < kLimbs; ++i) {
      unsigned __int128 s =
          (unsigned __int128)d[i] + (unsigned __int128)o.d[i] + carry;
      r.d[i] = (uint64_t)s;
      carry = s >> 64;
    }
    r.mask_top();
    return r;
  }

  constexpr QBits operator-(const QBits& o) const {
    QBits r;
    unsigned __int128 borrow = 0;
    for (size_t i = 0; i < kLimbs; ++i) {
      unsigned __int128 a = d[i];
      unsigned __int128 b = (unsigned __int128)o.d[i] + borrow;
      r.d[i] = (uint64_t)(a - b);
      borrow = (a < b) ? 1U : 0U;
    }
    r.mask_top();
    return r;
  }

  constexpr QBits operator*(const QBits& o) const {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) {
      unsigned __int128 carry = 0;
      for (size_t j = 0; i + j < kLimbs; ++j) {
        unsigned __int128 p =
            (unsigned __int128)d[i] * (unsigned __int128)o.d[j] +
            (unsigned __int128)r.d[i + j] + carry;
        r.d[i + j] = (uint64_t)p;
        carry = p >> 64;
      }
    }
    r.mask_top();
    return r;
  }

  constexpr bool operator==(const QBits& o) const {
    for (size_t i = 0; i < kLimbs; ++i) {
      if (d[i] != o.d[i]) return false;
    }
    return true;
  }

  constexpr bool operator<(const QBits& o) const {
    for (size_t i = kLimbs; i-- > 0;) {
      if (d[i] != o.d[i]) return d[i] < o.d[i];
    }
    return false;
  }

  constexpr QBits shl(uint64_t s) const {
    if (s >= W) return zero();
    QBits r;
    size_t word_s = (size_t)(s / 64);
    size_t bit_s = (size_t)(s % 64);
    for (size_t i = word_s; i < kLimbs; ++i) {
      uint64_t lo = d[i - word_s] << bit_s;
      uint64_t hi =
          (bit_s != 0 && i > word_s) ? (d[i - word_s - 1] >> (64 - bit_s)) : 0;
      r.d[i] = lo | hi;
    }
    r.mask_top();
    return r;
  }

  constexpr QBits lshr(uint64_t s) const {
    if (s >= W) return zero();
    QBits r;
    size_t word_s = (size_t)(s / 64);
    size_t bit_s = (size_t)(s % 64);
    for (size_t i = 0; i + word_s < kLimbs; ++i) {
      uint64_t lo = d[i + word_s] >> bit_s;
      uint64_t hi = (bit_s != 0 && i + word_s + 1 < kLimbs)
                        ? (d[i + word_s + 1] << (64 - bit_s))
                        : 0;
      r.d[i] = lo | hi;
    }
    r.mask_top();
    return r;
  }

  constexpr QBits ashr(uint64_t s) const {
    bool neg = msb();
    if (s >= W) return neg ? all_ones() : zero();
    QBits r = lshr(s);
    if (neg && s > 0) {
      QBits fill = (~zero()).shl(W - s);
      r = r | fill;
    }
    return r;
  }
};

/* ========================================================================== */
/* 2. Unified 2-State Value Type `UVal<W>` (`_BitInt(W)` <= 128, else QBits)  */
/* ========================================================================== */

#if defined(__BITINT_MAXWIDTH__) && !defined(QZ_FORCE_QBITS)
template <size_t W>
using UVal = std::conditional_t<(W <= 128), unsigned _BitInt(W), QBits<W>>;
template <size_t W>
inline constexpr bool kIsBitInt = (W <= 128);
#else
template <size_t W>
using UVal = QBits<W>;
template <size_t W>
inline constexpr bool kIsBitInt = false;
#endif

template <size_t W>
constexpr UVal<W> u_zero() {
  if constexpr (kIsBitInt<W>) return (UVal<W>)0U;
  else return QBits<W>::zero();
}

template <size_t W>
constexpr UVal<W> u_all_ones() {
  if constexpr (kIsBitInt<W>) return (UVal<W>)(~(UVal<W>)0U);
  else return QBits<W>::all_ones();
}

template <size_t W>
constexpr UVal<W> u_from_u64(uint64_t v) {
  if constexpr (kIsBitInt<W>) return (UVal<W>)v;
  else return QBits<W>(v);
}

template <size_t W>
constexpr UVal<W> u_from_u128(uint64_t lo, uint64_t hi) {
  if constexpr (kIsBitInt<W>) {
    unsigned __int128 v = ((unsigned __int128)hi << 64) | (unsigned __int128)lo;
    return (UVal<W>)v;
  } else {
    QBits<W> r;
    r.d[0] = lo;
    if constexpr (QBits<W>::kLimbs > 1) r.d[1] = hi;
    r.mask_top();
    return r;
  }
}

template <size_t W>
constexpr UVal<W> u_from_limbs(const uint64_t* src) {
  if constexpr (kIsBitInt<W>) {
    if constexpr (W <= 64) {
      return (UVal<W>)src[0];
    } else {
      unsigned __int128 v =
          ((unsigned __int128)src[1] << 64) | (unsigned __int128)src[0];
      return (UVal<W>)v;
    }
  } else {
    return QBits<W>::from_limbs(src);
  }
}

template <size_t W>
constexpr void u_to_limbs(const UVal<W>& v, uint64_t* dst) {
  if constexpr (kIsBitInt<W>) {
    if constexpr (W <= 64) {
      dst[0] = (uint64_t)v;
    } else {
      unsigned __int128 wide = (unsigned __int128)v;
      dst[0] = (uint64_t)wide;
      dst[1] = (uint64_t)(wide >> 64);
    }
  } else {
    v.to_limbs(dst);
  }
}

template <size_t W>
constexpr uint64_t u_to_u64_sat(const UVal<W>& v) {
  if constexpr (kIsBitInt<W>) {
    if constexpr (W <= 64) return (uint64_t)v;
    else {
      unsigned __int128 w = (unsigned __int128)v;
      return (w >> 64) ? ~UINT64_C(0) : (uint64_t)w;
    }
  } else {
    for (size_t i = 1; i < QBits<W>::kLimbs; ++i) {
      if (v.d[i] != 0) return ~UINT64_C(0);
    }
    return v.d[0];
  }
}

template <size_t W>
constexpr bool u_msb(const UVal<W>& v) {
  if constexpr (kIsBitInt<W>) {
    if constexpr (W == 1) return (uint64_t)v != 0;
    else return ((v >> (W - 1)) & (UVal<W>)1U) != (UVal<W>)0U;
  } else {
    return v.msb();
  }
}

template <size_t W, size_t NW>
constexpr UVal<W> u_shl(const UVal<W>& a, const UVal<NW>& s) {
  uint64_t sh = u_to_u64_sat<NW>(s);
  if (sh >= W) return u_zero<W>();
  if constexpr (kIsBitInt<W>) return (UVal<W>)(a << sh);
  else return a.shl(sh);
}

template <size_t W, size_t NW>
constexpr UVal<W> u_lshr(const UVal<W>& a, const UVal<NW>& s) {
  uint64_t sh = u_to_u64_sat<NW>(s);
  if (sh >= W) return u_zero<W>();
  if constexpr (kIsBitInt<W>) return (UVal<W>)(a >> sh);
  else return a.lshr(sh);
}

template <size_t W, size_t NW>
constexpr UVal<W> u_ashr(const UVal<W>& a, const UVal<NW>& s) {
  uint64_t sh = u_to_u64_sat<NW>(s);
  if constexpr (kIsBitInt<W> && W >= 2) {
    using SVal = signed _BitInt(W);
    SVal sa = (SVal)a;
    if (sh >= W) return (sa < (SVal)0) ? u_all_ones<W>() : u_zero<W>();
    return (UVal<W>)(sa >> sh);
  } else {
    bool neg = u_msb<W>(a);
    if (sh >= W) return neg ? u_all_ones<W>() : u_zero<W>();
    if constexpr (kIsBitInt<W>) {
      return a; /* W == 1 and sh == 0 */
    } else {
      return a.ashr(sh);
    }
  }
}

template <size_t W>
constexpr UVal<1> u_eq(const UVal<W>& a, const UVal<W>& b) {
  return u_from_u64<1>((a == b) ? 1U : 0U);
}

template <size_t W>
constexpr UVal<1> u_ult(const UVal<W>& a, const UVal<W>& b) {
  return u_from_u64<1>((a < b) ? 1U : 0U);
}

template <size_t W>
constexpr UVal<1> u_slt(const UVal<W>& a, const UVal<W>& b) {
  if constexpr (kIsBitInt<W> && W >= 2) {
    using SVal = signed _BitInt(W);
    return u_from_u64<1>(((SVal)a < (SVal)b) ? 1U : 0U);
  } else {
    bool sa = u_msb<W>(a);
    bool sb = u_msb<W>(b);
    if (sa != sb) return u_from_u64<1>(sa ? 1U : 0U);
    return u_from_u64<1>((a < b) ? 1U : 0U);
  }
}

/* Word-shifted O(LEN/64) extract for arbitrary widths (zero bit-by-bit loops!) */
template <size_t AW, size_t LO, size_t LEN>
constexpr UVal<LEN> u_extract(const UVal<AW>& a) {
  if constexpr (LO >= AW) {
    return u_zero<LEN>();
  } else if constexpr (kIsBitInt<AW> && kIsBitInt<LEN>) {
    return (UVal<LEN>)(a >> LO);
  } else {
    constexpr size_t kSrcL = (AW + 63) / 64;
    constexpr size_t kDstL = (LEN + 63) / 64;
    uint64_t src[kSrcL]{};
    uint64_t dst[kDstL]{};
    u_to_limbs<AW>(a, src);
    constexpr size_t word_off = LO / 64;
    constexpr size_t bit_off = LO % 64;
    for (size_t i = 0; i < kDstL; ++i) {
      size_t si = i + word_off;
      uint64_t lo_w = (si < kSrcL) ? (src[si] >> bit_off) : 0ULL;
      uint64_t hi_w = 0ULL;
      if constexpr (bit_off != 0) {
        if ((si + 1) < kSrcL) hi_w = (src[si + 1] << (64 - bit_off));
      }
      dst[i] = lo_w | hi_w;
    }
    return u_from_limbs<LEN>(dst);
  }
}

/* Word-shifted O((W1+W2)/64) concat for arbitrary widths */
template <size_t W1, size_t W2>
constexpr UVal<W1 + W2> u_concat(const UVal<W1>& hi, const UVal<W2>& lo) {
  static_assert(W1 >= 1 && W2 >= 1, "u_concat requires positive widths");
  constexpr size_t RW = W1 + W2;
  if constexpr (kIsBitInt<RW> && kIsBitInt<W1> && kIsBitInt<W2>) {
    return (UVal<RW>)(((UVal<RW>)hi << W2) | (UVal<RW>)lo);
  } else {
    constexpr size_t kHiL = (W1 + 63) / 64;
    constexpr size_t kLoL = (W2 + 63) / 64;
    constexpr size_t kDstL = (RW + 63) / 64;
    uint64_t h[kHiL]{};
    uint64_t l[kLoL]{};
    uint64_t dst[kDstL]{};
    u_to_limbs<W1>(hi, h);
    u_to_limbs<W2>(lo, l);
    for (size_t i = 0; i < kLoL; ++i) dst[i] = l[i];
    constexpr size_t word_off = W2 / 64;
    constexpr size_t bit_off = W2 % 64;
    for (size_t i = 0; i < kHiL; ++i) {
      if (i + word_off < kDstL) {
        dst[i + word_off] |= (h[i] << bit_off);
      }
      if constexpr (bit_off != 0) {
        if ((i + word_off + 1) < kDstL) {
          dst[i + word_off + 1] |= (h[i] >> (64 - bit_off));
        }
      }
    }
    return u_from_limbs<RW>(dst);
  }
}

template <size_t AW, size_t W2>
constexpr UVal<W2> u_zext(const UVal<AW>& a) {
  return u_extract<AW, 0, W2>(a);
}

template <size_t AW, size_t W2>
constexpr UVal<W2> u_sext(const UVal<AW>& a) {
  if constexpr (kIsBitInt<AW> && kIsBitInt<W2> && AW >= 2 && W2 > AW) {
    using SA = signed _BitInt(AW);
    using SW = signed _BitInt(W2);
    return (UVal<W2>)(SW)(SA)a;
  } else {
    UVal<W2> r = u_extract<AW, 0, W2>(a);
    if constexpr (W2 > AW) {
      if (u_msb<AW>(a)) {
        UVal<W2> mask = u_shl<W2, 64>(u_all_ones<W2>(), u_from_u64<64>(AW));
        r = (UVal<W2>)(r | mask);
      }
    }
    return r;
  }
}

template <size_t EW, size_t N>
constexpr UVal<EW * N> u_rep(const UVal<EW>& a) {
  constexpr size_t RW = EW * N;
  if constexpr (kIsBitInt<RW> && kIsBitInt<EW>) {
    UVal<RW> r = u_zero<RW>();
    UVal<RW> ext = (UVal<RW>)a;
    for (size_t k = 0; k < N; ++k) {
      r = (UVal<RW>)(r | (ext << (k * EW)));
    }
    return r;
  } else {
    QBits<RW> r;
    QBits<RW> ext = u_extract<EW, 0, RW>(a);
    for (size_t k = 0; k < N; ++k) {
      r = r | ext.shl(k * EW);
    }
    return r;
  }
}

template <size_t W>
constexpr UVal<W> u_ite(const UVal<1>& c, const UVal<W>& t, const UVal<W>& f) {
  return (u_to_u64_sat<1>(c) != 0) ? t : f;
}

/* ========================================================================== */
/* 3. Compiled 4-State `Bits4<W>` (IEEE 1364 X/Z with bit-merging `ite`)      */
/*    Invariant: unknown bits have x_bit = 1 and v_bit = 0 (canonical).       */
/* ========================================================================== */

template <size_t W>
struct Bits4 {
  UVal<W> v;
  UVal<W> x;

  static constexpr Bits4 known(const UVal<W>& val) { return {val, u_zero<W>()}; }
  static constexpr Bits4 zero() { return {u_zero<W>(), u_zero<W>()}; }
  static constexpr Bits4 all_x() { return {u_zero<W>(), u_all_ones<W>()}; }
  static constexpr Bits4 from_u64(uint64_t val) {
    return {u_from_u64<W>(val), u_zero<W>()};
  }

  constexpr bool has_x() const { return !(x == u_zero<W>()); }
  constexpr Bits4 canon() const { return {(UVal<W>)(v & ~x), x}; }
};

template <size_t W>
constexpr Bits4<W> b4_not(const Bits4<W>& a) {
  return {(UVal<W>)((~a.v) & (~a.x)), a.x};
}

/* IEEE 1364 AND: known 0 dominates X! */
template <size_t W>
constexpr Bits4<W> b4_and(const Bits4<W>& a, const Bits4<W>& b) {
  UVal<W> a0 = (UVal<W>)((~a.v) & (~a.x));
  UVal<W> b0 = (UVal<W>)((~b.v) & (~b.x));
  UVal<W> x_out = (UVal<W>)((a.x | b.x) & (~(a0 | b0)));
  UVal<W> v_out = (UVal<W>)((a.v & b.v) & (~x_out));
  return {v_out, x_out};
}

/* IEEE 1364 OR: known 1 dominates X! */
template <size_t W>
constexpr Bits4<W> b4_or(const Bits4<W>& a, const Bits4<W>& b) {
  UVal<W> a1 = (UVal<W>)(a.v & (~a.x));
  UVal<W> b1 = (UVal<W>)(b.v & (~b.x));
  UVal<W> x_out = (UVal<W>)((a.x | b.x) & (~(a1 | b1)));
  UVal<W> v_out = (UVal<W>)((a1 | b1) & (~x_out));
  return {v_out, x_out};
}

template <size_t W>
constexpr Bits4<W> b4_xor(const Bits4<W>& a, const Bits4<W>& b) {
  UVal<W> x_out = (UVal<W>)(a.x | b.x);
  UVal<W> v_out = (UVal<W>)((a.v ^ b.v) & (~x_out));
  return {v_out, x_out};
}

template <size_t W>
constexpr Bits4<W> b4_add(const Bits4<W>& a, const Bits4<W>& b) {
  if (a.has_x() || b.has_x()) return Bits4<W>::all_x();
  return Bits4<W>::known((UVal<W>)(a.v + b.v));
}

template <size_t W>
constexpr Bits4<W> b4_sub(const Bits4<W>& a, const Bits4<W>& b) {
  if (a.has_x() || b.has_x()) return Bits4<W>::all_x();
  return Bits4<W>::known((UVal<W>)(a.v - b.v));
}

template <size_t W>
constexpr Bits4<W> b4_mul(const Bits4<W>& a, const Bits4<W>& b) {
  if (a.has_x() || b.has_x()) return Bits4<W>::all_x();
  return Bits4<W>::known((UVal<W>)(a.v * b.v));
}

template <size_t W, size_t NW>
constexpr Bits4<W> b4_shl(const Bits4<W>& a, const Bits4<NW>& s) {
  if (s.has_x()) return Bits4<W>::all_x();
  return {u_shl<W, NW>(a.v, s.v), u_shl<W, NW>(a.x, s.v)};
}

template <size_t W, size_t NW>
constexpr Bits4<W> b4_lshr(const Bits4<W>& a, const Bits4<NW>& s) {
  if (s.has_x()) return Bits4<W>::all_x();
  return {u_lshr<W, NW>(a.v, s.v), u_lshr<W, NW>(a.x, s.v)};
}

template <size_t W, size_t NW>
constexpr Bits4<W> b4_ashr(const Bits4<W>& a, const Bits4<NW>& s) {
  if (s.has_x()) return Bits4<W>::all_x();
  return Bits4<W>{u_ashr<W, NW>(a.v, s.v), u_ashr<W, NW>(a.x, s.v)}.canon();
}

template <size_t W>
constexpr Bits4<1> b4_eq(const Bits4<W>& a, const Bits4<W>& b) {
#if defined(QZ_4STATE_RTL_PESSIMISTIC_EQ)
  if (a.has_x() || b.has_x()) return Bits4<1>::all_x();
  return Bits4<1>::known(u_eq<W>(a.v, b.v));
#else
  UVal<W> both_known = (UVal<W>)(~(a.x | b.x));
  if (!(((a.v ^ b.v) & both_known) == u_zero<W>())) return Bits4<1>::zero();
  if (a.has_x() || b.has_x()) return Bits4<1>::all_x();
  return Bits4<1>::known(u_from_u64<1>(1U));
#endif
}

template <size_t W>
constexpr Bits4<1> b4_ult(const Bits4<W>& a, const Bits4<W>& b) {
  if (a.has_x() || b.has_x()) return Bits4<1>::all_x();
  return Bits4<1>::known(u_ult<W>(a.v, b.v));
}

template <size_t W>
constexpr Bits4<1> b4_slt(const Bits4<W>& a, const Bits4<W>& b) {
  if (a.has_x() || b.has_x()) return Bits4<1>::all_x();
  return Bits4<1>::known(u_slt<W>(a.v, b.v));
}

template <size_t AW, size_t LO, size_t LEN>
constexpr Bits4<LEN> b4_extract(const Bits4<AW>& a) {
  return {u_extract<AW, LO, LEN>(a.v), u_extract<AW, LO, LEN>(a.x)};
}

template <size_t W1, size_t W2>
constexpr Bits4<W1 + W2> b4_concat(const Bits4<W1>& hi, const Bits4<W2>& lo) {
  return {u_concat<W1, W2>(hi.v, lo.v), u_concat<W1, W2>(hi.x, lo.x)};
}

template <size_t AW, size_t W2>
constexpr Bits4<W2> b4_zext(const Bits4<AW>& a) {
  return {u_zext<AW, W2>(a.v), u_zext<AW, W2>(a.x)};
}

template <size_t AW, size_t W2>
constexpr Bits4<W2> b4_sext(const Bits4<AW>& a) {
  return Bits4<W2>{u_sext<AW, W2>(a.v), u_sext<AW, W2>(a.x)}.canon();
}

template <size_t EW, size_t N>
constexpr Bits4<EW * N> b4_rep(const Bits4<EW>& a) {
  return {u_rep<EW, N>(a.v), u_rep<EW, N>(a.x)};
}

/* IEEE 1364 bit-merging ITE: when c is X, matching known bits of t & f stay known! */
template <size_t W>
constexpr Bits4<W> b4_ite(const Bits4<1>& c, const Bits4<W>& t, const Bits4<W>& f) {
  if (c.has_x()) {
    UVal<W> x_out = (UVal<W>)(t.x | f.x | (t.v ^ f.v));
    UVal<W> v_out = (UVal<W>)(t.v & (~x_out));
    return {v_out, x_out};
  }
  return (u_to_u64_sat<1>(c.v) != 0) ? t : f;
}

/* IEEE 1364 bitwise mux `(s ? b : a)` with per-bit X bit-merging (matching Yosys `$bwmux`). */
template <size_t W>
constexpr Bits4<W> b4_bwmux(const Bits4<W>& s, const Bits4<W>& b, const Bits4<W>& a) {
  /* Consensus term `(a & b)` keeps known-equal bits known even when `s` bit is X! */
  return b4_or<W>(b4_or<W>(b4_and<W>(s, b), b4_and<W>(b4_not<W>(s), a)), b4_and<W>(a, b));
}

/* IEEE 1364 case equality `===` (matching Yosys `$eqx`): compares both v and x rails! */
template <size_t W>
constexpr Bits4<1> b4_eqx(const Bits4<W>& a, const Bits4<W>& b) {
  Bits4<W> ac = a.canon();
  Bits4<W> bc = b.canon();
  return Bits4<1>::from_u64((ac.v == bc.v && ac.x == bc.x) ? 1ULL : 0ULL);
}

/* Yosys `$shiftx` 4-state helper: out-of-range bit positions fill with X instead of 0! */
template <size_t W, size_t NW>
constexpr Bits4<W> b4_shiftx(const Bits4<W>& a, const Bits4<NW>& s) {
  if (s.has_x()) return Bits4<W>::all_x();
  uint64_t sh = u_to_u64_sat<NW>(s.v);
  if (sh >= W) return Bits4<W>::all_x();
  UVal<W> v_sh = u_lshr<W, NW>(a.v, s.v);
  UVal<W> x_sh = u_lshr<W, NW>(a.x, s.v);
  if (sh > 0) {
    UVal<W> oob_x = u_shl<W, 64>(u_all_ones<W>(), u_from_u64<64>(W - sh));
    x_sh = (UVal<W>)(x_sh | oob_x);
  }
  return Bits4<W>{v_sh, x_sh}.canon();
}

/* ========================================================================== */
/* 4. Deterministic SplitMix64 PRNG for `--cdc-fuzz`                          */
/* ========================================================================== */

struct QzCdcFuzz {
  uint64_t state       = UINT64_C(0x9E3779B97F4A7C15);
  uint64_t aperture_fs = 0;
  uint32_t prob_ppm    = 0;

  void configure(uint64_t seed, uint64_t ap_fs, uint32_t ppm) {
    state = seed ? seed : UINT64_C(0x9E3779B97F4A7C15);
    aperture_fs = ap_fs;
    prob_ppm = ppm;
  }

  uint64_t next_u64() {
    uint64_t z = (state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
  }

  /* Returns 0 = normal, 1 = hold previous (-1 cyc slip), 2 = random metastability */
  uint32_t sample_fault(uint64_t skew_fs = 0) {
    if (prob_ppm == 0) return 0;
    if (aperture_fs != 0 && skew_fs > aperture_fs) return 0;
    uint64_t r = next_u64();
    if ((r % UINT64_C(1000000)) >= (uint64_t)prob_ppm) return 0;
    return (uint32_t)(1U + ((r >> 32) & UINT64_C(1)));
  }

  template <size_t W>
  UVal<W> random_uval() {
    constexpr size_t kL = (W + 63) / 64;
    uint64_t limbs[kL]{};
    for (size_t i = 0; i < kL; ++i) limbs[i] = next_u64();
    return u_from_limbs<W>(limbs);
  }

  template <size_t W>
  Bits4<W> random_bits4() {
    return Bits4<W>::known(random_uval<W>());
  }

  /* Per-transitioning-bit CDC skew: perturbs ONLY bits changing between `prev_d` and `raw_d`,
   * preserving valid single-bit Gray-coded synchronizers while exposing multi-bit CDC bugs! */
  template <size_t W>
  UVal<W> skew_uval(const UVal<W>& prev_d, const UVal<W>& raw_d) {
    UVal<W> rmask = random_uval<W>();
    return (UVal<W>)((prev_d & (~rmask)) | (raw_d & rmask));
  }

  template <size_t W>
  Bits4<W> skew_bits4(const Bits4<W>& prev_d, const Bits4<W>& raw_d) {
    UVal<W> rmask = random_uval<W>();
    UVal<W> v = (UVal<W>)((prev_d.v & (~rmask)) | (raw_d.v & rmask));
    UVal<W> x = (UVal<W>)((prev_d.x & (~rmask)) | (raw_d.x & rmask));
    return Bits4<W>{v, x}.canon();
  }
};

/* ========================================================================== */
/* 5. Stateless-Rewind Femtosecond Event-Time Scheduler (`QzScheduler`)       */
/*    O(1) `next_edge_after(now_fs)` -> 100% XSPICE `qz_restore` rollback safe*/
/* ========================================================================== */

struct QzClockEntry {
  uint32_t dom_id;
  uint64_t period_fs;
  uint64_t offset_fs; /* canonical phase in [0, period_fs) */

  /* Strictly > t_fs in O(1), overflow-checked (returns false if next edge > UINT64_MAX)! */
  constexpr bool next_edge_after(uint64_t t_fs, uint64_t& out_edge) const {
    if (period_fs == 0) return false;
    if (t_fs < offset_fs) {
      out_edge = offset_fs;
      return true;
    }
    uint64_t diff = t_fs - offset_fs;
    uint64_t k = diff / period_fs;
    if (k == UINT64_MAX) return false;
    k += UINT64_C(1);
    uint64_t prod = 0;
    if (__builtin_mul_overflow(k, period_fs, &prod)) return false;
    uint64_t res = 0;
    if (__builtin_add_overflow(offset_fs, prod, &res)) return false;
    if (res <= t_fs) return false;
    out_edge = res;
    return true;
  }
};

struct QzScheduler {
  uint64_t                  now_fs = 0;
  std::vector<QzClockEntry> clocks;

  void clear() { clocks.clear(); }

  /* Safe for all int64_t including INT64_MIN; rejects half_period_fs > UINT64_MAX / 4
   * so `period = half_period_fs * 2` can never wrap to 0 (no SIGFPE!). */
  void add_clock(uint32_t dom_id, uint64_t half_period_fs, int64_t phase_fs,
                 bool is_negedge = false) {
    if (half_period_fs == 0 || half_period_fs > (UINT64_MAX / UINT64_C(4)) || dom_id >= 64U) {
      return;
    }
    uint64_t period = half_period_fs * UINT64_C(2);
    uint64_t offset = 0;
    if (phase_fs >= 0) {
      offset = (uint64_t)phase_fs % period;
    } else {
      uint64_t abs_p = UINT64_C(0) - (uint64_t)phase_fs; /* INT64_MIN safe! */
      uint64_t rem = abs_p % period;
      offset = (rem == 0) ? 0 : (period - rem);
    }
    if (is_negedge) {
      offset = (offset + half_period_fs) % period;
    }
    for (auto& c : clocks) {
      if (c.dom_id == dom_id) {
        c.period_fs = period;
        c.offset_fs = offset;
        return;
      }
    }
    clocks.push_back({dom_id, period, offset});
  }

  template <typename TickMaskFn, typename CombFn>
  void step_until(uint64_t target_t_fs, void* ctx, qz_analog_cb_t cb, void* user,
                  TickMaskFn&& tick_mask, CombFn&& eval_comb) {
    while (!clocks.empty()) {
      uint64_t next_t = UINT64_MAX;
      bool found = false;
      for (const auto& c : clocks) {
        uint64_t e = 0;
        if (c.next_edge_after(now_fs, e) && (!found || e < next_t)) {
          next_t = e;
          found = true;
        }
      }
      if (!found || next_t > target_t_fs || next_t <= now_fs) break;
      uint64_t prev_t = now_fs;
      now_fs = next_t;
      uint64_t mask = 0;
      for (const auto& c : clocks) {
        uint64_t e = 0;
        if (c.next_edge_after(prev_t, e) && e == next_t) {
          mask |= (UINT64_C(1) << c.dom_id);
        }
      }
      /* Note: tick_mask already calls qz_eval_comb at the end of NBA commit! */
      tick_mask(mask);
      if (cb) {
        cb(ctx, now_fs, user);
        eval_comb();
      }
    }
    if (target_t_fs > now_fs) {
      now_fs = target_t_fs;
      eval_comb();
      if (cb) {
        cb(ctx, now_fs, user);
        eval_comb();
      }
    }
  }
};

/* ========================================================================== */
/* 6. Delta-Compressed Zero-Overhead Opt-In VCD Writer (`QzVcdWriter`)        */
/* ========================================================================== */

struct QzVcdWriter {
  FILE*                 fp = nullptr;
  bool                  first_dump = true;
  std::vector<uint64_t> prev_v;
  std::vector<uint64_t> prev_x;
  std::vector<size_t>   sig_limb_off;
  std::vector<uint64_t> scratch_v;
  std::vector<uint64_t> scratch_x;

  QzVcdWriter() = default;
  QzVcdWriter(const QzVcdWriter&) = delete;
  QzVcdWriter& operator=(const QzVcdWriter&) = delete;
  ~QzVcdWriter() { close(); }

  static std::string sanitize_vcd_name(const char* raw) {
    if (!raw || !*raw) return "unnamed";
    std::string out;
    for (const unsigned char* p = (const unsigned char*)raw; *p; ++p) {
      unsigned char ch = *p;
      out.push_back((ch <= 0x20 || ch >= 0x7F) ? '_' : (char)ch);
    }
    return out;
  }

  static std::string id_code(uint32_t idx) {
    std::string s;
    uint32_t n = idx;
    do {
      s.push_back((char)('!' + (n % 94U)));
      n /= 94U;
    } while (n > 0);
    return s;
  }

  int open(const char* path, const char* mod_name,
           const qz_signal_desc_t* sigs, uint32_t n_sigs) {
    close();
    if (!path || !*path) return -1;
    fp = std::fopen(path, "w");
    if (!fp) return -1;
    first_dump = true;
    sig_limb_off.resize(n_sigs + 1, 0);
    size_t max_nl = 1;
    for (uint32_t i = 0; i < n_sigs; ++i) {
      size_t nl = (sigs[i].width == 0) ? 0 : ((sigs[i].width + 63U) / 64U);
      sig_limb_off[i + 1] = sig_limb_off[i] + nl;
      if (nl > max_nl) max_nl = nl;
    }
    prev_v.assign(sig_limb_off[n_sigs], 0);
    prev_x.assign(sig_limb_off[n_sigs], 0);
    scratch_v.assign(max_nl, 0);
    scratch_x.assign(max_nl, 0);

    std::string m_clean = sanitize_vcd_name(mod_name ? mod_name : "top");
    std::fprintf(fp, "$timescale 1fs $end\n");
    std::fprintf(fp, "$scope module %s $end\n", m_clean.c_str());
    for (uint32_t i = 0; i < n_sigs; ++i) {
      if (sigs[i].width == 0) continue;
      const char* kind_s = (sigs[i].kind == QZ_SIG_REG) ? "reg" : "wire";
      std::string code = id_code(i);
      std::string s_clean = sanitize_vcd_name(sigs[i].name);
      std::fprintf(fp, "$var %s %u %s %s $end\n",
                   kind_s, sigs[i].width, code.c_str(), s_clean.c_str());
    }
    std::fprintf(fp, "$upscope $end\n$enddefinitions $end\n");
    return 0;
  }

  template <typename GetBitsFn, typename GetXFn>
  void dump(uint64_t t_fs, const qz_signal_desc_t* sigs, uint32_t n_sigs,
            bool is_4state, GetBitsFn&& get_bits, GetXFn&& get_x) {
    if (!fp) return;
    bool header_emitted = false;
    for (uint32_t i = 0; i < n_sigs; ++i) {
      uint32_t w = sigs[i].width;
      if (w == 0) continue;
      size_t nl = (w + 63U) / 64U;
      size_t off = sig_limb_off[i];
      std::memset(scratch_v.data(), 0, nl * sizeof(uint64_t));
      std::memset(scratch_x.data(), 0, nl * sizeof(uint64_t));
      get_bits(i, scratch_v.data());
      if (is_4state) get_x(i, scratch_x.data());
      if (!first_dump &&
          std::memcmp(&prev_v[off], scratch_v.data(), nl * sizeof(uint64_t)) == 0 &&
          std::memcmp(&prev_x[off], scratch_x.data(), nl * sizeof(uint64_t)) == 0) {
        continue;
      }
      std::memcpy(&prev_v[off], scratch_v.data(), nl * sizeof(uint64_t));
      std::memcpy(&prev_x[off], scratch_x.data(), nl * sizeof(uint64_t));
      if (!header_emitted) {
        std::fprintf(fp, "#%llu\n", (unsigned long long)t_fs);
        header_emitted = true;
      }
      std::string code = id_code(i);
      if (w == 1) {
        char ch = (scratch_x[0] & 1U) ? 'x' : ((scratch_v[0] & 1U) ? '1' : '0');
        std::fprintf(fp, "%c%s\n", ch, code.c_str());
      } else {
        std::fputc('b', fp);
        for (uint32_t b = w; b-- > 0;) {
          bool xb = ((scratch_x[b / 64U] >> (b % 64U)) & UINT64_C(1)) != 0;
          bool vb = ((scratch_v[b / 64U] >> (b % 64U)) & UINT64_C(1)) != 0;
          std::fputc(xb ? 'x' : (vb ? '1' : '0'), fp);
        }
        std::fprintf(fp, " %s\n", code.c_str());
      }
    }
    first_dump = false;
  }

  void close() {
    if (fp) {
      std::fclose(fp);
      fp = nullptr;
    }
  }
};

}  // namespace qz

#endif  // QUARTZ_SIM_RT_HPP
