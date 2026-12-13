/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * QuartzSim Header-Only C++23 Runtime (`qz_sim_rt.hpp`)
 *   - UB-free `BitInt23` (`unsigned _BitInt(W)` for 1 <= W <= 128)
 *   - Wide `QBits<W>` (`uint64_t` limbs for W > 128)
 *   - Compiled 4-state `Bits4<W>` (IEEE 1364 X/Z with bit-merging `ite(X, a, b)`)
 *   - Femtosecond event-time scheduler (`QzScheduler`) with coincident NBA masks
 *   - Deterministic SplitMix64 CDC fault-injection PRNG (`QzCdcFuzz`)
 *   - Zero-overhead opt-in VCD waveform writer (`QzVcdWriter`)
 *   - Zero global mutable state (multi-instance BIO-Bus8 / multi-chip safe)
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

  static constexpr QBits zero() { return QBits{}; }
  static constexpr QBits all_ones() {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = ~UINT64_C(0);
    r.mask_top();
    return r;
  }

  static QBits from_limbs(const uint64_t* src) {
    QBits r;
    for (size_t i = 0; i < kLimbs; ++i) r.d[i] = src[i];
    r.mask_top();
    return r;
  }

  void to_limbs(uint64_t* dst) const {
    for (size_t i = 0; i < kLimbs; ++i) dst[i] = d[i];
  }

  constexpr bool get_bit(size_t idx) const {
    if (idx >= W) return false;
    return ((d[idx / 64] >> (idx % 64)) & UINT64_C(1)) != 0;
  }

  constexpr void set_bit(size_t idx, bool v) {
    if (idx >= W) return;
    if (v) d[idx / 64] |= (UINT64_C(1) << (idx % 64));
    else   d[idx / 64] &= ~(UINT64_C(1) << (idx % 64));
  }

  constexpr bool msb() const { return get_bit(W - 1); }
  constexpr bool is_zero() const {
    uint64_t acc = 0;
    for (size_t i = 0; i < kLimbs; ++i) acc |= d[i];
    return acc == 0;
  }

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
      unsigned __int128 s = (unsigned __int128)d[i] + (unsigned __int128)o.d[i] + carry;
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
      uint64_t hi = (bit_s != 0 && i > word_s) ? (d[i - word_s - 1] >> (64 - bit_s)) : 0;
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
inline UVal<W> u_from_limbs(const uint64_t* src) {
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
inline void u_to_limbs(const UVal<W>& v, uint64_t* dst) {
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
  bool neg = u_msb<W>(a);
  if (sh >= W) return neg ? u_all_ones<W>() : u_zero<W>();
  if constexpr (kIsBitInt<W>) {
    UVal<W> r = (UVal<W>)(a >> sh);
    if (neg && sh > 0) {
      UVal<W> fill = (UVal<W>)(u_all_ones<W>() << (W - sh));
      r = (UVal<W>)(r | fill);
    }
    return r;
  } else {
    return a.ashr(sh);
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
  bool sa = u_msb<W>(a);
  bool sb = u_msb<W>(b);
  if (sa != sb) return u_from_u64<1>(sa ? 1U : 0U);
  return u_from_u64<1>((a < b) ? 1U : 0U);
}

template <size_t AW, size_t LO, size_t LEN>
constexpr UVal<LEN> u_extract(const UVal<AW>& a) {
  if constexpr (LO >= AW) {
    return u_zero<LEN>();
  } else if constexpr (kIsBitInt<AW> && kIsBitInt<LEN>) {
    return (UVal<LEN>)(a >> LO);
  } else {
    UVal<LEN> r = u_zero<LEN>();
    uint64_t src[(AW + 63) / 64]{};
    uint64_t dst[(LEN + 63) / 64]{};
    u_to_limbs<AW>(a, src);
    for (size_t i = 0; i < LEN && (LO + i) < AW; ++i) {
      size_t sidx = LO + i;
      if ((src[sidx / 64] >> (sidx % 64)) & UINT64_C(1)) {
        dst[i / 64] |= (UINT64_C(1) << (i % 64));
      }
    }
    return u_from_limbs<LEN>(dst);
  }
}

template <size_t W1, size_t W2>
constexpr UVal<W1 + W2> u_concat(const UVal<W1>& hi, const UVal<W2>& lo) {
  constexpr size_t RW = W1 + W2;
  if constexpr (kIsBitInt<RW> && kIsBitInt<W1> && kIsBitInt<W2>) {
    return (UVal<RW>)(((UVal<RW>)hi << W2) | (UVal<RW>)lo);
  } else {
    uint64_t h[(W1 + 63) / 64]{};
    uint64_t l[(W2 + 63) / 64]{};
    uint64_t dst[(RW + 63) / 64]{};
    u_to_limbs<W1>(hi, h);
    u_to_limbs<W2>(lo, l);
    for (size_t i = 0; i < W2; ++i) {
      if ((l[i / 64] >> (i % 64)) & UINT64_C(1)) {
        dst[i / 64] |= (UINT64_C(1) << (i % 64));
      }
    }
    for (size_t i = 0; i < W1; ++i) {
      if ((h[i / 64] >> (i % 64)) & UINT64_C(1)) {
        size_t d = W2 + i;
        dst[d / 64] |= (UINT64_C(1) << (d % 64));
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
  UVal<W2> r = u_extract<AW, 0, W2>(a);
  if constexpr (W2 > AW) {
    if (u_msb<AW>(a)) {
      UVal<W2> mask = u_shl<W2, 64>(u_all_ones<W2>(), u_from_u64<64>(AW));
      r = (UVal<W2>)(r | mask);
    }
  }
  return r;
}

template <size_t EW, size_t N>
constexpr UVal<EW * N> u_rep(const UVal<EW>& a) {
  constexpr size_t RW = EW * N;
  uint64_t src[(EW + 63) / 64]{};
  uint64_t dst[(RW + 63) / 64]{};
  u_to_limbs<EW>(a, src);
  for (size_t r = 0; r < N; ++r) {
    for (size_t i = 0; i < EW; ++i) {
      if ((src[i / 64] >> (i % 64)) & UINT64_C(1)) {
        size_t d = r * EW + i;
        dst[d / 64] |= (UINT64_C(1) << (d % 64));
      }
    }
  }
  return u_from_limbs<RW>(dst);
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

/* IEEE 1364 arithmetic: any X operand yields all-X result. */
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
  return {u_ashr<W, NW>(a.v, s.v), u_ashr<W, NW>(a.x, s.v)};
}

template <size_t W>
constexpr Bits4<1> b4_eq(const Bits4<W>& a, const Bits4<W>& b) {
  /* If any bit is known in both and differs, equality is definitively 0. */
  UVal<W> both_known = (UVal<W>)(~(a.x | b.x));
  if (!(((a.v ^ b.v) & both_known) == u_zero<W>())) return Bits4<1>::zero();
  if (a.has_x() || b.has_x()) return Bits4<1>::all_x();
  return Bits4<1>::known(u_from_u64<1>(1U));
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
  return {u_sext<AW, W2>(a.v), u_sext<AW, W2>(a.x)};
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
  uint32_t sample_fault() {
    if (prob_ppm == 0) return 0;
    uint64_t r = next_u64();
    if ((r % UINT64_C(1000000)) >= (uint64_t)prob_ppm) return 0;
    return (uint32_t)(1U + ((r >> 32) & UINT64_C(1)));
  }
};

/* ========================================================================== */
/* 5. Femtosecond Event-Time Scheduler (`QzScheduler`)                        */
/*    Collects coincident edges at exact `t_fs` into one `dom_mask` NBA tick! */
/* ========================================================================== */

struct QzClockEntry {
  uint32_t dom_id;
  uint64_t period_fs;
  uint64_t next_edge_fs;
};

struct QzScheduler {
  uint64_t                  now_fs = 0;
  std::vector<QzClockEntry> clocks;

  void clear() { clocks.clear(); }

  void add_clock(uint32_t dom_id, uint64_t half_period_fs, int64_t phase_fs) {
    if (half_period_fs == 0 || dom_id >= 64U) return;
    uint64_t period = half_period_fs * UINT64_C(2);
    uint64_t first_edge = 0;
    if (phase_fs >= 0) {
      first_edge = (uint64_t)phase_fs;
    } else {
      uint64_t neg = (uint64_t)(-phase_fs) % period;
      first_edge = (neg == 0) ? 0 : (period - neg);
    }
    while (first_edge <= now_fs) first_edge += period;
    clocks.push_back({dom_id, period, first_edge});
  }

  template <typename TickMaskFn, typename CombFn>
  void step_until(uint64_t target_t_fs, void* ctx, qz_analog_cb_t cb, void* user,
                  TickMaskFn&& tick_mask, CombFn&& eval_comb) {
    while (!clocks.empty()) {
      uint64_t next_t = UINT64_MAX;
      for (const auto& c : clocks) {
        if (c.next_edge_fs < next_t) next_t = c.next_edge_fs;
      }
      if (next_t > target_t_fs) break;
      now_fs = next_t;
      uint64_t mask = 0;
      for (auto& c : clocks) {
        if (c.next_edge_fs == next_t) {
          mask |= (UINT64_C(1) << c.dom_id);
          c.next_edge_fs += c.period_fs;
        }
      }
      tick_mask(mask);
      eval_comb();
      if (cb) cb(ctx, now_fs, user);
    }
    if (target_t_fs > now_fs) {
      now_fs = target_t_fs;
      eval_comb();
      if (cb) cb(ctx, now_fs, user);
    }
  }
};

/* ========================================================================== */
/* 6. Zero-Overhead Opt-In VCD Writer (`QzVcdWriter`)                         */
/* ========================================================================== */

struct QzVcdWriter {
  FILE* fp = nullptr;

  ~QzVcdWriter() { close(); }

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
    fp = std::fopen(path, "w");
    if (!fp) return -1;
    std::fprintf(fp, "$timescale 1fs $end\n");
    std::fprintf(fp, "$scope module %s $end\n", mod_name ? mod_name : "top");
    for (uint32_t i = 0; i < n_sigs; ++i) {
      if (sigs[i].width == 0) continue;
      const char* kind_s = (sigs[i].kind == QZ_SIG_REG) ? "reg" : "wire";
      std::string code = id_code(i);
      std::fprintf(fp, "$var %s %u %s %s $end\n",
                   kind_s, sigs[i].width, code.c_str(), sigs[i].name);
    }
    std::fprintf(fp, "$upscope $end\n$enddefinitions $end\n");
    return 0;
  }

  template <typename GetBitsFn, typename GetXFn>
  void dump(uint64_t t_fs, const qz_signal_desc_t* sigs, uint32_t n_sigs,
            bool is_4state, GetBitsFn&& get_bits, GetXFn&& get_x) {
    if (!fp) return;
    std::fprintf(fp, "#%llu\n", (unsigned long long)t_fs);
    std::vector<uint64_t> vl, xl;
    for (uint32_t i = 0; i < n_sigs; ++i) {
      uint32_t w = sigs[i].width;
      if (w == 0) continue;
      size_t nl = (w + 63U) / 64U;
      vl.assign(nl, 0);
      xl.assign(nl, 0);
      get_bits(i, vl.data());
      if (is_4state) get_x(i, xl.data());
      std::string code = id_code(i);
      if (w == 1) {
        char ch = (xl[0] & 1U) ? 'x' : ((vl[0] & 1U) ? '1' : '0');
        std::fprintf(fp, "%c%s\n", ch, code.c_str());
      } else {
        std::fputc('b', fp);
        for (uint32_t b = w; b-- > 0;) {
          bool xb = ((xl[b / 64U] >> (b % 64U)) & UINT64_C(1)) != 0;
          bool vb = ((vl[b / 64U] >> (b % 64U)) & UINT64_C(1)) != 0;
          std::fputc(xb ? 'x' : (vb ? '1' : '0'), fp);
        }
        std::fprintf(fp, " %s\n", code.c_str());
      }
    }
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
