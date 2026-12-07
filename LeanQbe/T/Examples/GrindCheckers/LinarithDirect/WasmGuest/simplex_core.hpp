// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Freestanding, zero-recursion C++20 Dutertre-de Moura Dual Simplex solver for `LFK1`.
// Dense tableau + exact 64-bit `Rat` with transparent 24-limb `BigUInt` promotion (768-bit).
// Every function has `<= 4` Wasm params (`0` param spilling in `Wasm/Normalize.lean`),
// zero bulk-memory ops, and small cohesive `noinline` helpers so every lowered function has
// `<= 42` basic blocks for fast x86-64 kernel certification within low RAM.
#pragma once

#include <stddef.h>
#include <stdint.h>

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"

namespace lfk_simplex {

static constexpr uint32_t LFK_MAGIC = 0x314B464Cu;
static constexpr uint64_t SMALL_LIM = (1ULL << 62) - 1ULL;
static constexpr uint32_t BIG_MAX_LIMBS = 24u;  // 768-bit unsigned integer
static constexpr uint32_t MAX_PIVOTS = 200000u;

struct MemView {
  uint8_t* base;
  uint32_t cap;
  bool in_bounds(uint32_t off, uint32_t len) const noexcept {
    return off <= cap && len <= cap - off;
  }
  __attribute__((noinline)) uint64_t rd64(uint32_t off) const noexcept {
#ifdef __wasm__
    return *reinterpret_cast<const uint64_t*>(base + off);
#else
    uint64_t v = 0;
    const uint8_t* p = base + off;
    for (uint32_t i = 0; i < 8u; ++i) v |= static_cast<uint64_t>(p[i]) << (8u * i);
    return v;
#endif
  }
  __attribute__((noinline)) void wr64(uint32_t off, uint64_t v) const noexcept {
#ifdef __wasm__
    *reinterpret_cast<uint64_t*>(base + off) = v;
#else
    uint8_t* p = base + off;
    for (uint32_t i = 0; i < 8u; ++i) p[i] = static_cast<uint8_t>((v >> (8u * i)) & 0xFFu);
#endif
  }
};

static inline MemView wasm_linear_mem() noexcept {
#ifdef __wasm__
  return MemView{nullptr, static_cast<uint32_t>(__builtin_wasm_memory_size(0)) << 16u};
#else
  return MemView{nullptr, 0u};
#endif
}

static inline uint64_t abs_i64(int64_t x) noexcept {
  uint64_t u = static_cast<uint64_t>(x);
  return (x < 0) ? (0ULL - u) : u;
}

__attribute__((noinline)) static uint64_t gcd_u64(uint64_t a, uint64_t b) noexcept {
  while (b != 0ULL) {
    uint64_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

__attribute__((noinline)) static bool mul_u64_fits_small(uint64_t a, uint64_t b,
                                                         uint64_t& out) noexcept {
  if (a == 0ULL || b == 0ULL) {
    out = 0ULL;
    return true;
  }
  if (a > SMALL_LIM / b) return false;
  out = a * b;
  return true;
}

struct BigUInt {
  uint32_t len;
  uint32_t d[BIG_MAX_LIMBS];

  void set_zero() noexcept { len = 0u; }
  bool is_zero() const noexcept { return len == 0u; }
  bool is_one() const noexcept { return len == 1u && d[0] == 1u; }
  void trim() noexcept;
  void set_u64(uint64_t v) noexcept;
};

__attribute__((noinline)) static void bu_trim(BigUInt& x) noexcept {
  while (x.len > 0u && x.d[x.len - 1u] == 0u) --x.len;
}

__attribute__((noinline)) static void bu_copy(BigUInt& dst, const BigUInt& src) noexcept {
  dst.len = src.len;
  for (uint32_t i = 0u; i < src.len; ++i) dst.d[i] = src.d[i];
}

__attribute__((noinline)) static void bu_zero_limbs(BigUInt& x, uint32_t n) noexcept {
  for (uint32_t i = 0u; i < n; ++i) x.d[i] = 0u;
}

__attribute__((noinline)) static void bu_set_u64(BigUInt& x, uint64_t v) noexcept {
  if (v == 0ULL) {
    x.len = 0u;
  } else if (v <= 0xFFFFFFFFULL) {
    x.len = 1u;
    x.d[0] = static_cast<uint32_t>(v);
  } else {
    x.len = 2u;
    x.d[0] = static_cast<uint32_t>(v);
    x.d[1] = static_cast<uint32_t>(v >> 32u);
  }
}

inline void BigUInt::trim() noexcept { bu_trim(*this); }
inline void BigUInt::set_u64(uint64_t v) noexcept { bu_set_u64(*this, v); }

__attribute__((noinline)) static bool bu_fits_small(const BigUInt& x, uint64_t& out) noexcept {
  if (x.len == 0u) {
    out = 0ULL;
    return true;
  }
  if (x.len == 1u) {
    out = x.d[0];
    return true;
  }
  if (x.len == 2u) {
    uint64_t v = static_cast<uint64_t>(x.d[0]) | (static_cast<uint64_t>(x.d[1]) << 32u);
    if (v <= SMALL_LIM) {
      out = v;
      return true;
    }
  }
  return false;
}

__attribute__((noinline)) static int bu_cmp(const BigUInt& a, const BigUInt& b) noexcept {
  if (a.len != b.len) return (a.len < b.len) ? -1 : 1;
  for (uint32_t i = a.len; i > 0u; --i) {
    if (a.d[i - 1u] != b.d[i - 1u]) return (a.d[i - 1u] < b.d[i - 1u]) ? -1 : 1;
  }
  return 0;
}

__attribute__((noinline)) static bool bu_add(const BigUInt& a, const BigUInt& b,
                                             BigUInt& out) noexcept {
  uint32_t n = (a.len > b.len) ? a.len : b.len;
  uint64_t carry = 0ULL;
  for (uint32_t i = 0u; i < n; ++i) {
    uint64_t av = (i < a.len) ? a.d[i] : 0ULL;
    uint64_t bv = (i < b.len) ? b.d[i] : 0ULL;
    uint64_t s = av + bv + carry;
    out.d[i] = static_cast<uint32_t>(s);
    carry = s >> 32u;
  }
  if (carry != 0ULL) {
    if (n >= BIG_MAX_LIMBS) return false;
    out.d[n++] = static_cast<uint32_t>(carry);
  }
  out.len = n;
  bu_trim(out);
  return true;
}

__attribute__((noinline)) static void bu_sub(const BigUInt& a, const BigUInt& b,
                                             BigUInt& out) noexcept {
  uint64_t borrow = 0ULL;
  for (uint32_t i = 0u; i < a.len; ++i) {
    uint64_t av = a.d[i];
    uint64_t bv = (i < b.len) ? b.d[i] : 0ULL;
    uint64_t sub = bv + borrow;
    if (av >= sub) {
      out.d[i] = static_cast<uint32_t>(av - sub);
      borrow = 0ULL;
    } else {
      out.d[i] = static_cast<uint32_t>((1ULL << 32u) + av - sub);
      borrow = 1ULL;
    }
  }
  out.len = a.len;
  bu_trim(out);
}

__attribute__((noinline)) static bool bu_mul_add_limb(BigUInt& out, const BigUInt& b,
                                                      uint32_t i, uint64_t ai) noexcept {
  uint64_t carry = 0ULL;
  for (uint32_t j = 0u; j < b.len; ++j) {
    uint32_t k = i + j;
    uint64_t prod = ai * static_cast<uint64_t>(b.d[j]) + carry;
    if (k < BIG_MAX_LIMBS) {
      prod += out.d[k];
      out.d[k] = static_cast<uint32_t>(prod);
      carry = prod >> 32u;
    } else if (prod != 0ULL) {
      return false;
    }
  }
  if (carry != 0ULL) {
    uint32_t k = i + b.len;
    if (k >= BIG_MAX_LIMBS) return false;
    out.d[k] = static_cast<uint32_t>(carry);
  }
  return true;
}

__attribute__((noinline)) static bool bu_mul_loop(const BigUInt& a, const BigUInt& b,
                                                  BigUInt& out) noexcept {
  for (uint32_t i = 0u; i < a.len; ++i) {
    if (!bu_mul_add_limb(out, b, i, a.d[i])) return false;
  }
  return true;
}

__attribute__((noinline)) static bool bu_mul(const BigUInt& a, const BigUInt& b,
                                             BigUInt& out) noexcept {
  if (a.is_zero() || b.is_zero()) {
    out.set_zero();
    return true;
  }
  uint32_t n = a.len + b.len;
  if (n > BIG_MAX_LIMBS + 1u) return false;
  uint32_t lim = (n < BIG_MAX_LIMBS) ? n : BIG_MAX_LIMBS;
  bu_zero_limbs(out, lim);
  if (!bu_mul_loop(a, b, out)) return false;
  out.len = lim;
  bu_trim(out);
  return true;
}

__attribute__((noinline)) static bool bu_shl1_or(BigUInt& r, uint32_t bit) noexcept {
  uint32_t carry = bit;
  for (uint32_t i = 0u; i < r.len; ++i) {
    uint32_t next_c = r.d[i] >> 31u;
    r.d[i] = (r.d[i] << 1u) | carry;
    carry = next_c;
  }
  if (carry != 0u) {
    if (r.len >= BIG_MAX_LIMBS) return false;
    r.d[r.len++] = carry;
  }
  return true;
}

struct DivCtx {
  const BigUInt* a;
  const BigUInt* b;
  BigUInt* q;
  BigUInt* r;
};

__attribute__((noinline)) static bool bu_divmod_bit(DivCtx& ctx, uint32_t bit) noexcept {
  uint32_t a_bit = (ctx.a->d[bit >> 5u] >> (bit & 31u)) & 1u;
  if (!bu_shl1_or(*ctx.r, a_bit)) return false;
  if (bu_cmp(*ctx.r, *ctx.b) >= 0) {
    bu_sub(*ctx.r, *ctx.b, *ctx.r);
    ctx.q->d[bit >> 5u] |= (1u << (bit & 31u));
  }
  return true;
}

__attribute__((noinline)) static bool bu_divmod(const BigUInt& a, const BigUInt& b,
                                                BigUInt& q, BigUInt& r) noexcept {
  if (b.is_zero()) return false;
  q.set_zero();
  r.set_zero();
  if (a.is_zero()) return true;
  bu_zero_limbs(q, a.len);
  DivCtx ctx{&a, &b, &q, &r};
  uint32_t bits = a.len * 32u;
  for (uint32_t bi = bits; bi > 0u; --bi) {
    if (!bu_divmod_bit(ctx, bi - 1u)) return false;
  }
  q.len = a.len;
  bu_trim(q);
  bu_trim(r);
  return true;
}

__attribute__((noinline)) static void bu_gcd(const BigUInt& a0, const BigUInt& b0,
                                             BigUInt& out) noexcept {
  BigUInt a, b, q, r;
  bu_copy(a, a0);
  bu_copy(b, b0);
  while (!b.is_zero()) {
    if (!bu_divmod(a, b, q, r)) {
      bu_set_u64(out, 1ULL);
      return;
    }
    bu_copy(a, b);
    bu_copy(b, r);
  }
  bu_copy(out, a);
}

struct Rat {
  int64_t num;
  uint64_t den;  // den > 0: small num/den; den == 0: big pool index in num
};

__attribute__((noinline)) static void rat_set(Rat& dst, int64_t n, uint64_t d) noexcept {
  dst.num = n;
  dst.den = d;
}

__attribute__((noinline)) static void rat_copy(Rat& dst, const Rat& src) noexcept {
  dst.num = src.num;
  dst.den = src.den;
}

__attribute__((noinline)) static bool rat_is_zero_r(const Rat& r) noexcept {
  return r.den != 0ULL && r.num == 0LL;
}

struct BigRatHdr {
  uint32_t num_off;
  uint32_t den_off;
  uint16_t num_len;
  uint16_t den_len;
  uint8_t num_neg;
  uint8_t pad[3];
};

struct Solver {
  MemView mem;
  uint32_t heap_cur;
  uint32_t heap_end;
  bool oom;

  uint32_t n_vars;
  uint32_t n_hyps;
  uint32_t total_vars;
  uint32_t out_cert_off;
  uint32_t out_max_cert;
  uint32_t in_prob_off;
  uint32_t in_plen_w;
  bool in_has_strict;

  BigRatHdr* big_hdrs;
  uint32_t* big_limbs;
  uint32_t big_cap;
  uint32_t big_count;
  uint32_t limb_cap;
  uint32_t limb_count;

  uint8_t* has_lo;
  uint8_t* has_hi;
  int8_t* lo_val;
  int8_t* hi_val;
  uint32_t* row_basic;
  uint8_t* row_dead;
  uint32_t* col_var;
  Rat* val;
  Rat* tab;  // dense n_hyps x n_vars

  // Non-reentrant scratch slots keeping every member helper <= 4 Wasm params (0 param spills).
  // Group A: Rat arithmetic scratch (never re-entered).
  BigUInt tmp_an, tmp_ad, tmp_bn, tmp_bd, tmp_xq, tmp_yq;
  BigUInt tmp_t1, tmp_t2, tmp_den, tmp_res;
  uint64_t sm_den_out;
  bool tmp_aneg, tmp_bneg, tmp_rneg;
  bool sm_n1, sm_n2;

  // Group B: Pivot / step scratch (disjoint from Group A).
  uint32_t piv_b, piv_v;
  Rat piv_inv_a, piv_neg_inv_a, piv_target, piv_theta, piv_alpha;
  bool step_need_dec;
  int8_t step_target_k;

  // Group C: Farkas certificate scratch (disjoint from Group A).
  Rat* fk_mu;
  BigUInt fk_lcm, fk_gcd;
  bool fk_all_i64;
  uint32_t fk_max_ul;
  uint32_t fk_mode1_w;

  __attribute__((noinline)) void* alloc_bytes(uint32_t sz, uint32_t align) noexcept {
    uint32_t p = (heap_cur + (align - 1u)) & ~(align - 1u);
    if (p < heap_cur || sz > heap_end - p) {
      oom = true;
      return nullptr;
    }
    heap_cur = p + sz;
    return mem.base + p;
  }

  __attribute__((noinline)) int rat_sign(const Rat& r) const noexcept {
    if (r.den != 0ULL) return (r.num > 0LL) ? 1 : ((r.num < 0LL) ? -1 : 0);
    const BigRatHdr& h = big_hdrs[static_cast<uint32_t>(static_cast<uint64_t>(r.num))];
    return (h.num_len == 0u) ? 0 : (h.num_neg ? -1 : 1);
  }

  __attribute__((noinline)) void copy_limbs_out(uint32_t off, uint32_t len,
                                                BigUInt& dst) const noexcept {
    dst.len = len;
    for (uint32_t i = 0u; i < len; ++i) dst.d[i] = big_limbs[off + i];
  }

  __attribute__((noinline)) bool rat_unpack_big(uint32_t idx, BigUInt& num,
                                                BigUInt& den) const noexcept {
    const BigRatHdr& h = big_hdrs[idx];
    copy_limbs_out(h.num_off, h.num_len, num);
    copy_limbs_out(h.den_off, h.den_len, den);
    return h.num_neg != 0u;
  }

  __attribute__((noinline)) bool rat_unpack(const Rat& r, BigUInt& num,
                                            BigUInt& den) const noexcept {
    if (r.den != 0ULL) {
      bu_set_u64(num, abs_i64(r.num));
      bu_set_u64(den, r.den);
      return r.num < 0LL;
    }
    return rat_unpack_big(static_cast<uint32_t>(static_cast<uint64_t>(r.num)), num, den);
  }

  __attribute__((noinline)) bool rat_reduce_pair(BigUInt& num, BigUInt& den) noexcept {
    if (den.is_one()) return true;
    BigUInt g, nq, dq, rem;
    bu_gcd(num, den, g);
    if (g.is_one()) return true;
    if (!bu_divmod(num, g, nq, rem) || !bu_divmod(den, g, dq, rem)) {
      oom = true;
      return false;
    }
    bu_copy(num, nq);
    bu_copy(den, dq);
    return true;
  }

  __attribute__((noinline)) uint32_t push_big_limbs(const BigUInt& x) noexcept {
    uint32_t off = limb_count;
    for (uint32_t i = 0u; i < x.len; ++i) big_limbs[limb_count++] = x.d[i];
    return off;
  }

  __attribute__((noinline)) void rat_pack_big(const BigUInt& num, const BigUInt& den,
                                              Rat& out) noexcept {
    if (big_count >= big_cap || limb_count + num.len + den.len > limb_cap) {
      oom = true;
      rat_set(out, 0LL, 1ULL);
      return;
    }
    uint32_t idx = big_count++;
    uint32_t noff = push_big_limbs(num);
    uint32_t doff = push_big_limbs(den);
    BigRatHdr& h = big_hdrs[idx];
    h.num_off = noff;
    h.num_len = static_cast<uint16_t>(num.len);
    h.num_neg = tmp_rneg ? 1u : 0u;
    h.den_off = doff;
    h.den_len = static_cast<uint16_t>(den.len);
    rat_set(out, static_cast<int64_t>(static_cast<uint64_t>(idx)), 0ULL);
  }

  __attribute__((noinline)) bool rat_pack_try_small(const BigUInt& num, const BigUInt& den,
                                                    Rat& out) const noexcept {
    uint64_t sn = 0ULL, sd = 0ULL;
    if (!bu_fits_small(num, sn) || !bu_fits_small(den, sd)) return false;
    int64_t signed_n = tmp_rneg ? -static_cast<int64_t>(sn) : static_cast<int64_t>(sn);
    rat_set(out, signed_n, sd);
    return true;
  }

  // Uses `tmp_rneg` as sign bit.
  __attribute__((noinline)) void rat_pack(BigUInt& num, BigUInt& den, Rat& out) noexcept {
    bu_trim(num);
    bu_trim(den);
    if (num.is_zero()) {
      rat_set(out, 0LL, 1ULL);
      return;
    }
    if (den.is_zero() || !rat_reduce_pair(num, den)) {
      oom = true;
      rat_set(out, 0LL, 1ULL);
      return;
    }
    if (!rat_pack_try_small(num, den, out)) rat_pack_big(num, den, out);
  }

  __attribute__((noinline)) void rat_neg_big(uint32_t idx, Rat& out) noexcept {
    const BigRatHdr& src = big_hdrs[idx];
    if (src.num_len == 0u) {
      rat_set(out, 0LL, 1ULL);
      return;
    }
    if (big_count >= big_cap) {
      oom = true;
      rat_set(out, 0LL, 1ULL);
      return;
    }
    uint32_t nidx = big_count++;
    BigRatHdr& dst = big_hdrs[nidx];
    dst.num_off = src.num_off;
    dst.den_off = src.den_off;
    dst.num_len = src.num_len;
    dst.den_len = src.den_len;
    dst.num_neg = src.num_neg ? 0u : 1u;
    rat_set(out, static_cast<int64_t>(static_cast<uint64_t>(nidx)), 0ULL);
  }

  __attribute__((noinline)) void rat_neg(const Rat& r, Rat& out) noexcept {
    if (r.den != 0ULL) {
      rat_set(out, -r.num, r.den);
      return;
    }
    rat_neg_big(static_cast<uint32_t>(static_cast<uint64_t>(r.num)), out);
  }

  __attribute__((noinline)) void rat_inv(const Rat& r, Rat& out) noexcept {
    if (r.den != 0ULL) {
      uint64_t mag = abs_i64(r.num);
      if (mag == 0ULL) {
        oom = true;
        rat_set(out, 0LL, 1ULL);
        return;
      }
      int64_t nn = (r.num < 0LL) ? -static_cast<int64_t>(r.den) : static_cast<int64_t>(r.den);
      rat_set(out, nn, mag);
      return;
    }
    tmp_rneg = rat_unpack(r, tmp_an, tmp_ad);
    rat_pack(tmp_ad, tmp_an, out);
  }

  __attribute__((noinline)) bool bu_signed_add_tmp() noexcept {
    if (tmp_aneg == tmp_bneg) {
      tmp_rneg = tmp_aneg;
      return bu_add(tmp_t1, tmp_t2, tmp_res);
    }
    int c = bu_cmp(tmp_t1, tmp_t2);
    if (c == 0) {
      tmp_res.set_zero();
      tmp_rneg = false;
      return true;
    }
    if (c > 0) {
      bu_sub(tmp_t1, tmp_t2, tmp_res);
      tmp_rneg = tmp_aneg;
    } else {
      bu_sub(tmp_t2, tmp_t1, tmp_res);
      tmp_rneg = tmp_bneg;
    }
    return true;
  }

  __attribute__((noinline)) bool rat_cross_div_tmp(const BigUInt& x,
                                                   const BigUInt& y) noexcept {
    BigUInt g, rem;
    bu_gcd(x, y, g);
    return bu_divmod(x, g, tmp_xq, rem) && bu_divmod(y, g, tmp_yq, rem);
  }

  __attribute__((noinline)) bool rat_add_big_terms() noexcept {
    return rat_cross_div_tmp(tmp_ad, tmp_bd) &&
           bu_mul(tmp_an, tmp_yq, tmp_t1) &&
           bu_mul(tmp_bn, tmp_xq, tmp_t2) &&
           bu_mul(tmp_xq, tmp_bd, tmp_den);
  }

  __attribute__((noinline)) void rat_add_big(const Rat& a, const Rat& b, Rat& out) noexcept {
    tmp_aneg = rat_unpack(a, tmp_an, tmp_ad);
    tmp_bneg = rat_unpack(b, tmp_bn, tmp_bd);
    if (!rat_add_big_terms() || !bu_signed_add_tmp()) {
      oom = true;
      rat_set(out, 0LL, 1ULL);
      return;
    }
    rat_pack(tmp_res, tmp_den, out);
  }

  __attribute__((noinline)) bool rat_add_small_finish(uint64_t t1, uint64_t t2,
                                                      Rat& out) const noexcept {
    uint64_t sm = 0ULL;
    bool sneg = false;
    if (sm_n1 == sm_n2) {
      sm = t1 + t2;
      sneg = sm_n1;
    } else if (t1 >= t2) {
      sm = t1 - t2;
      sneg = sm_n1;
    } else {
      sm = t2 - t1;
      sneg = sm_n2;
    }
    if (sm > SMALL_LIM) return false;
    if (sm == 0ULL) {
      rat_set(out, 0LL, 1ULL);
      return true;
    }
    uint64_t g2 = gcd_u64(sm, sm_den_out);
    sm /= g2;
    uint64_t d2 = sm_den_out / g2;
    rat_set(out, sneg ? -static_cast<int64_t>(sm) : static_cast<int64_t>(sm), d2);
    return true;
  }

  __attribute__((noinline)) bool rat_add_small(const Rat& a, const Rat& b, Rat& out) noexcept {
    uint64_t g = gcd_u64(a.den, b.den);
    uint64_t ad = a.den / g, bd = b.den / g;
    uint64_t den_out = 0ULL, t1 = 0ULL, t2 = 0ULL;
    if (!mul_u64_fits_small(ad, b.den, den_out) ||
        !mul_u64_fits_small(abs_i64(a.num), bd, t1) ||
        !mul_u64_fits_small(abs_i64(b.num), ad, t2)) {
      return false;
    }
    sm_den_out = den_out;
    sm_n1 = (a.num < 0LL);
    sm_n2 = (b.num < 0LL);
    return rat_add_small_finish(t1, t2, out);
  }

  __attribute__((noinline)) void rat_add(const Rat& a, const Rat& b, Rat& out) noexcept {
    if (rat_is_zero_r(a)) {
      rat_copy(out, b);
      return;
    }
    if (rat_is_zero_r(b)) {
      rat_copy(out, a);
      return;
    }
    if (a.den != 0ULL && b.den != 0ULL && rat_add_small(a, b, out)) return;
    rat_add_big(a, b, out);
  }

  __attribute__((noinline)) bool rat_mul_big_terms() noexcept {
    if (!rat_cross_div_tmp(tmp_an, tmp_bd)) return false;
    bu_copy(tmp_t1, tmp_xq);
    bu_copy(tmp_t2, tmp_yq);
    if (!rat_cross_div_tmp(tmp_bn, tmp_ad)) return false;
    return bu_mul(tmp_t1, tmp_xq, tmp_res) && bu_mul(tmp_yq, tmp_t2, tmp_den);
  }

  __attribute__((noinline)) void rat_mul_big(const Rat& a, const Rat& b, Rat& out) noexcept {
    tmp_aneg = rat_unpack(a, tmp_an, tmp_ad);
    tmp_bneg = rat_unpack(b, tmp_bn, tmp_bd);
    if (!rat_mul_big_terms()) {
      oom = true;
      rat_set(out, 0LL, 1ULL);
      return;
    }
    tmp_rneg = (tmp_aneg != tmp_bneg);
    rat_pack(tmp_res, tmp_den, out);
  }

  __attribute__((noinline)) bool rat_mul_small(const Rat& a, const Rat& b,
                                               Rat& out) const noexcept {
    uint64_t am = abs_i64(a.num), bm = abs_i64(b.num);
    uint64_t g1 = gcd_u64(am, b.den), g2 = gcd_u64(bm, a.den);
    uint64_t no = 0ULL, do_ = 0ULL;
    if (!mul_u64_fits_small(am / g1, bm / g2, no) ||
        !mul_u64_fits_small(a.den / g2, b.den / g1, do_)) {
      return false;
    }
    bool neg = ((a.num < 0LL) != (b.num < 0LL));
    rat_set(out, neg ? -static_cast<int64_t>(no) : static_cast<int64_t>(no), do_);
    return true;
  }

  __attribute__((noinline)) void rat_mul(const Rat& a, const Rat& b, Rat& out) noexcept {
    if (rat_is_zero_r(a) || rat_is_zero_r(b)) {
      rat_set(out, 0LL, 1ULL);
      return;
    }
    if (a.den != 0ULL && b.den != 0ULL && rat_mul_small(a, b, out)) return;
    rat_mul_big(a, b, out);
  }

  __attribute__((noinline)) void rat_fma(Rat& acc, const Rat& a, const Rat& b) noexcept {
    Rat prod;
    rat_mul(a, b, prod);
    if (oom) return;
    Rat sum;
    rat_add(acc, prod, sum);
    rat_copy(acc, sum);
  }

  __attribute__((noinline)) int rat_cmp_small_int(const Rat& r, int8_t k) const noexcept {
    if (k == 0) return rat_sign(r);
    if (r.den != 0ULL) {
      if (r.num >= 0LL) return 1;
      uint64_t mag = abs_i64(r.num);
      return (mag == r.den) ? 0 : ((mag < r.den) ? 1 : -1);
    }
    BigUInt num, den;
    bool neg = rat_unpack(r, num, den);
    if (!neg || num.is_zero()) return 1;
    int c = bu_cmp(num, den);
    return (c == 0) ? 0 : ((c < 0) ? 1 : -1);
  }

  __attribute__((noinline)) void pivot_elim_loop(Rat* dst, const Rat* src,
                                                 uint32_t col) noexcept {
    for (uint32_t k = 0u; k < n_vars; ++k) {
      if (k == col || rat_is_zero_r(src[k])) continue;
      rat_fma(dst[k], piv_alpha, src[k]);
      if (oom) return;
    }
  }

  __attribute__((noinline)) void pivot_elim_row(uint32_t r2, uint32_t r_idx,
                                                uint32_t col) noexcept {
    Rat* dst = tab + r2 * n_vars;
    const Rat* src = tab + r_idx * n_vars;
    rat_copy(piv_alpha, dst[col]);
    if (rat_is_zero_r(piv_alpha)) return;
    rat_fma(val[row_basic[r2]], piv_alpha, piv_theta);
    rat_mul(piv_alpha, src[col], dst[col]);
    if (oom) return;
    pivot_elim_loop(dst, src, col);
  }

  __attribute__((noinline)) void pivot_scale_row(Rat* prow, uint32_t col) noexcept {
    for (uint32_t k = 0u; k < n_vars; ++k) {
      if (k == col || rat_is_zero_r(prow[k])) continue;
      Rat tmp;
      rat_mul(prow[k], piv_neg_inv_a, tmp);
      rat_copy(prow[k], tmp);
      if (oom) return;
    }
  }

  __attribute__((noinline)) void pivot_compute_theta(int8_t target_k) noexcept {
    rat_set(piv_target, static_cast<int64_t>(target_k), 1ULL);
    Rat neg_vb, diff;
    rat_neg(val[piv_b], neg_vb);
    rat_add(piv_target, neg_vb, diff);
    rat_mul(diff, piv_inv_a, piv_theta);
  }

  __attribute__((noinline)) void pivot_update_row(uint32_t r_idx, uint32_t col) noexcept {
    Rat nv;
    rat_neg(piv_inv_a, piv_neg_inv_a);
    rat_copy(val[piv_b], piv_target);
    rat_add(val[piv_v], piv_theta, nv);
    rat_copy(val[piv_v], nv);
    Rat* prow = tab + r_idx * n_vars;
    rat_copy(prow[col], piv_inv_a);
    pivot_scale_row(prow, col);
  }

  __attribute__((noinline)) void pivot_elim_all(uint32_t r_idx, uint32_t col) noexcept {
    for (uint32_t r2 = 0u; r2 < n_hyps; ++r2) {
      if (r2 != r_idx && row_dead[r2] == 0u) {
        pivot_elim_row(r2, r_idx, col);
        if (oom) return;
      }
    }
  }

  __attribute__((noinline)) void pivot_finish(uint32_t r_idx, uint32_t col) noexcept {
    row_basic[r_idx] = piv_v;
    col_var[col] = piv_b;
    pivot_elim_all(r_idx, col);
    if (!oom && has_lo[piv_v] == 0u && has_hi[piv_v] == 0u) row_dead[r_idx] = 1u;
  }

  __attribute__((noinline)) void pivot(uint32_t r_idx, uint32_t col, int8_t target_k) noexcept {
    piv_b = row_basic[r_idx];
    piv_v = col_var[col];
    rat_inv(tab[r_idx * n_vars + col], piv_inv_a);
    pivot_compute_theta(target_k);
    if (oom) return;
    pivot_update_row(r_idx, col);
    if (oom) return;
    pivot_finish(r_idx, col);
  }

  // Returns -1 on error, 0 if non-negative, 1 if negative.
  __attribute__((noinline)) int scale_weight(const Rat& m, BigUInt& w) const noexcept {
    BigUInt num, den, q, scaled, rem;
    bool neg = rat_unpack(m, num, den);
    if (!bu_divmod(fk_lcm, den, q, rem) || !bu_mul(num, q, scaled) ||
        !bu_divmod(scaled, fk_gcd, w, rem)) {
      return -1;
    }
    return neg ? 1 : 0;
  }

  __attribute__((noinline)) bool farkas_lcm_step(const Rat& m) noexcept {
    if (rat_is_zero_r(m)) return true;
    BigUInt num, den, g, tmp, rem, nlcm;
    rat_unpack(m, num, den);
    if (den.is_one()) return true;
    bu_gcd(fk_lcm, den, g);
    if (!bu_divmod(den, g, tmp, rem) || !bu_mul(fk_lcm, tmp, nlcm)) return false;
    bu_copy(fk_lcm, nlcm);
    return true;
  }

  __attribute__((noinline)) bool farkas_lcm() noexcept {
    bu_set_u64(fk_lcm, 1ULL);
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      if (!farkas_lcm_step(fk_mu[h])) return false;
    }
    return true;
  }

  __attribute__((noinline)) bool farkas_gcd_step(const Rat& m) noexcept {
    BigUInt num, den, q, scaled, rem, ng;
    rat_unpack(m, num, den);
    if (!bu_divmod(fk_lcm, den, q, rem) || !bu_mul(num, q, scaled)) return false;
    if (fk_gcd.is_zero()) {
      bu_copy(fk_gcd, scaled);
    } else {
      bu_gcd(fk_gcd, scaled, ng);
      bu_copy(fk_gcd, ng);
    }
    return true;
  }

  __attribute__((noinline)) bool farkas_common_gcd() noexcept {
    fk_gcd.set_zero();
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      if (rat_is_zero_r(fk_mu[h])) continue;
      if (!farkas_gcd_step(fk_mu[h])) return false;
      if (fk_gcd.is_one()) break;
    }
    if (fk_gcd.is_zero()) bu_set_u64(fk_gcd, 1ULL);
    return true;
  }

  __attribute__((noinline)) bool farkas_write_mode0_one(uint32_t h) const noexcept {
    int64_t w64 = 0LL;
    if (!rat_is_zero_r(fk_mu[h])) {
      BigUInt w;
      int neg = scale_weight(fk_mu[h], w);
      if (neg < 0) return false;
      uint64_t mag = 0ULL;
      bu_fits_small(w, mag);
      w64 = (neg != 0) ? -static_cast<int64_t>(mag) : static_cast<int64_t>(mag);
    }
    mem.wr64(out_cert_off + (2u + h) * 8u, static_cast<uint64_t>(w64));
    return true;
  }

  __attribute__((noinline)) uint32_t farkas_write_mode0(uint32_t total_bytes) const noexcept {
    mem.wr64(out_cert_off, static_cast<uint64_t>(n_hyps) | (1ULL << 32u));
    mem.wr64(out_cert_off + 8u, 0ULL);
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      if (!farkas_write_mode0_one(h)) return 0u;
    }
    return total_bytes;
  }

  __attribute__((noinline)) uint32_t farkas_write_one_bn(uint32_t cur, const BigUInt& w,
                                                         bool neg) const noexcept {
    uint32_t ul = (w.len + 1u) >> 1u;
    mem.wr64(cur, (neg ? 1ULL : 0ULL) | (static_cast<uint64_t>(ul) << 1u));
    cur += 8u;
    for (uint32_t li = 0u; li < ul; ++li) {
      uint64_t lo = (2u * li < w.len) ? w.d[2u * li] : 0ULL;
      uint64_t hi = (2u * li + 1u < w.len) ? w.d[2u * li + 1u] : 0ULL;
      mem.wr64(cur, lo | (hi << 32u));
      cur += 8u;
    }
    return cur;
  }

  __attribute__((noinline)) uint32_t farkas_write_mode1_one(uint32_t cur,
                                                            uint32_t h) const noexcept {
    if (rat_is_zero_r(fk_mu[h])) {
      mem.wr64(cur, 0ULL);
      return cur + 8u;
    }
    BigUInt w;
    int neg = scale_weight(fk_mu[h], w);
    if (neg < 0) return 0u;
    return farkas_write_one_bn(cur, w, neg != 0);
  }

  __attribute__((noinline)) uint32_t farkas_write_mode1(uint32_t total_bytes) const noexcept {
    if (fk_max_ul > 1024u) return 0u;
    mem.wr64(out_cert_off,
             static_cast<uint64_t>(n_hyps) | (static_cast<uint64_t>(fk_max_ul) << 32u));
    mem.wr64(out_cert_off + 8u, 1ULL);
    uint32_t cur = out_cert_off + 16u;
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      cur = farkas_write_mode1_one(cur, h);
      if (cur == 0u) return 0u;
    }
    return total_bytes;
  }

  __attribute__((noinline)) bool farkas_fill_mu_row(const Rat* prow, bool need_dec) noexcept {
    for (uint32_t c = 0u; c < n_vars; ++c) {
      if (rat_is_zero_r(prow[c])) continue;
      uint32_t v = col_var[c];
      if (v < n_vars) return false;
      if (need_dec) rat_neg(prow[c], fk_mu[v - n_vars]);
      else rat_copy(fk_mu[v - n_vars], prow[c]);
      if (oom) return false;
    }
    return true;
  }

  __attribute__((noinline)) bool farkas_build_mu(uint32_t r_idx, bool need_dec) noexcept {
    uint32_t b = row_basic[r_idx];
    if (b < n_vars) return false;
    fk_mu = reinterpret_cast<Rat*>(alloc_bytes(n_hyps * sizeof(Rat), 8u));
    if (!fk_mu) return false;
    for (uint32_t h = 0u; h < n_hyps; ++h) rat_set(fk_mu[h], 0LL, 1ULL);
    rat_set(fk_mu[b - n_vars], need_dec ? 1LL : -1LL, 1ULL);
    return farkas_fill_mu_row(tab + r_idx * n_vars, need_dec);
  }

  __attribute__((noinline)) bool farkas_measure_one(uint32_t h) noexcept {
    if (rat_is_zero_r(fk_mu[h])) {
      fk_mode1_w += 1u;
      return true;
    }
    BigUInt w;
    if (scale_weight(fk_mu[h], w) < 0) return false;
    uint64_t sv = 0ULL;
    if (!bu_fits_small(w, sv)) fk_all_i64 = false;
    uint32_t ul = (w.len + 1u) >> 1u;
    if (ul > fk_max_ul) fk_max_ul = ul;
    fk_mode1_w += 1u + ul;
    return true;
  }

  __attribute__((noinline)) bool farkas_measure() noexcept {
    fk_all_i64 = true;
    fk_max_ul = 1u;
    fk_mode1_w = 2u;
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      if (!farkas_measure_one(h)) return false;
    }
    return true;
  }

  __attribute__((noinline)) uint32_t farkas_emit_scaled() noexcept {
    if (!farkas_measure()) return 0u;
    uint32_t total_bytes = (fk_all_i64 ? (2u + n_hyps) : fk_mode1_w) * 8u;
    if (total_bytes > out_max_cert || !mem.in_bounds(out_cert_off, total_bytes)) return 0u;
    if (fk_all_i64) return farkas_write_mode0(total_bytes);
    return farkas_write_mode1(total_bytes);
  }

  __attribute__((noinline)) uint32_t emit_farkas_cert(uint32_t r_idx, bool need_dec) noexcept {
    if (!farkas_build_mu(r_idx, need_dec)) return 0u;
    if (!farkas_lcm() || !farkas_common_gcd()) return 0u;
    return farkas_emit_scaled();
  }

  __attribute__((noinline)) void rat_from_i64(int64_t c64, Rat& out) noexcept {
    uint64_t mag = abs_i64(c64);
    if (mag <= SMALL_LIM) {
      rat_set(out, c64, 1ULL);
      return;
    }
    bu_set_u64(tmp_an, mag);
    bu_set_u64(tmp_ad, 1ULL);
    tmp_rneg = (c64 < 0LL);
    rat_pack(tmp_an, tmp_ad, out);
  }

  __attribute__((noinline)) bool parse_hyp_terms(uint32_t p_idx, uint32_t nt,
                                                 Rat* row) noexcept {
    for (uint32_t t = 0u; t < nt; ++t) {
      uint64_t v64 = mem.rd64(in_prob_off + (p_idx + 1u + 2u * t) * 8u);
      int64_t c64 = static_cast<int64_t>(mem.rd64(in_prob_off + (p_idx + 2u + 2u * t) * 8u));
      if (v64 >= static_cast<uint64_t>(n_vars)) return false;
      if (c64 == 0LL) continue;
      uint32_t vi = static_cast<uint32_t>(v64);
      Rat cr, sum;
      rat_from_i64(c64, cr);
      rat_add(row[vi], cr, sum);
      rat_copy(row[vi], sum);
      if (oom) return false;
    }
    return true;
  }

  __attribute__((noinline)) void set_hyp_bounds(uint32_t h, uint32_t kind) noexcept {
    uint32_t sv = n_vars + h;
    row_basic[h] = sv;
    row_dead[h] = 0u;
    has_hi[sv] = 1u;
    hi_val[sv] = (kind == 1u) ? -1 : 0;
    if (kind == 1u) in_has_strict = true;
    if (kind == 2u) {
      has_lo[sv] = 1u;
      lo_val[sv] = 0;
    }
  }

  __attribute__((noinline)) bool parse_hyps() noexcept {
    uint32_t p_idx = 2u;
    in_has_strict = false;
    for (uint32_t h = 0u; h < n_hyps; ++h) {
      if (p_idx >= in_plen_w) return false;
      uint64_t hw = mem.rd64(in_prob_off + p_idx * 8u);
      uint32_t kind = static_cast<uint32_t>(hw & 0xFFULL);
      uint32_t nt = static_cast<uint32_t>((hw >> 8u) & 0xFFFFFFULL);
      if (kind > 2u || 1u + 2u * nt > in_plen_w - p_idx) return false;
      set_hyp_bounds(h, kind);
      if (!parse_hyp_terms(p_idx, nt, tab + h * n_vars)) return false;
      p_idx += 1u + 2u * nt;
    }
    return (p_idx == in_plen_w && in_has_strict);
  }

  __attribute__((noinline)) bool parse_header_dims() noexcept {
    uint64_t h0 = mem.rd64(in_prob_off), h1 = mem.rd64(in_prob_off + 8u);
    if (static_cast<uint32_t>(h0) != LFK_MAGIC) return false;
    uint64_t nv64 = h0 >> 32u, nh64 = h1 & 0xFFFFFFFFULL, tt64 = h1 >> 32u;
    if (nv64 == 0ULL || nh64 == 0ULL || nv64 > 2048ULL || nh64 > 2048ULL) return false;
    if (static_cast<uint64_t>(in_plen_w) != 2ULL + nh64 + 2ULL * tt64) return false;
    n_vars = static_cast<uint32_t>(nv64);
    n_hyps = static_cast<uint32_t>(nh64);
    total_vars = n_vars + n_hyps;
    return true;
  }

  __attribute__((noinline)) bool parse_header(uint32_t in_off, uint32_t cert_off,
                                              uint32_t max_cert) noexcept {
    if (!mem.in_bounds(in_off, 8u)) return false;
    uint64_t plen64 = mem.rd64(in_off);
    if (plen64 < 16ULL || (plen64 & 7ULL) != 0ULL || plen64 > 0x10000000ULL) return false;
    in_prob_off = in_off + 8u;
    uint32_t prob_len = static_cast<uint32_t>(plen64);
    if (!mem.in_bounds(in_prob_off, prob_len) || !mem.in_bounds(cert_off, max_cert)) return false;
    out_cert_off = cert_off;
    out_max_cert = max_cert;
    in_plen_w = prob_len >> 3u;
    return parse_header_dims();
  }

  __attribute__((noinline)) bool alloc_bounds(uint32_t cert_off, uint32_t max_cert) noexcept {
    uint32_t hstart = (cert_off + max_cert + 7u) & ~7u;
    if (hstart >= mem.cap) return false;
    heap_cur = hstart;
    heap_end = mem.cap;
    oom = false;
    has_lo = reinterpret_cast<uint8_t*>(alloc_bytes(total_vars, 4u));
    has_hi = reinterpret_cast<uint8_t*>(alloc_bytes(total_vars, 4u));
    lo_val = reinterpret_cast<int8_t*>(alloc_bytes(total_vars, 4u));
    hi_val = reinterpret_cast<int8_t*>(alloc_bytes(total_vars, 4u));
    return !oom;
  }

  __attribute__((noinline)) bool alloc_tableau() noexcept {
    row_basic = reinterpret_cast<uint32_t*>(alloc_bytes(n_hyps * 4u, 4u));
    row_dead = reinterpret_cast<uint8_t*>(alloc_bytes(n_hyps, 4u));
    col_var = reinterpret_cast<uint32_t*>(alloc_bytes(n_vars * 4u, 4u));
    val = reinterpret_cast<Rat*>(alloc_bytes(total_vars * sizeof(Rat), 8u));
    tab = reinterpret_cast<Rat*>(alloc_bytes(n_hyps * n_vars * sizeof(Rat), 8u));
    return !oom;
  }

  __attribute__((noinline)) bool alloc_big_pool() noexcept {
    uint32_t rem = (heap_end > heap_cur + n_hyps * 24u) ? (heap_end - heap_cur - n_hyps * 24u) : 0u;
    big_cap = rem / 64u;
    if (big_cap < 16u) big_cap = 16u;
    if (big_cap > 262144u) big_cap = 262144u;
    limb_cap = big_cap * 10u;
    big_count = 0u;
    limb_count = 0u;
    big_hdrs = reinterpret_cast<BigRatHdr*>(alloc_bytes(big_cap * sizeof(BigRatHdr), 8u));
    big_limbs = reinterpret_cast<uint32_t*>(alloc_bytes(limb_cap * 4u, 4u));
    return !oom;
  }

  __attribute__((noinline)) void init_bounds() noexcept {
    for (uint32_t v = 0u; v < total_vars; ++v) {
      has_lo[v] = 0u;
      has_hi[v] = 0u;
      lo_val[v] = 0;
      hi_val[v] = 0;
      rat_set(val[v], 0LL, 1ULL);
    }
  }

  __attribute__((noinline)) void init_tableau() noexcept {
    for (uint32_t c = 0u; c < n_vars; ++c) col_var[c] = c;
    for (uint32_t i = 0u; i < n_hyps * n_vars; ++i) rat_set(tab[i], 0LL, 1ULL);
  }

  __attribute__((noinline)) bool check_hi_viol(uint32_t b, int8_t& target_k) const noexcept {
    if (has_hi[b] != 0u && rat_cmp_small_int(val[b], hi_val[b]) > 0) {
      target_k = hi_val[b];
      return true;
    }
    return false;
  }

  __attribute__((noinline)) bool check_lo_viol(uint32_t b, int8_t& target_k) const noexcept {
    if (has_lo[b] != 0u && rat_cmp_small_int(val[b], lo_val[b]) < 0) {
      target_k = lo_val[b];
      return true;
    }
    return false;
  }

  __attribute__((noinline)) uint32_t find_violated_row() noexcept {
    uint32_t best_r = n_hyps, best_b = 0xFFFFFFFFu;
    for (uint32_t r = 0u; r < n_hyps; ++r) {
      if (row_dead[r] != 0u) continue;
      uint32_t b = row_basic[r];
      if (b >= best_b) continue;
      int8_t tk = 0;
      if (check_hi_viol(b, tk)) {
        best_r = r;
        best_b = b;
        step_need_dec = true;
        step_target_k = tk;
      } else if (check_lo_viol(b, tk)) {
        best_r = r;
        best_b = b;
        step_need_dec = false;
        step_target_k = tk;
      }
    }
    return best_r;
  }

  __attribute__((noinline)) uint64_t score_free_coeff(const Rat& r) const noexcept {
    if (r.den == 0ULL) return 0xFFFFFFFFFFFFFFFEULL;
    uint64_t am = abs_i64(r.num);
    if (am == 1ULL && r.den == 1ULL) return 0ULL;
    if (am == 1ULL) return r.den;
    if (am < 0x10000000ULL && r.den < 0x10000000ULL) return am * 65536ULL + r.den;
    return 0xFFFFFFFFFFFFFFFDULL;
  }

  __attribute__((noinline)) uint32_t find_pivot_free(const Rat* prow) const noexcept {
    uint32_t best_c = n_vars, best_v = 0xFFFFFFFFu;
    uint64_t best_sc = 0xFFFFFFFFFFFFFFFFULL;
    for (uint32_t c = 0u; c < n_vars; ++c) {
      uint32_t v = col_var[c];
      if (v >= n_vars || rat_is_zero_r(prow[c])) continue;
      uint64_t sc = score_free_coeff(prow[c]);
      if (best_c == n_vars || sc < best_sc || (sc == best_sc && v < best_v)) {
        best_c = c;
        best_v = v;
        best_sc = sc;
      }
    }
    return best_c;
  }

  __attribute__((noinline)) bool slack_can_move(uint32_t v, bool want_inc) const noexcept {
    if (want_inc) return has_hi[v] == 0u || rat_cmp_small_int(val[v], hi_val[v]) < 0;
    return has_lo[v] == 0u || rat_cmp_small_int(val[v], lo_val[v]) > 0;
  }

  __attribute__((noinline)) uint32_t find_pivot_slack(const Rat* prow,
                                                      bool need_dec) const noexcept {
    uint32_t best_c = n_vars, best_v = 0xFFFFFFFFu;
    for (uint32_t c = 0u; c < n_vars; ++c) {
      uint32_t v = col_var[c];
      if (v < n_vars || v >= best_v) continue;
      int sgn = rat_sign(prow[c]);
      if (sgn == 0) continue;
      bool want_inc = need_dec ? (sgn < 0) : (sgn > 0);
      if (slack_can_move(v, want_inc)) {
        best_c = c;
        best_v = v;
      }
    }
    return best_c;
  }

  __attribute__((noinline)) bool setup_solver(uint32_t in_off, uint32_t cert_off,
                                              uint32_t max_cert) noexcept {
    if (!parse_header(in_off, cert_off, max_cert)) return false;
    if (!alloc_bounds(cert_off, max_cert) || !alloc_tableau() || !alloc_big_pool()) return false;
    init_bounds();
    init_tableau();
    return parse_hyps();
  }

  // Returns 0xFFFFFFFFu to continue iterating, 0u for SAT/OOM, or >0 cert byte length for UNSAT.
  __attribute__((noinline)) uint32_t solve_step() noexcept {
    uint32_t r = find_violated_row();
    if (r == n_hyps) return 0u;
    const Rat* prow = tab + r * n_vars;
    uint32_t col = find_pivot_free(prow);
    if (col == n_vars) col = find_pivot_slack(prow, step_need_dec);
    if (col == n_vars) return emit_farkas_cert(r, step_need_dec);
    pivot(r, col, step_target_k);
    return oom ? 0u : 0xFFFFFFFFu;
  }

  __attribute__((noinline)) uint32_t solve(uint32_t in_off, uint32_t cert_off,
                                           uint32_t max_cert) noexcept {
    if (!setup_solver(in_off, cert_off, max_cert)) return 0u;
    for (uint32_t iter = 0u; iter < MAX_PIVOTS; ++iter) {
      uint32_t st = solve_step();
      if (st != 0xFFFFFFFFu) return st;
    }
    return 0u;
  }
};

static inline uint32_t simplex_solve_core(MemView mem, uint32_t in_off, uint32_t cert_off,
                                          uint32_t max_cert) noexcept {
  Solver s{};
  s.mem = mem;
  return s.solve(in_off, cert_off, max_cert);
}

}  // namespace lfk_simplex

#pragma clang diagnostic pop
