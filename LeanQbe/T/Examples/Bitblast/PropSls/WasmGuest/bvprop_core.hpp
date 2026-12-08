// Freestanding acyclic C++20 Bitwuzla-style Propagation-Based Local Search (`Prop`)
// over raw `BVP1` bytecode, emitting candidate `BVM1` bitvector models.
// Compiled into 0-WASI wasm32-unknown-unknown (Paradigm C: 0 solver WP LOC!).
#pragma once

#include <stddef.h>
#include <stdint.h>

#include "wasm_span.hpp"

namespace bvprop {

inline constexpr uint32_t kBvpMagic = 0x31505642u;  // "BVP1" LE
inline constexpr uint32_t kBvpVer = 1u;
inline constexpr uint32_t kBvmMagic = 0x314D5642u;  // "BVM1" LE
inline constexpr uint32_t kBvmVer = 1u;

inline constexpr uint32_t kOpVar = 0u;
inline constexpr uint32_t kOpConst = 1u;
inline constexpr uint32_t kOpExtract = 2u;
inline constexpr uint32_t kOpAnd = 3u;
inline constexpr uint32_t kOpOr = 4u;
inline constexpr uint32_t kOpXor = 5u;
inline constexpr uint32_t kOpAdd = 6u;
inline constexpr uint32_t kOpMul = 7u;
inline constexpr uint32_t kOpUdiv = 8u;
inline constexpr uint32_t kOpUmod = 9u;
inline constexpr uint32_t kOpNot = 10u;
inline constexpr uint32_t kOpRotL = 11u;
inline constexpr uint32_t kOpRotR = 12u;
inline constexpr uint32_t kOpAshrC = 13u;
inline constexpr uint32_t kOpReverse = 14u;
inline constexpr uint32_t kOpClz = 15u;
inline constexpr uint32_t kOpCpop = 16u;
inline constexpr uint32_t kOpAppend = 17u;
inline constexpr uint32_t kOpReplicate = 18u;
inline constexpr uint32_t kOpShl = 19u;
inline constexpr uint32_t kOpUshr = 20u;
inline constexpr uint32_t kOpAshr = 21u;
inline constexpr uint32_t kOpEq = 22u;
inline constexpr uint32_t kOpUlt = 23u;
inline constexpr uint32_t kOpGetLsbD = 24u;
inline constexpr uint32_t kOpBConst = 25u;
inline constexpr uint32_t kOpBNot = 26u;
inline constexpr uint32_t kOpGateAnd = 27u;
inline constexpr uint32_t kOpGateXor = 28u;
inline constexpr uint32_t kOpGateBeq = 29u;
inline constexpr uint32_t kOpGateOr = 30u;
inline constexpr uint32_t kOpIte = 31u;

inline constexpr uint32_t kMaxPropSteps = 4096u;
inline constexpr uint32_t kRestartInterval = 192u;
inline constexpr uint32_t kMaxConj = 256u;

inline uint64_t mask_w(uint32_t w) noexcept {
  if (w == 0u) return 0ULL;
  if (w >= 64u) return 0xFFFFFFFFFFFFFFFFULL;
  return (1ULL << w) - 1ULL;
}

inline uint32_t ctz64(uint64_t x) noexcept {
  if (x == 0ULL) return 64u;
  uint32_t c = 0u;
  while ((x & 1ULL) == 0ULL) {
    x >>= 1;
    c += 1u;
  }
  return c;
}

inline uint32_t clz_w(uint64_t x, uint32_t w) noexcept {
  if (w == 0u) return 0u;
  uint64_t m = mask_w(w);
  x &= m;
  uint32_t c = 0u;
  uint32_t bit = w;
  while (bit > 0u) {
    bit -= 1u;
    if (((x >> bit) & 1ULL) != 0ULL) break;
    c += 1u;
  }
  return c;
}

inline uint32_t cpop_w(uint64_t x, uint32_t w) noexcept {
  x &= mask_w(w);
  uint32_t c = 0u;
  while (x != 0ULL) {
    x &= (x - 1ULL);
    c += 1u;
  }
  return c;
}

inline uint64_t rev_w(uint64_t x, uint32_t w) noexcept {
  uint64_t r = 0ULL;
  for (uint32_t i = 0u; i < w; ++i) {
    if (((x >> i) & 1ULL) != 0ULL) {
      r |= (1ULL << (w - 1u - i));
    }
  }
  return r;
}

inline uint64_t rotl_w(uint64_t x, uint32_t w, uint32_t n) noexcept {
  if (w == 0u) return 0ULL;
  uint64_t m = mask_w(w);
  x &= m;
  uint32_t r = n % w;
  if (r == 0u) return x;
  return ((x << r) | (x >> (w - r))) & m;
}

inline uint64_t rotr_w(uint64_t x, uint32_t w, uint32_t n) noexcept {
  if (w == 0u) return 0ULL;
  uint64_t m = mask_w(w);
  x &= m;
  uint32_t r = n % w;
  if (r == 0u) return x;
  return ((x >> r) | (x << (w - r))) & m;
}

inline uint64_t ashr_w(uint64_t x, uint32_t w, uint64_t s) noexcept {
  if (w == 0u) return 0ULL;
  uint64_t m = mask_w(w);
  x &= m;
  uint64_t sign = (x >> (w - 1u)) & 1ULL;
  if (s >= static_cast<uint64_t>(w)) {
    return sign ? m : 0ULL;
  }
  uint32_t su = static_cast<uint32_t>(s);
  uint64_t res = x >> su;
  if (sign && su > 0u) {
    res |= (m << (w - su)) & m;
  }
  return res;
}

// 6-step Newton-Raphson multiplicative inverse mod 2^64 for odd `a`.
inline uint64_t mod_inv64(uint64_t a) noexcept {
  uint64_t inv = 1ULL;
  for (uint32_t i = 0u; i < 6u; ++i) {
    inv = inv * (2ULL - a * inv);
  }
  return inv;
}

struct Rng {
  uint64_t s;
  inline uint64_t next() noexcept {
    uint64_t x = s;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    s = x;
    return x * 0x2545F4914F6CDD1DULL;
  }
  inline uint64_t pick_w(uint32_t w, uint64_t k0, uint64_t k1) noexcept {
    uint64_t m = mask_w(w);
    uint64_t r = next() & m;
    return (r & ~k0) | (k1 & m);
  }
};

inline uint64_t rand_upto(Rng& rng, uint64_t hi) noexcept {
  return hi == UINT64_MAX ? rng.next() : (hi == 0ULL ? 0ULL : (rng.next() % (hi + 1ULL)));
}

// Concrete bottom-up evaluation of all nodes `0 .. n_nodes - 1` (`w <= 64`).
inline bool eval_all(Span<const uint32_t> prog, uint32_t n_vars,
                     uint32_t n_cwords, uint32_t n_nodes,
                     Span<const uint64_t> var_vals,
                     Span<uint64_t> vals) noexcept {
  const uint32_t cw_off = 8u + 2u * n_vars;
  const uint32_t nd_off = cw_off + n_cwords;
  for (uint32_t i = 0u; i < n_nodes; ++i) {
    const uint32_t base = nd_off + 5u * i;
    const uint32_t op = prog[base];
    const uint32_t w = prog[base + 1u];
    const uint32_t a = prog[base + 2u];
    const uint32_t b = prog[base + 3u];
    const uint32_t c = prog[base + 4u];
    if (op < kOpEq && w > 64u) return false;
    uint64_t res = 0ULL;
    const uint64_t m = mask_w(w);
    if (op == kOpVar) {
      res = var_vals[a] & m;
    } else if (op == kOpConst) {
      const uint32_t nw = (w + 31u) / 32u;
      uint64_t v = 0ULL;
      if (nw >= 1u) v |= static_cast<uint64_t>(prog[cw_off + a]);
      if (nw >= 2u) v |= static_cast<uint64_t>(prog[cw_off + a + 1u]) << 32;
      res = v & m;
    } else if (op == kOpExtract) {
      const uint64_t vb = vals[b];
      if (a >= 64u) res = 0ULL;
      else res = (vb >> a) & m;
    } else if (op == kOpAnd) {
      res = (vals[a] & vals[b]) & m;
    } else if (op == kOpOr) {
      res = (vals[a] | vals[b]) & m;
    } else if (op == kOpXor) {
      res = (vals[a] ^ vals[b]) & m;
    } else if (op == kOpAdd) {
      res = (vals[a] + vals[b]) & m;
    } else if (op == kOpMul) {
      res = (vals[a] * vals[b]) & m;
    } else if (op == kOpUdiv) {
      const uint64_t vb = vals[b] & m;
      res = (vb == 0ULL) ? 0ULL : ((vals[a] & m) / vb);
    } else if (op == kOpUmod) {
      const uint64_t vb = vals[b] & m;
      res = (vb == 0ULL) ? (vals[a] & m) : ((vals[a] & m) % vb);
    } else if (op == kOpNot) {
      res = (~vals[a]) & m;
    } else if (op == kOpRotL) {
      res = rotl_w(vals[a], w, b);
    } else if (op == kOpRotR) {
      res = rotr_w(vals[a], w, b);
    } else if (op == kOpAshrC) {
      res = ashr_w(vals[a], w, static_cast<uint64_t>(b));
    } else if (op == kOpReverse) {
      res = rev_w(vals[a], w);
    } else if (op == kOpClz) {
      res = static_cast<uint64_t>(clz_w(vals[a], w)) & m;
    } else if (op == kOpCpop) {
      res = static_cast<uint64_t>(cpop_w(vals[a], w)) & m;
    } else if (op == kOpAppend) {
      const uint32_t rw = prog[nd_off + 5u * b + 1u];
      const uint64_t hi = vals[a];
      const uint64_t lo = vals[b];
      const uint64_t shifted = (rw >= 64u) ? 0ULL : (hi << rw);
      res = (shifted | lo) & m;
    } else if (op == kOpReplicate) {
      const uint32_t aw = prog[nd_off + 5u * a + 1u];
      uint64_t acc = 0ULL;
      if (aw > 0u) {
        const uint64_t chunk = vals[a] & mask_w(aw);
        for (uint32_t k = 0u; k < b && k * aw < w; ++k) {
          acc |= chunk << (k * aw);
        }
      }
      res = acc & m;
    } else if (op == kOpShl) {
      const uint64_t s = vals[b];
      res = (s >= static_cast<uint64_t>(w)) ? 0ULL : ((vals[a] << s) & m);
    } else if (op == kOpUshr) {
      const uint64_t s = vals[b];
      res = (s >= static_cast<uint64_t>(w)) ? 0ULL : ((vals[a] >> s) & m);
    } else if (op == kOpAshr) {
      res = ashr_w(vals[a], w, vals[b]);
    } else if (op == kOpEq) {
      res = (vals[a] == vals[b]) ? 1ULL : 0ULL;
    } else if (op == kOpUlt) {
      res = (vals[a] < vals[b]) ? 1ULL : 0ULL;
    } else if (op == kOpGetLsbD) {
      const uint32_t aw = prog[nd_off + 5u * a + 1u];
      res = (b < aw) ? ((vals[a] >> b) & 1ULL) : 0ULL;
    } else if (op == kOpBConst) {
      res = static_cast<uint64_t>(a & 1u);
    } else if (op == kOpBNot) {
      res = vals[a] ^ 1ULL;
    } else if (op == kOpGateAnd) {
      res = vals[a] & vals[b];
    } else if (op == kOpGateXor) {
      res = vals[a] ^ vals[b];
    } else if (op == kOpGateBeq) {
      res = (vals[a] == vals[b]) ? 1ULL : 0ULL;
    } else if (op == kOpGateOr) {
      res = vals[a] | vals[b];
    } else if (op == kOpIte) {
      res = (vals[a] != 0ULL) ? vals[b] : vals[c];
    } else {
      return false;
    }
    vals[i] = res;
  }
  return true;
}

// Forward KnownBits (k0, k1) domain analysis for guiding initial seeds & SLS moves.
inline void compute_known_bits(Span<const uint32_t> prog, uint32_t n_vars,
                               uint32_t n_cwords, uint32_t n_nodes,
                               Span<uint64_t> k0, Span<uint64_t> k1) noexcept {
  const uint32_t cw_off = 8u + 2u * n_vars;
  const uint32_t nd_off = cw_off + n_cwords;
  for (uint32_t i = 0u; i < n_nodes; ++i) {
    const uint32_t base = nd_off + 5u * i;
    const uint32_t op = prog[base];
    const uint32_t w = prog[base + 1u];
    const uint32_t a = prog[base + 2u];
    const uint32_t b = prog[base + 3u];
    const uint64_t m = mask_w(w);
    uint64_t z = 0ULL;
    uint64_t o = 0ULL;
    if (op == kOpConst) {
      const uint32_t nw = (w + 31u) / 32u;
      uint64_t v = 0ULL;
      if (nw >= 1u) v |= static_cast<uint64_t>(prog[cw_off + a]);
      if (nw >= 2u) v |= static_cast<uint64_t>(prog[cw_off + a + 1u]) << 32;
      v &= m;
      z = (~v) & m;
      o = v;
    } else if (op == kOpNot) {
      z = k1[a] & m;
      o = k0[a] & m;
    } else if (op == kOpAnd) {
      z = (k0[a] | k0[b]) & m;
      o = (k1[a] & k1[b]) & m;
    } else if (op == kOpOr) {
      z = (k0[a] & k0[b]) & m;
      o = (k1[a] | k1[b]) & m;
    } else if (op == kOpXor) {
      z = ((k0[a] & k0[b]) | (k1[a] & k1[b])) & m;
      o = ((k0[a] & k1[b]) | (k1[a] & k0[b])) & m;
    } else if (op == kOpAdd) {
      const uint64_t min_a = k1[a] & m;
      const uint64_t min_b = k1[b] & m;
      const uint64_t max_a = (~k0[a]) & m;
      const uint64_t max_b = (~k0[b]) & m;
      const uint64_t c_min = (min_a ^ min_b) ^ ((min_a + min_b) & m);
      const uint64_t c_max = (max_a ^ max_b) ^ ((max_a + max_b) & m);
      const uint64_t ck0 = (~c_max) & m;
      const uint64_t ck1 = c_min & m;
      const uint64_t x0 = ((k0[a] & k0[b]) | (k1[a] & k1[b])) & m;
      const uint64_t x1 = ((k0[a] & k1[b]) | (k1[a] & k0[b])) & m;
      z = ((x0 & ck0) | (x1 & ck1)) & m;
      o = ((x0 & ck1) | (x1 & ck0)) & m;
    } else if (op == kOpExtract) {
      const uint32_t bw = prog[nd_off + 5u * b + 1u];
      if (a >= bw) {
        z = m;
      } else {
        uint64_t bz = (a < 64u) ? (k0[b] >> a) : 0ULL;
        uint64_t bo = (a < 64u) ? (k1[b] >> a) : 0ULL;
        const uint32_t avail = bw - a;
        if (avail < w) {
          bz |= (~mask_w(avail)) & m;
        }
        z = bz & m;
        o = bo & m;
      }
    } else if (op == kOpAppend) {
      const uint32_t rw = prog[nd_off + 5u * b + 1u];
      const uint64_t hz = (rw < 64u) ? (k0[a] << rw) : 0ULL;
      const uint64_t ho = (rw < 64u) ? (k1[a] << rw) : 0ULL;
      z = (hz | k0[b]) & m;
      o = (ho | k1[b]) & m;
    }
    k0[i] = z;
    k1[i] = o;
  }
}

// Compute inverse target for `a` in `a * b_val == target (mod 2^w)` if invertible.
inline bool mul_invert_one(uint64_t b_val, uint64_t target, uint32_t w,
                           Rng& rng, uint64_t& out_a) noexcept {
  const uint64_t m = mask_w(w);
  b_val &= m;
  target &= m;
  if (target == 0ULL) {
    if (b_val == 0ULL) {
      out_a = rng.next() & m;
      return true;
    }
    const uint32_t kb = ctz64(b_val);
    if (kb == 0u) {
      out_a = 0ULL;
    } else if (kb >= w) {
      out_a = rng.next() & m;
    } else {
      out_a = (rng.next() << (w - kb)) & m;
    }
    return true;
  }
  if (b_val == 0ULL) return false;
  const uint32_t kb = ctz64(b_val);
  const uint32_t kt = ctz64(target);
  if (kb > kt) return false;
  const uint64_t b_odd = b_val >> kb;
  const uint64_t t_sh = target >> kb;
  const uint64_t inv = mod_inv64(b_odd);
  const uint64_t lo_mask = (kb == 0u) ? m : (m >> kb);
  const uint64_t lo = (t_sh * inv) & lo_mask;
  const uint64_t hi = (kb == 0u || kb >= w) ? 0ULL : ((rng.next() << (w - kb)) & m);
  out_a = (lo | hi) & m;
  return true;
}

// Consistent-value fallback for `b` in `a * b == target` when neither operand is invertible.
inline uint64_t mul_consistent_val(uint64_t target, uint32_t w, Rng& rng) noexcept {
  const uint64_t m = mask_w(w);
  if (target == 0ULL) return 0ULL;
  const uint32_t kt = ctz64(target);
  const uint32_t max_k = (kt < w) ? kt : (w - 1u);
  const uint32_t k = (max_k == 0u) ? 0u : static_cast<uint32_t>(rng.next() % (max_k + 1u));
  const uint64_t odd = (rng.next() | 1ULL);
  return (odd << k) & m;
}

// Write verified-format `BVM1` candidate model to `out_off`. Returns byte length or 0.
inline uint32_t write_bvm1(MemView mem, Span<const uint32_t> prog,
                           uint32_t n_vars, Span<const uint64_t> var_vals,
                           uint32_t out_off, uint32_t out_max) noexcept {
  uint32_t tot_words = 0u;
  for (uint32_t k = 0u; k < n_vars; ++k) {
    const uint32_t vw = prog[8u + 2u * k + 1u];
    const uint32_t nw = (vw + 31u) / 32u;
    if (nw > 2u || tot_words > 0x10000000u - nw) return 0u;
    tot_words += nw;
  }
  const uint32_t total_words = 4u + tot_words;
  const uint32_t total_bytes = total_words * 4u;
  if (total_bytes > out_max) return 0u;
  auto out = mem.mut_span<uint32_t>(out_off, total_words);
  if (out.empty()) return 0u;
  out[0] = kBvmMagic;
  out[1] = kBvmVer;
  out[2] = n_vars;
  out[3] = tot_words;
  uint32_t pos = 4u;
  for (uint32_t k = 0u; k < n_vars; ++k) {
    const uint32_t vw = prog[8u + 2u * k + 1u];
    const uint32_t nw = (vw + 31u) / 32u;
    const uint64_t v = var_vals[k] & mask_w(vw);
    if (nw >= 1u) {
      out[pos] = static_cast<uint32_t>(v & 0xFFFFFFFFULL);
      pos += 1u;
    }
    if (nw >= 2u) {
      out[pos] = static_cast<uint32_t>(v >> 32);
      pos += 1u;
    }
  }
  return total_bytes;
}

// Main Paradigm-C Bitwuzla `Prop` SLS entrypoint.
// Input `BVP1` at `in_off`, writes `BVM1` model at `out_off` (up to `out_max` bytes).
// Returns `BVM1` byte length (> 0) if a SAT model is found, else `0`.
inline uint32_t bvprop_solve_core(MemView mem, uint32_t in_off,
                                  uint32_t out_off, uint32_t out_max) noexcept {
  if (in_off < 16384u || (in_off & 3u) != 0u || (out_off & 3u) != 0u) return 0u;
  auto hdr = mem.span<uint32_t>(in_off, 8u);
  if (hdr.empty()) return 0u;
  if (hdr[0] != kBvpMagic || hdr[1] != kBvpVer) return 0u;
  const uint32_t n_vars = hdr[2];
  const uint32_t n_nodes = hdr[3];
  const uint32_t n_cwords = hdr[4];
  const uint32_t root = hdr[5];
  if (n_nodes == 0u || root >= n_nodes || n_nodes > 65536u || n_vars > 16384u) {
    return 0u;
  }
  const uint64_t tot_w64 = 8ULL + 2ULL * n_vars + n_cwords + 5ULL * n_nodes;
  if (tot_w64 > 0x0FFFFFFFULL) return 0u;
  const uint32_t tot_w = static_cast<uint32_t>(tot_w64);
  auto prog = mem.span<uint32_t>(in_off, tot_w);
  if (prog.empty()) return 0u;

  const uint32_t cw_off = 8u + 2u * n_vars;
  const uint32_t nd_off = cw_off + n_cwords;

  // Quick structural & width <= 64 check.
  for (uint32_t k = 0u; k < n_vars; ++k) {
    if (prog[8u + 2u * k + 1u] > 64u) return 0u;
  }
  for (uint32_t i = 0u; i < n_nodes; ++i) {
    const uint32_t op = prog[nd_off + 5u * i];
    const uint32_t w = prog[nd_off + 5u * i + 1u];
    if (op >= 32u || (op < kOpEq && w > 64u)) return 0u;
  }

  // Carve scratch arrays after [out_off .. out_off + out_max).
  uint32_t scratch = (out_off + out_max + 7u) & ~7u;
  const uint32_t n_vars_alloc = (n_vars == 0u) ? 1u : n_vars;
  auto var_vals = mem.mut_span<uint64_t>(scratch, n_vars_alloc);
  scratch += n_vars_alloc * 8u;
  auto vals = mem.mut_span<uint64_t>(scratch, n_nodes);
  scratch += n_nodes * 8u;
  auto k0 = mem.mut_span<uint64_t>(scratch, n_nodes);
  scratch += n_nodes * 8u;
  auto k1 = mem.mut_span<uint64_t>(scratch, n_nodes);
  scratch += n_nodes * 8u;
  auto conj = mem.mut_span<uint32_t>(scratch, kMaxConj);
  scratch += kMaxConj * 4u;
  auto is_const_nd = mem.mut_span<uint8_t>(scratch, n_nodes);
  if (var_vals.empty() || vals.empty() || k0.empty() || k1.empty() ||
      conj.empty() || is_const_nd.empty()) {
    return 0u;
  }

  compute_known_bits(prog, n_vars, n_cwords, n_nodes, k0, k1);
  for (uint32_t i = 0u; i < n_nodes; ++i) {
    const uint32_t op = prog[nd_off + 5u * i];
    const uint32_t w = prog[nd_off + 5u * i + 1u];
    const uint64_t m = mask_w(w);
    if (op == kOpConst || op == kOpBConst) {
      is_const_nd[i] = 1u;
    } else if (op < kOpEq && (((k0[i] | k1[i]) & m) == m)) {
      is_const_nd[i] = 1u;
    } else {
      is_const_nd[i] = 0u;
    }
  }

  // Flatten top-level GATE_AND conjuncts iteratively via `conj`.
  uint32_t n_conj = 0u;
  {
    Array<uint32_t, 256u> stk{};
    uint32_t sp = 0u;
    stk[sp++] = root;
    while (sp > 0u) {
      const uint32_t u = stk[--sp];
      const uint32_t op = prog[nd_off + 5u * u];
      if (op == kOpGateAnd && sp + 2u <= 256u && n_conj + sp + 2u <= kMaxConj) {
        stk[sp++] = prog[nd_off + 5u * u + 3u];
        stk[sp++] = prog[nd_off + 5u * u + 2u];
      } else if (n_conj < kMaxConj) {
        conj[n_conj++] = u;
      }
    }
  }
  if (n_conj == 0u) {
    conj[0] = root;
    n_conj = 1u;
  }

  Rng rng{0x9E3779B97F4A7C15ULL ^ (static_cast<uint64_t>(n_nodes) << 17) ^
          static_cast<uint64_t>(n_vars)};

  // Quick corner-case seeds before SLS loop: 0, 1, all-1, random.
  for (uint32_t seed_mode = 0u; seed_mode < 4u; ++seed_mode) {
    for (uint32_t k = 0u; k < n_vars; ++k) {
      const uint32_t vw = prog[8u + 2u * k + 1u];
      const uint64_t m = mask_w(vw);
      if (seed_mode == 0u) var_vals[k] = 0ULL;
      else if (seed_mode == 1u) var_vals[k] = 1ULL & m;
      else if (seed_mode == 2u) var_vals[k] = m;
      else var_vals[k] = rng.next() & m;
    }
    if (!eval_all(prog, n_vars, n_cwords, n_nodes, var_vals.as_const(), vals)) {
      return 0u;
    }
    if (vals[root] != 0ULL) {
      return write_bvm1(mem, prog, n_vars, var_vals.as_const(), out_off, out_max);
    }
  }

  // Main Bitwuzla Prop target-propagation local search loop.
  for (uint32_t step = 0u; step < kMaxPropSteps; ++step) {
    if (step > 0u && (step % kRestartInterval) == 0u) {
      for (uint32_t k = 0u; k < n_vars; ++k) {
        const uint32_t vw = prog[8u + 2u * k + 1u];
        var_vals[k] = rng.next() & mask_w(vw);
      }
      if (!eval_all(prog, n_vars, n_cwords, n_nodes, var_vals.as_const(), vals)) {
        return 0u;
      }
      if (vals[root] != 0ULL) {
        return write_bvm1(mem, prog, n_vars, var_vals.as_const(), out_off, out_max);
      }
    }

    // Pick a random falsified top-level conjunct (Bitwuzla root selection).
    uint32_t cur = root;
    uint32_t n_unsat = 0u;
    for (uint32_t j = 0u; j < n_conj; ++j) {
      if (vals[conj[j]] == 0ULL) {
        n_unsat += 1u;
        if ((rng.next() % n_unsat) == 0u) {
          cur = conj[j];
        }
      }
    }
    uint64_t target = 1ULL;

    // Top-down propagation from `cur` to a primary input (`kOpVar`).
    for (uint32_t depth = 0u; depth < n_nodes + 2u; ++depth) {
      const uint32_t base = nd_off + 5u * cur;
      const uint32_t op = prog[base];
      const uint32_t w = prog[base + 1u];
      const uint32_t a = prog[base + 2u];
      const uint32_t b = prog[base + 3u];
      const uint32_t c = prog[base + 4u];
      const uint64_t m = mask_w(w);

      if (op == kOpVar) {
        var_vals[a] = target & m;
        break;
      }
      if (op == kOpConst || op == kOpBConst) {
        // Dead-end constant; randomize one variable to escape.
        if (n_vars > 0u) {
          const uint32_t rv = static_cast<uint32_t>(rng.next() % n_vars);
          const uint32_t vw = prog[8u + 2u * rv + 1u];
          var_vals[rv] = rng.next() & mask_w(vw);
        }
        break;
      }

      // Helper lambdas for picking non-const child.
      const bool a_const = (a < n_nodes) && (is_const_nd[a] != 0u);
      const bool b_const = (b < n_nodes) && (is_const_nd[b] != 0u);
      const bool pick_a_pref = (!a_const && b_const) ? true :
                               (a_const && !b_const) ? false :
                               ((rng.next() & 1ULL) == 0ULL);

      if (op == kOpBNot) {
        cur = a;
        target ^= 1ULL;
      } else if (op == kOpGateAnd) {
        if (target == 1ULL) {
          if (vals[a] == 0ULL && vals[b] == 0ULL) {
            cur = pick_a_pref ? a : b;
          } else {
            cur = (vals[a] == 0ULL) ? a : b;
          }
          target = 1ULL;
        } else {
          cur = pick_a_pref ? a : b;
          target = 0ULL;
        }
      } else if (op == kOpGateOr) {
        if (target == 0ULL) {
          if (vals[a] != 0ULL && vals[b] != 0ULL) {
            cur = pick_a_pref ? a : b;
          } else {
            cur = (vals[a] != 0ULL) ? a : b;
          }
          target = 0ULL;
        } else {
          cur = pick_a_pref ? a : b;
          target = 1ULL;
        }
      } else if (op == kOpGateXor) {
        if (pick_a_pref) {
          cur = a;
          target = target ^ vals[b];
        } else {
          cur = b;
          target = target ^ vals[a];
        }
      } else if (op == kOpGateBeq) {
        if (pick_a_pref) {
          cur = a;
          target = (target != 0ULL) ? vals[b] : (vals[b] ^ 1ULL);
        } else {
          cur = b;
          target = (target != 0ULL) ? vals[a] : (vals[a] ^ 1ULL);
        }
      } else if (op == kOpIte) {
        const bool cond = (vals[a] != 0ULL);
        const uint32_t act = cond ? b : c;
        const uint32_t inact = cond ? c : b;
        if (vals[inact] == target && (rng.next() & 3ULL) != 0ULL) {
          cur = a;
          target = cond ? 0ULL : 1ULL;
        } else if ((rng.next() & 7ULL) == 0ULL) {
          cur = a;
          target = cond ? 0ULL : 1ULL;
        } else {
          cur = act;
        }
      } else if (op == kOpEq) {
        const uint32_t aw = prog[nd_off + 5u * a + 1u];
        const uint64_t am = mask_w(aw);
        if (target != 0ULL) {
          if (pick_a_pref) {
            cur = a;
            target = vals[b] & am;
          } else {
            cur = b;
            target = vals[a] & am;
          }
        } else {
          uint64_t alt = rng.next() & am;
          if (pick_a_pref) {
            if (alt == vals[b]) alt ^= (aw > 0u ? (1ULL << (rng.next() % aw)) : 0ULL);
            cur = a;
            target = alt & am;
          } else {
            if (alt == vals[a]) alt ^= (aw > 0u ? (1ULL << (rng.next() % aw)) : 0ULL);
            cur = b;
            target = alt & am;
          }
        }
      } else if (op == kOpUlt) {
        const uint32_t aw = prog[nd_off + 5u * a + 1u];
        const uint64_t am = mask_w(aw);
        const uint64_t va = vals[a] & am;
        const uint64_t vb = vals[b] & am;
        if (target != 0ULL) {
          const bool a_inv = !a_const && (vb > 0ULL);
          const bool b_inv = !b_const && (va < am);
          if (a_inv && (!b_inv || (rng.next() & 1ULL) == 0ULL)) {
            cur = a;
            target = (rng.next() & 1ULL) ? (vb - 1ULL) : (rng.next() % vb);
          } else if (b_inv) {
            cur = b;
            const uint64_t span = am - va;
            target = va + 1ULL + ((rng.next() & 1ULL) ? 0ULL : (rng.next() % span));
          } else if (!b_const) {
            cur = b;
            target = (am > 0ULL) ? ((rng.next() % am) + 1ULL) : 0ULL;
          } else {
            cur = a;
            target = 0ULL;
          }
        } else {
          // a >= b
          if (pick_a_pref) {
            cur = a;
            const uint64_t span = am - vb;
            target = vb + rand_upto(rng, span);
          } else {
            cur = b;
            target = rand_upto(rng, va);
          }
        }
      } else if (op == kOpGetLsbD) {
        const uint32_t aw = prog[nd_off + 5u * a + 1u];
        cur = a;
        if (b < aw) {
          const uint64_t bit = 1ULL << b;
          target = (target != 0ULL) ? (vals[a] | bit) : (vals[a] & ~bit);
        } else {
          target = vals[a];
        }
      } else if (op == kOpNot) {
        cur = a;
        target = (~target) & m;
      } else if (op == kOpAdd) {
        if (pick_a_pref) {
          cur = a;
          target = (target - vals[b]) & m;
        } else {
          cur = b;
          target = (target - vals[a]) & m;
        }
      } else if (op == kOpXor) {
        if (pick_a_pref) {
          cur = a;
          target = (target ^ vals[b]) & m;
        } else {
          cur = b;
          target = (target ^ vals[a]) & m;
        }
      } else if (op == kOpMul) {
        uint64_t cand_a = 0ULL;
        uint64_t cand_b = 0ULL;
        const bool a_inv = !a_const && mul_invert_one(vals[b], target, w, rng, cand_a);
        const bool b_inv = !b_const && mul_invert_one(vals[a], target, w, rng, cand_b);
        if (a_inv && (!b_inv || (rng.next() & 1ULL) == 0ULL)) {
          cur = a;
          target = cand_a;
        } else if (b_inv) {
          cur = b;
          target = cand_b;
        } else if (pick_a_pref) {
          cur = a;
          target = mul_consistent_val(target, w, rng);
        } else {
          cur = b;
          target = mul_consistent_val(target, w, rng);
        }
      } else if (op == kOpAnd) {
        const bool a_inv = !a_const && ((target & ~vals[b]) & m) == 0ULL;
        const bool b_inv = !b_const && ((target & ~vals[a]) & m) == 0ULL;
        if (a_inv && (!b_inv || (rng.next() & 1ULL) == 0ULL)) {
          cur = a;
          target = (target | (rng.next() & ~vals[b])) & m;
        } else if (b_inv) {
          cur = b;
          target = (target | (rng.next() & ~vals[a])) & m;
        } else if (pick_a_pref) {
          cur = a;
          target = (vals[a] | target) & m;
        } else {
          cur = b;
          target = (vals[b] | target) & m;
        }
      } else if (op == kOpOr) {
        const bool a_inv = !a_const && ((vals[b] & ~target) & m) == 0ULL;
        const bool b_inv = !b_const && ((vals[a] & ~target) & m) == 0ULL;
        if (a_inv && (!b_inv || (rng.next() & 1ULL) == 0ULL)) {
          cur = a;
          target = (target & (~vals[b] | rng.next())) & m;
        } else if (b_inv) {
          cur = b;
          target = (target & (~vals[a] | rng.next())) & m;
        } else if (pick_a_pref) {
          cur = a;
          target = (vals[a] & target) & m;
        } else {
          cur = b;
          target = (vals[b] & target) & m;
        }
      } else if (op == kOpUdiv) {
        const uint64_t vb = vals[b] & m;
        const uint64_t va = vals[a] & m;
        const uint64_t t = target & m;
        bool handled = false;
        if (!a_const && vb > 0ULL && (t == 0ULL || t <= m / vb)) {
          const uint64_t base_q = t * vb;
          const uint64_t rem_max = (m - base_q < vb - 1ULL) ? (m - base_q) : (vb - 1ULL);
          cur = a;
          target = base_q + ((rem_max == 0ULL) ? 0ULL : (rng.next() % (rem_max + 1ULL)));
          handled = true;
        } else if (!b_const && t > 0ULL && t <= va) {
          const uint64_t cand_b = va / t;
          if (cand_b > 0ULL && (va / cand_b) == t) {
            cur = b;
            target = cand_b;
            handled = true;
          }
        }
        if (!handled) {
          if (pick_a_pref) {
            cur = a;
            target = (t == 0ULL) ? 0ULL : (t & m);
          } else {
            cur = b;
            target = (t == 0ULL) ? 0ULL : 1ULL;
          }
        }
      } else if (op == kOpUmod) {
        const uint64_t vb = vals[b] & m;
        const uint64_t va = vals[a] & m;
        const uint64_t t = target & m;
        if (!a_const && (vb == 0ULL || t < vb)) {
          cur = a;
          if (vb == 0ULL) {
            target = t;
          } else {
            const uint64_t max_q = (m - t) / vb;
            const uint64_t q = rand_upto(rng, max_q);
            target = t + q * vb;
          }
        } else if (!b_const && va >= t) {
          cur = b;
          target = (va == t) ? 0ULL : (va - t);
        } else {
          cur = pick_a_pref ? a : b;
          target = (cur == a) ? t : ((t < m) ? (t + 1ULL) : 0ULL);
        }
      } else if (op == kOpShl) {
        const uint64_t s = vals[b];
        const uint64_t t = target & m;
        const bool a_inv = !a_const && (s < static_cast<uint64_t>(w)) &&
                           (s == 0ULL || ((t & ((1ULL << s) - 1ULL)) == 0ULL));
        if (a_inv) {
          const uint32_t su = static_cast<uint32_t>(s);
          cur = a;
          const uint64_t hi = (su == 0u) ? 0ULL : ((rng.next() << (w - su)) & m);
          target = ((t >> su) | hi) & m;
        } else if (!b_const) {
          const uint32_t bw = prog[nd_off + 5u * b + 1u];
          const uint64_t bm = mask_w(bw);
          uint64_t found_s = 0ULL;
          bool ok = false;
          for (uint32_t k = 0u; k <= w && k <= bm; ++k) {
            const uint64_t v = (k >= w) ? 0ULL : ((vals[a] << k) & m);
            if (v == t) {
              found_s = static_cast<uint64_t>(k);
              ok = true;
              break;
            }
          }
          cur = b;
          target = ok ? found_s : (rng.next() % (w > 0u ? w : 1u)) & bm;
        } else {
          cur = a;
          target = rng.next() & m;
        }
      } else if (op == kOpUshr) {
        const uint64_t s = vals[b];
        const uint64_t t = target & m;
        const bool a_inv = !a_const && (s < static_cast<uint64_t>(w)) &&
                           (s == 0ULL || ((t >> (w - static_cast<uint32_t>(s))) == 0ULL));
        if (a_inv) {
          const uint32_t su = static_cast<uint32_t>(s);
          cur = a;
          const uint64_t lo = (su == 0u) ? 0ULL : (rng.next() & ((1ULL << su) - 1ULL));
          target = ((t << su) | lo) & m;
        } else if (!b_const) {
          const uint32_t bw = prog[nd_off + 5u * b + 1u];
          const uint64_t bm = mask_w(bw);
          cur = b;
          target = (rng.next() % (w > 0u ? w : 1u)) & bm;
        } else {
          cur = a;
          target = rng.next() & m;
        }
      } else if (op == kOpAshr || op == kOpAshrC) {
        const uint64_t s = (op == kOpAshrC) ? static_cast<uint64_t>(b) : vals[b];
        const uint64_t t = target & m;
        if (!a_const && s < static_cast<uint64_t>(w)) {
          const uint32_t su = static_cast<uint32_t>(s);
          cur = a;
          const uint64_t lo = (su == 0u) ? 0ULL : (rng.next() & ((1ULL << su) - 1ULL));
          target = ((t << su) | lo) & m;
        } else if (op == kOpAshr && !b_const) {
          const uint32_t bw = prog[nd_off + 5u * b + 1u];
          cur = b;
          target = 0ULL & mask_w(bw);
        } else {
          cur = a;
          target = t;
        }
      } else if (op == kOpRotL) {
        cur = a;
        target = rotr_w(target, w, b);
      } else if (op == kOpRotR) {
        cur = a;
        target = rotl_w(target, w, b);
      } else if (op == kOpReverse) {
        cur = a;
        target = rev_w(target, w);
      } else if (op == kOpExtract) {
        const uint32_t bw = prog[nd_off + 5u * b + 1u];
        const uint64_t bm = mask_w(bw);
        cur = b;
        if (a < bw) {
          const uint64_t clr = (w >= 64u) ? 0ULL : (~(m << a));
          target = ((vals[b] & clr) | ((target & m) << a)) & bm;
        } else {
          target = vals[b] & bm;
        }
      } else if (op == kOpAppend) {
        const uint32_t aw = prog[nd_off + 5u * a + 1u];
        const uint32_t bw = prog[nd_off + 5u * b + 1u];
        const uint64_t t_lo = target & mask_w(bw);
        const uint64_t t_hi = (bw >= 64u) ? 0ULL : ((target >> bw) & mask_w(aw));
        const bool lo_bad = (vals[b] & mask_w(bw)) != t_lo;
        const bool hi_bad = (vals[a] & mask_w(aw)) != t_hi;
        if (lo_bad && (!hi_bad || !pick_a_pref)) {
          cur = b;
          target = t_lo;
        } else {
          cur = a;
          target = t_hi;
        }
      } else if (op == kOpReplicate) {
        const uint32_t aw = prog[nd_off + 5u * a + 1u];
        cur = a;
        target = target & mask_w(aw);
      } else if (op == kOpClz) {
        cur = a;
        const uint64_t t = target & m;
        if (t >= static_cast<uint64_t>(w)) {
          target = 0ULL;
        } else {
          const uint32_t pos = w - 1u - static_cast<uint32_t>(t);
          const uint64_t lo = (pos == 0u) ? 0ULL : (rng.next() & mask_w(pos));
          target = (1ULL << pos) | lo;
        }
      } else if (op == kOpCpop) {
        cur = a;
        const uint32_t want = (target <= static_cast<uint64_t>(w))
                                  ? static_cast<uint32_t>(target)
                                  : w;
        uint64_t v = 0ULL;
        for (uint32_t k = 0u; k < want; ++k) {
          v |= (1ULL << k);
        }
        target = rotl_w(v, w, static_cast<uint32_t>(rng.next()));
      } else {
        break;
      }
    }

    if (!eval_all(prog, n_vars, n_cwords, n_nodes, var_vals.as_const(), vals)) {
      return 0u;
    }
    if (vals[root] != 0ULL) {
      return write_bvm1(mem, prog, n_vars, var_vals.as_const(), out_off, out_max);
    }
  }
  return 0u;
}

}  // namespace bvprop
