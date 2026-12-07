// Freestanding acyclic C++20 VXG2 subsumption-tolerant (k <= 6) GF(2) / XOR
// extractor, Tseitin-chain RREF eliminator, multi-round BCP<->Gauss fixpoint,
// and trail-relative watched-Gauss parity-reason synthesizer.
#pragma once

#include <stddef.h>
#include <stdint.h>

#include "wasm_span.hpp"

#ifdef __wasm__
#define VXG2_INLINE [[gnu::always_inline]] inline
#else
#define VXG2_INLINE inline
#endif

namespace vxg2 {

inline constexpr uint32_t kCnf1Magic = 0x31464E43u;  // "CNF1"
inline constexpr uint32_t kVxg2Magic = 0x32475856u;  // "VXG2"
inline constexpr uint32_t kNone = 0xFFFFFFFFu;
inline constexpr uint32_t kStepBcp = 1u;
inline constexpr uint32_t kStepBaseXor = 2u;
inline constexpr uint32_t kStepXorComb = 3u;
inline constexpr uint32_t kStepGaussReason = 4u;
inline constexpr uint32_t kWordsPerRow = 4u;  // 256 columns + 256 base rows!

VXG2_INLINE uint32_t popcnt32(uint32_t x) noexcept {
  x = x - ((x >> 1) & 0x55555555u);
  x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0Fu;
  return (x * 0x01010101u) >> 24;
}

VXG2_INLINE uint32_t ctz64(uint64_t x) noexcept {
  if (x == 0ULL) return 64u;
  uint32_t n = 0u;
  if ((x & 0xFFFFFFFFULL) == 0ULL) {
    n += 32u;
    x >>= 32;
  }
  if ((x & 0xFFFFULL) == 0ULL) {
    n += 16u;
    x >>= 16;
  }
  if ((x & 0xFFULL) == 0ULL) {
    n += 8u;
    x >>= 8;
  }
  if ((x & 0xFULL) == 0ULL) {
    n += 4u;
    x >>= 4;
  }
  if ((x & 0x3ULL) == 0ULL) {
    n += 2u;
    x >>= 2;
  }
  if ((x & 0x1ULL) == 0ULL) {
    n += 1u;
  }
  return n;
}

VXG2_INLINE uint64_t expected_mask64(uint32_t k, uint32_t rhs) noexcept {
  const bool r = (rhs & 1u) != 0u;
  if (k == 1u) return r ? 0x1ULL : 0x2ULL;
  if (k == 2u) return r ? 0x9ULL : 0x6ULL;
  if (k == 3u) return r ? 0x69ULL : 0x96ULL;
  if (k == 4u) return r ? 0x9669ULL : 0x6996ULL;
  if (k == 5u) return r ? 0x69969669ULL : 0x96696996ULL;
  if (k == 6u) return r ? 0x9669699669969669ULL : 0x6996966996696996ULL;
  return 0ULL;
}

VXG2_INLINE uint32_t mix32(uint32_t x) noexcept {
  x ^= x >> 16;
  x *= 0x7FEB352Du;
  x ^= x >> 15;
  x *= 0x846CA68Bu;
  x ^= x >> 16;
  return x;
}

VXG2_INLINE void sort_u32_small(Span<uint32_t> a, uint32_t n) noexcept {
  for (uint32_t i = 1u; i < n; ++i) {
    const uint32_t key = a[i];
    uint32_t j = i;
    while (j > 0u && a[j - 1u] > key) {
      a[j] = a[j - 1u];
      --j;
    }
    a[j] = key;
  }
}

VXG2_INLINE uint32_t hash_vars(Span<const uint32_t> vs, uint32_t k) noexcept {
  uint32_t h = mix32(k + 0x9E3779B9u);
  for (uint32_t i = 0u; i < k; ++i) {
    h ^= mix32(vs[i] + 0x517CC1B7u * (i + 1u));
    h = (h << 5) | (h >> 27);
  }
  return (h == 0u) ? 1u : h;
}

struct CandGroup {
  uint32_t k;
  Array<uint32_t, 6u> vars;
  uint64_t mask;
  Array<uint32_t, 64u> slot_ci;
};

struct ActiveShortCl {
  uint32_t ci;
  uint32_t ulen;
  Array<uint32_t, 6u> ulits;
};

// Check if active short clause `sc` is a subset of parity clause `C_m(vars)`.
VXG2_INLINE bool short_clause_subsumes_slot(const ActiveShortCl& sc,
                                            Span<const uint32_t> vars,
                                            uint32_t k, uint32_t m) noexcept {
  for (uint32_t j = 0u; j < sc.ulen; ++j) {
    const uint32_t lit = sc.ulits[j];
    const uint32_t v = lit >> 1;
    bool hit = false;
    for (uint32_t t = 0u; t < k; ++t) {
      if (vars[t] == v) {
        if ((lit & 1u) != ((m >> t) & 1u)) return false;
        hit = true;
        break;
      }
    }
    if (!hit) return false;
  }
  return true;
}

inline uint32_t vxg2_solve_core(MemView mem, uint32_t in_off, uint32_t out_off,
                                uint32_t out_max) noexcept {
  if (in_off < 16384u || (in_off & 3u) != 0u || (out_off & 3u) != 0u ||
      out_max < 64u || out_off > mem.bytes() || out_max > mem.bytes() - out_off) {
    return 0u;
  }
  const uint32_t max_in_words = (out_off > in_off) ? ((out_off - in_off) >> 2) : 0u;
  if (max_in_words < 4u) return 0u;
  Span<const uint32_t> hdr = mem.span<uint32_t>(in_off, 4u);
  if (hdr.empty() || hdr[0] != kCnf1Magic) return 0u;
  const uint32_t n_vars = hdr[1];
  const uint32_t n_cls = hdr[2];
  const uint32_t tot_w = hdr[3];
  if (n_vars == 0u || n_vars > 4096u || n_cls == 0u || n_cls > 32768u ||
      tot_w < 4u || tot_w > max_in_words) {
    return 0u;
  }
  Span<const uint32_t> cnf = mem.span<uint32_t>(in_off, tot_w);
  if (cnf.empty()) return 0u;
  const uint32_t out_cap = out_max >> 2;
  Span<uint32_t> out = mem.mut_span<uint32_t>(out_off, out_cap);
  if (out.empty()) return 0u;

  const uint32_t scr_byte_off = (out_off + out_max + 15u) & ~15u;
  if (scr_byte_off >= mem.bytes()) return 0u;
  const uint32_t scr_bytes = mem.bytes() - scr_byte_off;

  uint32_t bcur = scr_byte_off;
  auto carve_bytes = [&](uint32_t nb, uint32_t al) noexcept -> uint32_t {
    const uint32_t aligned = (bcur + (al - 1u)) & ~(al - 1u);
    if (aligned > scr_byte_off + scr_bytes ||
        nb > (scr_byte_off + scr_bytes) - aligned) {
      return kNone;
    }
    bcur = aligned + nb;
    return aligned;
  };
  auto carve_u32 = [&](uint32_t cnt) noexcept -> Span<uint32_t> {
    const uint32_t off = carve_bytes(cnt * 4u, 4u);
    if (off == kNone) return Span<uint32_t>{};
    return mem.mut_span<uint32_t>(off, cnt);
  };
  auto carve_u64 = [&](uint32_t cnt) noexcept -> Span<uint64_t> {
    const uint32_t off = carve_bytes(cnt * 8u, 8u);
    if (off == kNone) return Span<uint64_t>{};
    return mem.mut_span<uint64_t>(off, cnt);
  };

  const uint32_t two_nv = 2u * n_vars;
  Span<uint32_t> cl_offs = carve_u32(n_cls);
  Span<uint32_t> vals = carve_u32(two_nv);
  Span<uint32_t> tvals = carve_u32(two_nv);
  Span<uint32_t> non_xor_deg = carve_u32(n_vars);
  Span<uint32_t> var_to_col = carve_u32(n_vars);
  Span<uint32_t> col_to_var = carve_u32(256u);

  const uint32_t max_groups = 384u;
  const uint32_t ht_sz = 1024u;
  const uint32_t ht_mask = ht_sz - 1u;
  Span<uint32_t> ht_keys = carve_u32(ht_sz);
  Span<uint32_t> ht_idx = carve_u32(ht_sz);
  const uint32_t groups_off =
      carve_bytes(max_groups * static_cast<uint32_t>(sizeof(CandGroup)), 8u);
  const uint32_t max_short = (n_cls < 2048u) ? n_cls : 2048u;
  const uint32_t short_off =
      carve_bytes(max_short * static_cast<uint32_t>(sizeof(ActiveShortCl)), 4u);

  const uint32_t max_mat_rows = 256u;
  Span<uint64_t> mat_cols = carve_u64(max_mat_rows * kWordsPerRow);
  Span<uint64_t> mat_prov = carve_u64(max_mat_rows * kWordsPerRow);
  Span<uint32_t> mat_rhs = carve_u32(max_mat_rows);
  Span<uint32_t> mat_base_id = carve_u32(max_mat_rows);
  Span<uint32_t> emitted_xor_sig = carve_u32(512u);
  if (emitted_xor_sig.empty() || groups_off == kNone || short_off == kNone) {
    return 0u;
  }
  Span<CandGroup> groups = mem.mut_span<CandGroup>(groups_off, max_groups);
  Span<ActiveShortCl> shorts = mem.mut_span<ActiveShortCl>(short_off, max_short);

  // Scan CNF1 clauses
  uint32_t pos = 4u;
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    if (pos >= tot_w) return 0u;
    const uint32_t len = cnf[pos];
    if (len > tot_w - (pos + 1u)) return 0u;
    for (uint32_t j = 0u; j < len; ++j) {
      if (cnf[pos + 1u + j] >= two_nv) return 0u;
    }
    cl_offs[ci] = pos;
    pos += 1u + len;
  }
  if (pos != tot_w) return 0u;

  for (uint32_t l = 0u; l < two_nv; ++l) vals[l] = 0u;
  uint32_t wpos = 4u;
  uint32_t n_steps = 0u;
  uint32_t n_xors = 0u;
  uint32_t n_emitted_sigs = 0u;
  uint32_t flags = 0u;

  auto finish_cert = [&]() noexcept -> uint32_t {
    if (n_steps == 0u && flags == 0u) return 0u;
    out[0] = kVxg2Magic;
    out[1] = flags;
    out[2] = n_steps;
    out[3] = wpos;
    return wpos * 4u;
  };

  // Multi-round inprocessing loop: BCP <-> Subsumption-Tolerant XOR <-> RREF
  // <-> Watched-Gauss 1-level probing!
  for (uint32_t round = 0u; round < 8u; ++round) {
    bool progress = false;

    // Step A: Exhaustive BCP to fixpoint
    bool bcp_changed = true;
    while (bcp_changed) {
      bcp_changed = false;
      for (uint32_t ci = 0u; ci < n_cls; ++ci) {
        const uint32_t off = cl_offs[ci];
        const uint32_t len = cnf[off];
        bool sat = false;
        uint32_t ucnt = 0u;
        uint32_t ulit = kNone;
        for (uint32_t j = 0u; j < len; ++j) {
          const uint32_t l = cnf[off + 1u + j];
          if (vals[l] != 0u) {
            sat = true;
            break;
          }
          if (vals[l ^ 1u] == 0u) {
            if (ulit != l) {
              ulit = l;
              ucnt += 1u;
            }
          }
        }
        if (sat) continue;
        if (ucnt == 0u) {
          if (wpos + 3u > out_cap) return 0u;
          out[wpos++] = kStepBcp;
          out[wpos++] = ci;
          out[wpos++] = kNone;
          n_steps += 1u;
          flags = 1u;
          return finish_cert();
        }
        if (ucnt == 1u && vals[ulit] == 0u) {
          if (wpos + 3u > out_cap) return 0u;
          out[wpos++] = kStepBcp;
          out[wpos++] = ci;
          out[wpos++] = ulit;
          n_steps += 1u;
          if (vals[ulit ^ 1u] != 0u) {
            flags = 1u;
            return finish_cert();
          }
          vals[ulit] = 1u;
          bcp_changed = true;
          progress = true;
        }
      }
    }

    // Step B: Subsumption-Tolerant XOR Extraction for `k in [2..6]`
    for (uint32_t i = 0u; i < ht_sz; ++i) ht_keys[i] = 0u;
    for (uint32_t v = 0u; v < n_vars; ++v) non_xor_deg[v] = 0u;
    uint32_t n_groups = 0u;
    uint32_t n_shorts = 0u;

    for (uint32_t ci = 0u; ci < n_cls; ++ci) {
      const uint32_t off = cl_offs[ci];
      const uint32_t len = cnf[off];
      bool sat = false;
      Array<uint32_t, 8u> ulits{};
      uint32_t ulen = 0u;
      for (uint32_t j = 0u; j < len; ++j) {
        const uint32_t l = cnf[off + 1u + j];
        if (vals[l] != 0u) {
          sat = true;
          break;
        }
        if (vals[l ^ 1u] == 0u) {
          bool dup = false;
          for (uint32_t d = 0u; d < ulen; ++d) {
            if (ulits[d] == l) {
              dup = true;
              break;
            }
            if ((ulits[d] >> 1) == (l >> 1)) {
              sat = true;  // tautology
              break;
            }
          }
          if (sat) break;
          if (!dup) {
            if (ulen < 7u) ulits[ulen] = l;
            ulen += 1u;
          }
        }
      }
      if (sat || ulen < 2u) continue;
      if (ulen > 6u) {
        for (uint32_t j = 0u; j < len; ++j) {
          const uint32_t l = cnf[off + 1u + j];
          if (vals[l] == 0u && vals[l ^ 1u] == 0u) non_xor_deg[l >> 1] += 1u;
        }
        continue;
      }

      // Sort unassigned literals by variable
      for (uint32_t a = 1u; a < ulen; ++a) {
        const uint32_t key = ulits[a];
        uint32_t b = a;
        while (b > 0u && (ulits[b - 1u] >> 1) > (key >> 1)) {
          ulits[b] = ulits[b - 1u];
          --b;
        }
        ulits[b] = key;
      }

      if (n_shorts < max_short) {
        shorts[n_shorts].ci = ci;
        shorts[n_shorts].ulen = ulen;
        for (uint32_t t = 0u; t < ulen; ++t) shorts[n_shorts].ulits[t] = ulits[t];
        n_shorts += 1u;
      }

      Array<uint32_t, 6u> vars{};
      uint32_t midx = 0u;
      for (uint32_t t = 0u; t < ulen; ++t) {
        vars[t] = ulits[t] >> 1;
        if ((ulits[t] & 1u) != 0u) midx |= (1u << t);
      }
      const uint32_t h = hash_vars(Span<const uint32_t>{&vars[0], ulen}, ulen);
      uint32_t slot = h & ht_mask;
      uint32_t gidx = kNone;
      for (uint32_t pr = 0u; pr <= ht_mask; ++pr) {
        const uint32_t kh = ht_keys[slot];
        if (kh == 0u) {
          if (n_groups < max_groups) {
            gidx = n_groups++;
            ht_keys[slot] = h;
            ht_idx[slot] = gidx;
            groups[gidx].k = ulen;
            groups[gidx].mask = 0ULL;
            for (uint32_t t = 0u; t < ulen; ++t) groups[gidx].vars[t] = vars[t];
          }
          break;
        }
        if (kh == h) {
          const uint32_t cand = ht_idx[slot];
          if (groups[cand].k == ulen) {
            bool eq = true;
            for (uint32_t t = 0u; t < ulen; ++t) {
              if (groups[cand].vars[t] != vars[t]) {
                eq = false;
                break;
              }
            }
            if (eq) {
              gidx = cand;
              break;
            }
          }
        }
        slot = (slot + 1u) & ht_mask;
      }
      if (gidx != kNone) {
        const uint64_t bit = 1ULL << midx;
        if ((groups[gidx].mask & bit) == 0ULL) {
          groups[gidx].mask |= bit;
          groups[gidx].slot_ci[midx] = ci;
        }
      }
    }

    // Subsumption-tolerant completion: if a group `g` (`k >= 3`) is missing a
    // few parity slots because vivification/subsumption shortened those clauses,
    // fill missing slots using any subsuming shorter clause `sc`!
    for (uint32_t g = 0u; g < n_groups; ++g) {
      const uint32_t k = groups[g].k;
      if (k < 3u) continue;
      for (uint32_t rhs = 0u; rhs <= 1u; ++rhs) {
        const uint64_t exp_m = expected_mask64(k, rhs);
        if ((groups[g].mask & exp_m) == exp_m) continue;
        const uint64_t missing = exp_m & ~groups[g].mask;
        // Try filling missing parity slots if at least half of parity slots exist
        uint32_t have_cnt = 0u;
        const uint32_t lim = 1u << k;
        for (uint32_t m = 0u; m < lim; ++m) {
          if (((groups[g].mask >> m) & 1ULL) != 0ULL &&
              ((exp_m >> m) & 1ULL) != 0ULL) {
            have_cnt += 1u;
          }
        }
        if (have_cnt * 2u < (1u << (k - 1u))) continue;
        for (uint32_t m = 0u; m < lim; ++m) {
          if (((missing >> m) & 1ULL) == 0ULL) continue;
          for (uint32_t si = 0u; si < n_shorts; ++si) {
            if (shorts[si].ulen < k &&
                short_clause_subsumes_slot(
                    shorts[si], Span<const uint32_t>{&groups[g].vars[0], k}, k,
                    m)) {
              groups[g].mask |= (1ULL << m);
              groups[g].slot_ci[m] = shorts[si].ci;
              break;
            }
          }
        }
      }
    }

    // Collect verified base XOR equations for this round & count non-XOR degrees
    uint32_t n_mat = 0u;
    for (uint32_t v = 0u; v < n_vars; ++v) var_to_col[v] = kNone;

    // Order variables: Tseitin internal XOR helpers (`non_xor_deg == 0`) first!
    for (uint32_t g = 0u; g < n_groups; ++g) {
      const uint32_t k = groups[g].k;
      const uint64_t m0 = expected_mask64(k, 0u);
      const uint64_t m1 = expected_mask64(k, 1u);
      if ((groups[g].mask & m0) != m0 && (groups[g].mask & m1) != m1) {
        for (uint32_t t = 0u; t < k; ++t) non_xor_deg[groups[g].vars[t]] += 1u;
      }
    }

    uint32_t n_cols = 0u;
    // Pass 1: pure Tseitin internal XOR variables (`non_xor_deg == 0`)
    // Pass 2: interface CNF+XOR variables (`non_xor_deg > 0`)
    for (uint32_t pass = 0u; pass < 2u; ++pass) {
      for (uint32_t g = 0u; g < n_groups; ++g) {
        const uint32_t k = groups[g].k;
        const uint64_t m0 = expected_mask64(k, 0u);
        const uint64_t m1 = expected_mask64(k, 1u);
        if ((groups[g].mask & m0) != m0 && (groups[g].mask & m1) != m1) continue;
        for (uint32_t t = 0u; t < k; ++t) {
          const uint32_t v = groups[g].vars[t];
          const bool is_internal = (non_xor_deg[v] == 0u);
          if ((pass == 0u) == is_internal && var_to_col[v] == kNone &&
              n_cols < 256u) {
            var_to_col[v] = n_cols;
            col_to_var[n_cols] = v;
            n_cols += 1u;
          }
        }
      }
    }

    // Emit new `STEP_BASE_XOR` rows and load matrix `mat_cols` / `mat_prov`
    for (uint32_t g = 0u; g < n_groups && n_mat < max_mat_rows; ++g) {
      const uint32_t k = groups[g].k;
      for (uint32_t rhs = 0u; rhs <= 1u; ++rhs) {
        const uint64_t exp_m = expected_mask64(k, rhs);
        if ((groups[g].mask & exp_m) != exp_m) continue;
        bool all_mapped = true;
        for (uint32_t t = 0u; t < k; ++t) {
          if (var_to_col[groups[g].vars[t]] == kNone) {
            all_mapped = false;
            break;
          }
        }
        if (!all_mapped) continue;

        const uint32_t n_ev = 1u << (k - 1u);
        const uint32_t need = 3u + k + n_ev;
        if (wpos + need > out_cap) break;
        out[wpos++] = kStepBaseXor;
        out[wpos++] = k;
        out[wpos++] = rhs;
        for (uint32_t t = 0u; t < k; ++t) out[wpos++] = groups[g].vars[t];
        const uint32_t lim = 1u << k;
        for (uint32_t m = 0u; m < lim; ++m) {
          if ((popcnt32(m) & 1u) == (rhs ^ 1u)) {
            out[wpos++] = groups[g].slot_ci[m];
          }
        }
        const uint32_t base_id = n_xors++;
        n_steps += 1u;

        // Populate matrix row `n_mat`
        for (uint32_t w = 0u; w < kWordsPerRow; ++w) {
          mat_cols[n_mat * kWordsPerRow + w] = 0ULL;
          mat_prov[n_mat * kWordsPerRow + w] = 0ULL;
        }
        for (uint32_t t = 0u; t < k; ++t) {
          const uint32_t col = var_to_col[groups[g].vars[t]];
          mat_cols[n_mat * kWordsPerRow + (col >> 6)] |= (1ULL << (col & 63u));
        }
        mat_prov[n_mat * kWordsPerRow + (n_mat >> 6)] |= (1ULL << (n_mat & 63u));
        mat_rhs[n_mat] = rhs;
        mat_base_id[n_mat] = base_id;
        n_mat += 1u;
      }
    }

    if (n_mat == 0u) break;

    // Step C: 256-bit Gauss-Jordan RREF over `(mat_cols, mat_rhs, mat_prov)`
    uint32_t rank = 0u;
    for (uint32_t col = 0u; col < n_cols && rank < n_mat; ++col) {
      const uint32_t w = col >> 6;
      const uint64_t bit = 1ULL << (col & 63u);
      uint32_t piv = kNone;
      for (uint32_t r = rank; r < n_mat; ++r) {
        if ((mat_cols[r * kWordsPerRow + w] & bit) != 0ULL) {
          piv = r;
          break;
        }
      }
      if (piv == kNone) continue;
      if (piv != rank) {
        for (uint32_t u = 0u; u < kWordsPerRow; ++u) {
          const uint64_t tc = mat_cols[rank * kWordsPerRow + u];
          mat_cols[rank * kWordsPerRow + u] = mat_cols[piv * kWordsPerRow + u];
          mat_cols[piv * kWordsPerRow + u] = tc;
          const uint64_t tp = mat_prov[rank * kWordsPerRow + u];
          mat_prov[rank * kWordsPerRow + u] = mat_prov[piv * kWordsPerRow + u];
          mat_prov[piv * kWordsPerRow + u] = tp;
        }
        const uint32_t tr = mat_rhs[rank];
        mat_rhs[rank] = mat_rhs[piv];
        mat_rhs[piv] = tr;
      }
      for (uint32_t r = 0u; r < n_mat; ++r) {
        if (r != rank && (mat_cols[r * kWordsPerRow + w] & bit) != 0ULL) {
          for (uint32_t u = 0u; u < kWordsPerRow; ++u) {
            mat_cols[r * kWordsPerRow + u] ^= mat_cols[rank * kWordsPerRow + u];
            mat_prov[r * kWordsPerRow + u] ^= mat_prov[rank * kWordsPerRow + u];
          }
          mat_rhs[r] ^= mat_rhs[rank];
        }
      }
      rank += 1u;
    }

    auto extract_srcs = [&](uint32_t r, Span<uint32_t> srcs) noexcept -> uint32_t {
      uint32_t ns = 0u;
      for (uint32_t w = 0u; w < kWordsPerRow; ++w) {
        uint64_t pw = mat_prov[r * kWordsPerRow + w];
        while (pw != 0ULL) {
          const uint32_t b = ctz64(pw);
          const uint32_t midx = (w << 6) + b;
          if (midx < n_mat && ns < srcs.size()) {
            srcs[ns++] = mat_base_id[midx];
          }
          pw &= (pw - 1ULL);
        }
      }
      return ns;
    };

    Array<uint32_t, 256u> srcs_buf{};
    Array<uint32_t, 16u> ovs_buf{};

    // Check for `0 = 1` contradiction FIRST
    for (uint32_t r = 0u; r < n_mat; ++r) {
      bool all_zero = true;
      for (uint32_t w = 0u; w < kWordsPerRow; ++w) {
        if (mat_cols[r * kWordsPerRow + w] != 0ULL) {
          all_zero = false;
          break;
        }
      }
      if (all_zero && mat_rhs[r] == 1u) {
        const uint32_t ns =
            extract_srcs(r, Span<uint32_t>{&srcs_buf[0], 256u});
        if (ns == 0u || wpos + 5u + ns > out_cap) return 0u;
        out[wpos++] = kStepXorComb;
        out[wpos++] = ns;
        out[wpos++] = 0u;
        out[wpos++] = 1u;
        out[wpos++] = 0u;
        for (uint32_t i = 0u; i < ns; ++i) out[wpos++] = srcs_buf[i];
        n_steps += 1u;
        n_xors += 1u;
        flags = 1u;
        return finish_cert();
      }
    }

    // Emit derived units (`out_k == 1`), binaries (`out_k == 2`), & short XORs (`3..4`)
    for (uint32_t r = 0u; r < rank; ++r) {
      uint32_t out_k = 0u;
      for (uint32_t w = 0u; w < kWordsPerRow; ++w) {
        uint64_t cw = mat_cols[r * kWordsPerRow + w];
        while (cw != 0ULL) {
          const uint32_t b = ctz64(cw);
          if (out_k < 16u) ovs_buf[out_k] = col_to_var[(w << 6) + b];
          out_k += 1u;
          cw &= (cw - 1ULL);
        }
      }
      if (out_k == 0u || out_k > 4u) continue;
      sort_u32_small(Span<uint32_t>{&ovs_buf[0], out_k}, out_k);
      const uint32_t ns =
          extract_srcs(r, Span<uint32_t>{&srcs_buf[0], 256u});
      if (ns == 0u || (out_k >= 2u && ns < 2u)) continue;

      if (out_k == 1u) {
        const uint32_t v0 = ovs_buf[0];
        const uint32_t ulit = (v0 << 1) | (mat_rhs[r] ^ 1u);
        if (vals[ulit] != 0u) continue;
        if (wpos + 6u + ns > out_cap) break;
        out[wpos++] = kStepXorComb;
        out[wpos++] = ns;
        out[wpos++] = 1u;
        out[wpos++] = mat_rhs[r];
        out[wpos++] = 1u;
        for (uint32_t i = 0u; i < ns; ++i) out[wpos++] = srcs_buf[i];
        out[wpos++] = v0;
        n_steps += 1u;
        n_xors += 1u;
        if (vals[ulit ^ 1u] != 0u) {
          flags = 1u;
          return finish_cert();
        }
        vals[ulit] = 1u;
        progress = true;
      } else {
        // Deduplicate emitted 2..4-var XORs across rounds
        const uint32_t sig =
            hash_vars(Span<const uint32_t>{&ovs_buf[0], out_k}, out_k) ^
            (mat_rhs[r] * 0x85EBCA6Bu);
        bool seen_sig = false;
        for (uint32_t s = 0u; s < n_emitted_sigs; ++s) {
          if (emitted_xor_sig[s] == sig) {
            seen_sig = true;
            break;
          }
        }
        if (seen_sig) continue;
        if (n_emitted_sigs < 512u) emitted_xor_sig[n_emitted_sigs++] = sig;
        if (wpos + 5u + ns + out_k > out_cap) break;
        out[wpos++] = kStepXorComb;
        out[wpos++] = ns;
        out[wpos++] = out_k;
        out[wpos++] = mat_rhs[r];
        out[wpos++] = 1u;
        for (uint32_t i = 0u; i < ns; ++i) out[wpos++] = srcs_buf[i];
        for (uint32_t j = 0u; j < out_k; ++j) out[wpos++] = ovs_buf[j];
        n_steps += 1u;
        n_xors += 1u;
      }
    }

    if (progress) continue;

    // Step D: Stage 2 Watched-Gauss 1-Level Trail Probing (`STEP_GAUSS_REASON`)!
    // When RREF has `rank < n_cols` (underdetermined Crypto-XOR + CNF hybrid!),
    // probe unassigned CNF+XOR variables `x = 0` and `x = 1`: run CNF BCP +
    // RREF row evaluation on `tvals`, emitting on-demand parity-reason clauses
    // for wide (`out_k >= 5`) RREF rows and learning backbone units!
    for (uint32_t col = 0u; col < n_cols && !progress; ++col) {
      const uint32_t x = col_to_var[col];
      if (vals[2u * x] != 0u || vals[2u * x + 1u] != 0u) continue;

      Array<bool, 2u> conflict_pol{{false, false}};
      const uint32_t steps_before = n_steps;
      for (uint32_t pol = 0u; pol <= 1u; ++pol) {
        for (uint32_t l = 0u; l < two_nv; ++l) tvals[l] = vals[l];
        const uint32_t assume_lit = (x << 1) | (pol ^ 1u);
        tvals[assume_lit] = 1u;

        // Propagate CNF + RREF rows on `tvals`
        bool t_changed = true;
        bool t_confl = false;
        while (t_changed && !t_confl) {
          t_changed = false;
          for (uint32_t ci = 0u; ci < n_cls; ++ci) {
            const uint32_t off = cl_offs[ci];
            const uint32_t len = cnf[off];
            bool sat = false;
            uint32_t ucnt = 0u;
            uint32_t ul = kNone;
            for (uint32_t j = 0u; j < len; ++j) {
              const uint32_t l = cnf[off + 1u + j];
              if (tvals[l] != 0u) {
                sat = true;
                break;
              }
              if (tvals[l ^ 1u] == 0u) {
                if (ul != l) {
                  ul = l;
                  ucnt += 1u;
                }
              }
            }
            if (sat) continue;
            if (ucnt == 0u) {
              t_confl = true;
              break;
            }
            if (ucnt == 1u && tvals[ul] == 0u) {
              tvals[ul] = 1u;
              t_changed = true;
            }
          }
          if (t_confl) break;

          // Evaluate ALL RREF rows `r < rank` (including wide `out_k >= 5`!)
          for (uint32_t r = 0u; r < rank; ++r) {
            uint32_t unass_cnt = 0u;
            uint32_t unass_v = kNone;
            uint32_t row_k = 0u;
            uint32_t eval_xor = 0u;
            Array<uint32_t, 16u> r_vars{};
            Array<uint32_t, 16u> r_pols{};
            uint32_t n_rv = 0u;

            for (uint32_t w = 0u; w < kWordsPerRow; ++w) {
              uint64_t cw = mat_cols[r * kWordsPerRow + w];
              while (cw != 0ULL) {
                const uint32_t b = ctz64(cw);
                const uint32_t rv = col_to_var[(w << 6) + b];
                row_k += 1u;
                if (tvals[2u * rv] != 0u) {
                  eval_xor ^= 1u;
                  if (n_rv < 16u) {
                    r_vars[n_rv] = rv;
                    r_pols[n_rv] = 1u;
                  }
                  n_rv += 1u;
                } else if (tvals[2u * rv + 1u] != 0u) {
                  if (n_rv < 16u) {
                    r_vars[n_rv] = rv;
                    r_pols[n_rv] = 0u;
                  }
                  n_rv += 1u;
                } else {
                  unass_v = rv;
                  unass_cnt += 1u;
                }
                cw &= (cw - 1ULL);
              }
            }

            if (unass_cnt == 0u && eval_xor != mat_rhs[r]) {
              // Emit `STEP_GAUSS_REASON` conflict clause when `row_k >= 5`
              if (row_k >= 5u && n_rv <= 12u) {
                const uint32_t ns =
                    extract_srcs(r, Span<uint32_t>{&srcs_buf[0], 256u});
                if (ns > 0u && wpos + 4u + ns + 2u * n_rv <= out_cap) {
                  out[wpos++] = kStepGaussReason;
                  out[wpos++] = ns;
                  out[wpos++] = n_rv;
                  out[wpos++] = kNone;
                  for (uint32_t i = 0u; i < ns; ++i) out[wpos++] = srcs_buf[i];
                  for (uint32_t j = 0u; j < n_rv; ++j) {
                    out[wpos++] = r_vars[j];
                    out[wpos++] = r_pols[j];
                  }
                  n_steps += 1u;
                }
              }
              t_confl = true;
              break;
            }
            if (unass_cnt == 1u) {
              const uint32_t req_val = mat_rhs[r] ^ eval_xor;
              const uint32_t imp_lit = (unass_v << 1) | (req_val ^ 1u);
              if (tvals[imp_lit ^ 1u] != 0u) {
                t_confl = true;
                break;
              }
              if (tvals[imp_lit] == 0u) {
                tvals[imp_lit] = 1u;
                t_changed = true;
                if (row_k >= 5u && n_rv <= 10u) {
                  const uint32_t ns =
                      extract_srcs(r, Span<uint32_t>{&srcs_buf[0], 256u});
                  if (ns > 0u && wpos + 4u + ns + 2u * n_rv <= out_cap) {
                    out[wpos++] = kStepGaussReason;
                    out[wpos++] = ns;
                    out[wpos++] = n_rv;
                    out[wpos++] = imp_lit;
                    for (uint32_t i = 0u; i < ns; ++i) out[wpos++] = srcs_buf[i];
                    for (uint32_t j = 0u; j < n_rv; ++j) {
                      out[wpos++] = r_vars[j];
                      out[wpos++] = r_pols[j];
                    }
                    n_steps += 1u;
                  }
                }
              }
            }
          }
        }
        conflict_pol[pol] = t_confl;
      }
      if (n_steps > steps_before && conflict_pol[0] && conflict_pol[1]) {
        progress = true;
      }
    }

    if (!progress) break;
  }

  return finish_cert();
}

}  // namespace vxg2
