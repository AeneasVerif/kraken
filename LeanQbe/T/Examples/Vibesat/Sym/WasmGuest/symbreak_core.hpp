// Freestanding acyclic C++20 BreakID-style symmetry & row-interchangeability
// finder emitting self-certifying VSB1 certificates over CNF1 buffers.
#pragma once

#include <stddef.h>
#include <stdint.h>

#include "wasm_span.hpp"

#ifdef __wasm__
#define VSB_INLINE [[gnu::always_inline]] inline
#else
#define VSB_INLINE inline
#endif

namespace vsb {

inline constexpr uint32_t kCnf1Magic = 0x31464E43u;  // "CNF1"
inline constexpr uint32_t kVsb1Magic = 0x31425356u;  // "VSB1"
inline constexpr uint32_t kNone = 0xFFFFFFFFu;
inline constexpr uint32_t kMaxSbpPrefix = 48u;
inline constexpr uint32_t kMaxGens = 96u;

VSB_INLINE uint32_t mix32(uint32_t x) noexcept {
  x ^= x >> 16;
  x *= 0x7FEB352Du;
  x ^= x >> 15;
  x *= 0x846CA68Bu;
  x ^= x >> 16;
  return x;
}

VSB_INLINE void sort_u32(Span<uint32_t> a, uint32_t n) noexcept {
  // Iterative Shell sort (0 recursion, O(n log^2 n))
  uint32_t gap = n >> 1;
  while (gap > 0u) {
    for (uint32_t i = gap; i < n; ++i) {
      const uint32_t tmp = a[i];
      uint32_t j = i;
      while (j >= gap && a[j - gap] > tmp) {
        a[j] = a[j - gap];
        j -= gap;
      }
      a[j] = tmp;
    }
    gap >>= 1;
  }
}

VSB_INLINE uint32_t hash_sorted_lits(Span<const uint32_t> lits,
                                     uint32_t len) noexcept {
  uint32_t h = mix32(len + 0x9E3779B9u);
  for (uint32_t i = 0u; i < len; ++i) {
    h ^= mix32(lits[i] + 0x517CC1B7u * (i + 1u));
    h = (h << 7) | (h >> 25);
  }
  return (h == 0u) ? 1u : h;
}

VSB_INLINE uint32_t eval_perm_lit(Span<const uint32_t> perm_var,
                                  uint32_t lit) noexcept {
  return perm_var[lit >> 1] ^ (lit & 1u);
}

// Find a clause `wi < n_cls` in `F` whose sorted literals are a subset of
// sorted `img_lits[0 ..< img_len)` (typically exact match via hash table, with
// binary-subsumption fallback).
VSB_INLINE uint32_t find_subsuming_clause(
    Span<const uint32_t> cnf, Span<const uint32_t> cl_offs,
    Span<const uint32_t> sorted_pool, Span<const uint32_t> sorted_offs,
    Span<const uint32_t> ht_keys, Span<const uint32_t> ht_vals,
    uint32_t ht_mask, Span<const uint32_t> img_lits, uint32_t img_len) noexcept {
  const uint32_t h = hash_sorted_lits(img_lits, img_len);
  uint32_t slot = h & ht_mask;
  for (uint32_t probe = 0u; probe <= ht_mask; ++probe) {
    const uint32_t kh = ht_keys[slot];
    if (kh == 0u) break;
    if (kh == h) {
      const uint32_t wi = ht_vals[slot];
      const uint32_t w_off = cl_offs[wi];
      const uint32_t w_len = cnf[w_off];
      if (w_len == img_len) {
        const uint32_t s_off = sorted_offs[wi];
        bool eq = true;
        for (uint32_t j = 0u; j < w_len; ++j) {
          if (sorted_pool[s_off + j] != img_lits[j]) {
            eq = false;
            break;
          }
        }
        if (eq) return wi;
      }
    }
    slot = (slot + 1u) & ht_mask;
  }
  // Also check 2-literal / 1-literal subclauses of `img_lits` in hash table!
  for (uint32_t a = 0u; a < img_len; ++a) {
    Array<uint32_t, 2u> sub{};
    sub[0] = img_lits[a];
    const uint32_t h1 = hash_sorted_lits(Span<const uint32_t>{&sub[0], 1u}, 1u);
    uint32_t s1 = h1 & ht_mask;
    for (uint32_t pr = 0u; pr <= ht_mask; ++pr) {
      const uint32_t kh = ht_keys[s1];
      if (kh == 0u) break;
      if (kh == h1) {
        const uint32_t wi = ht_vals[s1];
        if (cnf[cl_offs[wi]] == 1u && sorted_pool[sorted_offs[wi]] == sub[0]) {
          return wi;
        }
      }
      s1 = (s1 + 1u) & ht_mask;
    }
    for (uint32_t b = a + 1u; b < img_len; ++b) {
      sub[1] = img_lits[b];
      const uint32_t h2 =
          hash_sorted_lits(Span<const uint32_t>{&sub[0], 2u}, 2u);
      uint32_t s2 = h2 & ht_mask;
      for (uint32_t pr = 0u; pr <= ht_mask; ++pr) {
        const uint32_t kh = ht_keys[s2];
        if (kh == 0u) break;
        if (kh == h2) {
          const uint32_t wi = ht_vals[s2];
          if (cnf[cl_offs[wi]] == 2u &&
              sorted_pool[sorted_offs[wi]] == sub[0] &&
              sorted_pool[sorted_offs[wi] + 1u] == sub[1]) {
            return wi;
          }
        }
        s2 = (s2 + 1u) & ht_mask;
      }
    }
  }
  return kNone;
}

// Verify candidate generator `supp_vars[0 ..< n_supp)` + `perm_var` and, if
// valid, append its VSB1 record onto `out[wpos..]`.
VSB_INLINE bool try_emit_generator(
    Span<const uint32_t> cnf, uint32_t n_vars, uint32_t n_cls,
    Span<const uint32_t> cl_offs, Span<const uint32_t> sorted_pool,
    Span<const uint32_t> sorted_offs, Span<const uint32_t> ht_keys,
    Span<const uint32_t> ht_vals, uint32_t ht_mask,
    Span<const uint32_t> ord, uint32_t n_ord, Span<uint32_t> supp_vars,
    uint32_t n_supp, Span<const uint32_t> supp_flag,
    Span<const uint32_t> perm_var, Span<uint32_t> tmp_img,
    Span<uint32_t> touch_buf, Span<uint32_t> idx_buf, Span<uint32_t> out,
    uint32_t out_cap, uint32_t& wpos) noexcept {
  if (n_supp == 0u) return false;
  sort_u32(supp_vars, n_supp);
  // Check bijectivity on support & non-identity
  for (uint32_t i = 0u; i < n_supp; ++i) {
    const uint32_t v = supp_vars[i];
    if (v >= n_vars || (i > 0u && v <= supp_vars[i - 1u])) return false;
    const uint32_t img = perm_var[v];
    if (img >= 2u * n_vars || img == 2u * v) return false;
    if (supp_flag[img >> 1] == 0u) return false;
  }
  // Extract active-support prefix indices in `ord`
  uint32_t sbp_len = 0u;
  for (uint32_t q = 0u; q < n_ord && sbp_len < kMaxSbpPrefix; ++q) {
    if (supp_flag[ord[q]] != 0u) {
      idx_buf[sbp_len] = q;
      sbp_len += 1u;
    }
  }
  if (sbp_len == 0u) return false;

  // Verify every touched clause has a subsuming witness clause in `F`
  uint32_t n_touch = 0u;
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    const uint32_t off = cl_offs[ci];
    const uint32_t len = cnf[off];
    bool touched = false;
    for (uint32_t j = 0u; j < len; ++j) {
      if (supp_flag[cnf[off + 1u + j] >> 1] != 0u) {
        touched = true;
        break;
      }
    }
    if (!touched) continue;
    if (len > tmp_img.size()) return false;
    for (uint32_t j = 0u; j < len; ++j) {
      tmp_img[j] = eval_perm_lit(perm_var, cnf[off + 1u + j]);
    }
    sort_u32(tmp_img, len);
    // Deduplicate sorted tmp_img if needed
    uint32_t ulen = 0u;
    for (uint32_t j = 0u; j < len; ++j) {
      if (j == 0u || tmp_img[j] != tmp_img[j - 1u]) {
        tmp_img[ulen++] = tmp_img[j];
      }
    }
    const uint32_t wi = find_subsuming_clause(
        cnf, cl_offs, sorted_pool, sorted_offs, ht_keys, ht_vals, ht_mask,
        tmp_img.as_const(), ulen);
    if (wi == kNone) return false;
    if (2u * (n_touch + 1u) > touch_buf.size()) return false;
    touch_buf[2u * n_touch] = ci;
    touch_buf[2u * n_touch + 1u] = wi;
    n_touch += 1u;
  }

  const uint32_t rec_words = 3u + 2u * n_supp + 2u * n_touch + sbp_len;
  if (wpos + rec_words > out_cap) return false;
  out[wpos + 0u] = n_supp;
  out[wpos + 1u] = n_touch;
  out[wpos + 2u] = sbp_len;
  uint32_t p = wpos + 3u;
  for (uint32_t i = 0u; i < n_supp; ++i) {
    const uint32_t v = supp_vars[i];
    out[p++] = v;
    out[p++] = perm_var[v];
  }
  for (uint32_t t = 0u; t < 2u * n_touch; ++t) {
    out[p++] = touch_buf[t];
  }
  for (uint32_t s = 0u; s < sbp_len; ++s) {
    out[p++] = idx_buf[s];
  }
  wpos = p;
  return true;
}

inline uint32_t symbreak_solve_core(MemView mem, uint32_t in_off,
                                    uint32_t out_off,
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

  // Scratch region begins immediately after `[out_off, out_off + out_max)`
  const uint32_t scr_byte_off = (out_off + out_max + 15u) & ~15u;
  if (scr_byte_off >= mem.bytes()) return 0u;
  const uint32_t scr_words = (mem.bytes() - scr_byte_off) >> 2;

  const uint32_t two_nv = 2u * n_vars;
  const uint32_t total_lits_est = tot_w - 4u;
  uint32_t ht_sz = 16u;
  while (ht_sz < 2u * n_cls && ht_sz < 65536u) ht_sz <<= 1u;
  const uint32_t ht_mask = ht_sz - 1u;

  // Carve flat u32 scratch slices cleanly
  uint32_t cur = 0u;
  auto carve = [&](uint32_t cnt) noexcept -> Span<uint32_t> {
    if (cnt > scr_words - cur) return Span<uint32_t>{};
    Span<uint32_t> s =
        mem.mut_span<uint32_t>(scr_byte_off + cur * 4u, cnt);
    cur += cnt;
    return s;
  };

  Span<uint32_t> cl_offs = carve(n_cls);
  Span<uint32_t> sorted_offs = carve(n_cls);
  Span<uint32_t> sorted_pool = carve(total_lits_est + 1u);
  Span<uint32_t> ht_keys = carve(ht_sz);
  Span<uint32_t> ht_vals = carve(ht_sz);
  Span<uint32_t> lit_col = carve(two_nv);
  Span<uint32_t> lit_col_nxt = carve(two_nv);
  Span<uint32_t> cl_hash = carve(n_cls);
  Span<uint32_t> ord = carve(n_vars);
  Span<uint32_t> in_ord = carve(n_vars);
  Span<uint32_t> supp_flag = carve(n_vars);
  Span<uint32_t> perm_var = carve(n_vars);
  Span<uint32_t> supp_vars = carve(n_vars);
  Span<uint32_t> tmp_img = carve(256u);
  Span<uint32_t> touch_buf = carve(2u * n_cls);
  Span<uint32_t> idx_buf = carve(kMaxSbpPrefix + 4u);
  Span<uint32_t> var_alo = carve(n_vars);
  Span<uint32_t> grid = carve(n_vars);
  Span<uint32_t> occ_cnt = carve(two_nv + 1u);
  Span<uint32_t> occ_pool = carve(total_lits_est + 1u);
  if (occ_pool.empty()) return 0u;

  for (uint32_t i = 0u; i < ht_sz; ++i) ht_keys[i] = 0u;
  for (uint32_t l = 0u; l <= two_nv; ++l) occ_cnt[l] = 0u;

  // Pass 1: Scan clauses, populate sorted_pool + clause hash table + occ counts
  uint32_t pos = 4u;
  uint32_t spool_pos = 0u;
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    if (pos >= tot_w) return 0u;
    const uint32_t len = cnf[pos];
    if (len > tot_w - (pos + 1u) || len > 256u) return 0u;
    cl_offs[ci] = pos;
    sorted_offs[ci] = spool_pos;
    for (uint32_t j = 0u; j < len; ++j) {
      const uint32_t lit = cnf[pos + 1u + j];
      if (lit >= two_nv) return 0u;
      sorted_pool[spool_pos + j] = lit;
      occ_cnt[lit + 1u] += 1u;
    }
    sort_u32(sorted_pool.subspan(spool_pos, len), len);
    const uint32_t h =
        hash_sorted_lits(sorted_pool.subspan(spool_pos, len).as_const(), len);
    uint32_t slot = h & ht_mask;
    for (uint32_t pr = 0u; pr <= ht_mask; ++pr) {
      if (ht_keys[slot] == 0u) {
        ht_keys[slot] = h;
        ht_vals[slot] = ci;
        break;
      }
      slot = (slot + 1u) & ht_mask;
    }
    spool_pos += len;
    pos += 1u + len;
  }
  if (pos != tot_w) return 0u;

  // Build CSR occurrence list `occ_pool`
  for (uint32_t l = 0u; l < two_nv; ++l) occ_cnt[l + 1u] += occ_cnt[l];
  Span<uint32_t> occ_wr = carve(two_nv);
  if (occ_wr.empty()) return 0u;
  for (uint32_t l = 0u; l < two_nv; ++l) occ_wr[l] = occ_cnt[l];
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    const uint32_t off = cl_offs[ci];
    const uint32_t len = cnf[off];
    for (uint32_t j = 0u; j < len; ++j) {
      const uint32_t lit = cnf[off + 1u + j];
      occ_pool[occ_wr[lit]++] = ci;
    }
  }

  // Pass 2: 1-WL Equitable Color Refinement (6 rounds)
  for (uint32_t l = 0u; l < two_nv; ++l) {
    const uint32_t deg0 = occ_cnt[l + 1u] - occ_cnt[l];
    const uint32_t deg1 = occ_cnt[(l ^ 1u) + 1u] - occ_cnt[l ^ 1u];
    lit_col[l] = mix32((deg0 << 16) ^ deg1 ^ 0xA5A55A5Au);
  }
  for (uint32_t round = 0u; round < 6u; ++round) {
    for (uint32_t ci = 0u; ci < n_cls; ++ci) {
      const uint32_t off = cl_offs[ci];
      const uint32_t len = cnf[off];
      uint32_t s_sum = mix32(len + 17u);
      uint32_t s_xor = 0u;
      for (uint32_t j = 0u; j < len; ++j) {
        const uint32_t c = lit_col[cnf[off + 1u + j]];
        s_sum += mix32(c + 0x9E3779B9u);
        s_xor ^= mix32(c ^ 0xC2B2AE35u);
      }
      cl_hash[ci] = mix32(s_sum ^ (s_xor << 3));
    }
    for (uint32_t l = 0u; l < two_nv; ++l) {
      uint32_t acc_sum = mix32(lit_col[l]);
      uint32_t acc_xor = mix32(lit_col[l ^ 1u] + 0x27D4EB2Fu);
      for (uint32_t p = occ_cnt[l]; p < occ_cnt[l + 1u]; ++p) {
        const uint32_t ch = cl_hash[occ_pool[p]];
        acc_sum += ch;
        acc_xor ^= mix32(ch);
      }
      lit_col_nxt[l] = mix32(acc_sum ^ acc_xor);
    }
    for (uint32_t l = 0u; l < two_nv; ++l) lit_col[l] = lit_col_nxt[l];
  }

  for (uint32_t v = 0u; v < n_vars; ++v) {
    in_ord[v] = 0u;
    supp_flag[v] = 0u;
    perm_var[v] = 2u * v;
    var_alo[v] = kNone;
  }
  uint32_t n_ord = 0u;

  // Pass 3: Detect 2D Row x Column Matrix Structure (PHP, Coloring, Scheduling)
  // Find disjoint equal-length clauses (length h >= 2) whose literals share the
  // same variable color signature, then align columns via binary edges!
  uint32_t grid_rows = 0u;
  uint32_t grid_cols = 0u;
  uint32_t best_len = 0u;
  uint32_t best_cnt = 0u;
  for (uint32_t target_len = 2u; target_len <= 32u; ++target_len) {
    uint32_t cnt = 0u;
    for (uint32_t v = 0u; v < n_vars; ++v) var_alo[v] = kNone;
    for (uint32_t ci = 0u; ci < n_cls; ++ci) {
      const uint32_t off = cl_offs[ci];
      if (cnf[off] != target_len) continue;
      bool disj = true;
      for (uint32_t j = 0u; j < target_len; ++j) {
        const uint32_t v = cnf[off + 1u + j] >> 1;
        if (var_alo[v] != kNone) {
          disj = false;
          break;
        }
      }
      if (disj) {
        for (uint32_t j = 0u; j < target_len; ++j) {
          var_alo[cnf[off + 1u + j] >> 1] = cnt;
        }
        cnt += 1u;
      }
    }
    if (cnt >= 2u && cnt * target_len >= best_cnt * best_len) {
      best_cnt = cnt;
      best_len = target_len;
    }
  }

  if (best_cnt >= 2u && best_len >= 2u && best_cnt * best_len <= n_vars) {
    for (uint32_t v = 0u; v < n_vars; ++v) var_alo[v] = kNone;
    uint32_t r = 0u;
    for (uint32_t ci = 0u; ci < n_cls && r < best_cnt; ++ci) {
      const uint32_t off = cl_offs[ci];
      if (cnf[off] != best_len) continue;
      bool disj = true;
      for (uint32_t j = 0u; j < best_len; ++j) {
        if (var_alo[cnf[off + 1u + j] >> 1] != kNone) {
          disj = false;
          break;
        }
      }
      if (!disj) continue;
      for (uint32_t j = 0u; j < best_len; ++j) {
        const uint32_t lit = cnf[off + 1u + j];
        var_alo[lit >> 1] = r;
        grid[r * best_len + j] = lit;
      }
      r += 1u;
    }
    grid_rows = r;
    grid_cols = best_len;

    // Align columns of rows 1..grid_rows-1 to row 0 via binary clauses `(¬a ∨ ¬b)`!
    // Using BFS across rows so arbitrary connected graphs (coloring!) align too!
    Span<uint32_t> var_col = carve(n_vars);
    Span<uint32_t> bfs_q = carve(n_vars);
    if (!var_col.empty() && !bfs_q.empty()) {
      for (uint32_t v = 0u; v < n_vars; ++v) var_col[v] = kNone;
      uint32_t qh = 0u;
      uint32_t qt = 0u;
      for (uint32_t c = 0u; c < grid_cols; ++c) {
        const uint32_t lit0 = grid[c];
        var_col[lit0 >> 1] = c;
        bfs_q[qt++] = lit0;
      }
      while (qh < qt) {
        const uint32_t lit = bfs_q[qh++];
        const uint32_t col = var_col[lit >> 1];
        const uint32_t neg = lit ^ 1u;
        for (uint32_t p = occ_cnt[neg]; p < occ_cnt[neg + 1u]; ++p) {
          const uint32_t bci = occ_pool[p];
          const uint32_t boff = cl_offs[bci];
          if (cnf[boff] != 2u) continue;
          const uint32_t other_neg =
              (cnf[boff + 1u] == neg) ? cnf[boff + 2u] : cnf[boff + 1u];
          const uint32_t other = other_neg ^ 1u;
          const uint32_t ov = other >> 1;
          if (var_alo[ov] != kNone && var_col[ov] == kNone) {
            var_col[ov] = col;
            bfs_q[qt++] = other;
          }
        }
      }
      // Reorder each row `rr` by `var_col` when all `grid_cols` columns matched
      for (uint32_t rr = 1u; rr < grid_rows; ++rr) {
        Array<uint32_t, 32u> reord{};
        uint32_t seen_mask = 0u;
        bool ok = true;
        for (uint32_t c = 0u; c < grid_cols; ++c) {
          const uint32_t lit = grid[rr * grid_cols + c];
          const uint32_t mc = var_col[lit >> 1];
          if (mc >= grid_cols || (seen_mask & (1u << mc)) != 0u) {
            ok = false;
            break;
          }
          seen_mask |= (1u << mc);
          reord[mc] = lit;
        }
        if (ok) {
          for (uint32_t c = 0u; c < grid_cols; ++c) {
            grid[rr * grid_cols + c] = reord[c];
          }
        }
      }
    }

    // Place grid variables first in global `ord` (row-major!)
    for (uint32_t rr = 0u; rr < grid_rows; ++rr) {
      for (uint32_t cc = 0u; cc < grid_cols; ++cc) {
        const uint32_t v = grid[rr * grid_cols + cc] >> 1;
        if (in_ord[v] == 0u) {
          in_ord[v] = 1u;
          ord[n_ord++] = v;
        }
      }
    }
  }

  // Append all remaining variables to `ord`
  for (uint32_t v = 0u; v < n_vars; ++v) {
    if (in_ord[v] == 0u) {
      in_ord[v] = 1u;
      ord[n_ord++] = v;
    }
  }

  if (4u + n_ord > out_cap) return 0u;
  for (uint32_t i = 0u; i < n_ord; ++i) {
    out[4u + i] = ord[i];
  }
  uint32_t wpos = 4u + n_ord;
  uint32_t n_gens = 0u;

  auto clear_perm = [&](uint32_t ns) noexcept {
    for (uint32_t i = 0u; i < ns; ++i) {
      const uint32_t v = supp_vars[i];
      supp_flag[v] = 0u;
      perm_var[v] = 2u * v;
    }
  };

  // Emit Generator Family 1: Grid Row-Interchangeability Swaps
  if (grid_rows >= 2u && grid_cols >= 2u) {
    Span<uint32_t> row_used = occ_wr;  // size two_nv >= grid_rows
    for (uint32_t rr = 0u; rr < grid_rows; ++rr) row_used[rr] = 0u;
    for (uint32_t r1 = 0u; r1 < grid_rows && n_gens < kMaxGens; ++r1) {
      if (row_used[r1] != 0u) continue;
      uint32_t prev_r = r1;
      for (uint32_t r2 = r1 + 1u; r2 < grid_rows && n_gens < kMaxGens; ++r2) {
        if (row_used[r2] != 0u) continue;
        // Quick color filter: row `prev_r` and `r2` must match colors
        bool col_match = true;
        for (uint32_t c = 0u; c < grid_cols; ++c) {
          if (lit_col[grid[prev_r * grid_cols + c]] !=
              lit_col[grid[r2 * grid_cols + c]]) {
            col_match = false;
            break;
          }
        }
        if (!col_match) continue;
        uint32_t ns = 0u;
        bool valid_setup = true;
        for (uint32_t c = 0u; c < grid_cols; ++c) {
          const uint32_t la = grid[prev_r * grid_cols + c];
          const uint32_t lb = grid[r2 * grid_cols + c];
          const uint32_t va = la >> 1;
          const uint32_t vb = lb >> 1;
          if (va == vb || supp_flag[va] != 0u || supp_flag[vb] != 0u) {
            valid_setup = false;
            break;
          }
          const uint32_t flip = (la & 1u) ^ (lb & 1u);
          supp_flag[va] = 1u;
          supp_flag[vb] = 1u;
          perm_var[va] = (vb << 1) | flip;
          perm_var[vb] = (va << 1) | flip;
          supp_vars[ns++] = va;
          supp_vars[ns++] = vb;
        }
        if (valid_setup &&
            try_emit_generator(cnf, n_vars, n_cls, cl_offs.as_const(),
                               sorted_pool.as_const(), sorted_offs.as_const(),
                               ht_keys.as_const(), ht_vals.as_const(), ht_mask,
                               ord.as_const(), n_ord, supp_vars, ns,
                               supp_flag.as_const(), perm_var.as_const(),
                               tmp_img, touch_buf, idx_buf, out, out_cap,
                               wpos)) {
          n_gens += 1u;
          row_used[r2] = 1u;
          prev_r = r2;
        }
        clear_perm(ns);
      }
    }

    // Emit Generator Family 2: Grid Column-Interchangeability Swaps
    for (uint32_t c = 0u; c < grid_cols; ++c) row_used[c] = 0u;
    for (uint32_t c1 = 0u; c1 < grid_cols && n_gens < kMaxGens; ++c1) {
      if (row_used[c1] != 0u) continue;
      uint32_t prev_c = c1;
      for (uint32_t c2 = c1 + 1u; c2 < grid_cols && n_gens < kMaxGens; ++c2) {
        if (row_used[c2] != 0u) continue;
        uint32_t ns = 0u;
        bool valid_setup = true;
        for (uint32_t rr = 0u; rr < grid_rows; ++rr) {
          const uint32_t la = grid[rr * grid_cols + prev_c];
          const uint32_t lb = grid[rr * grid_cols + c2];
          const uint32_t va = la >> 1;
          const uint32_t vb = lb >> 1;
          if (va == vb || supp_flag[va] != 0u || supp_flag[vb] != 0u) {
            valid_setup = false;
            break;
          }
          const uint32_t flip = (la & 1u) ^ (lb & 1u);
          supp_flag[va] = 1u;
          supp_flag[vb] = 1u;
          perm_var[va] = (vb << 1) | flip;
          perm_var[vb] = (va << 1) | flip;
          supp_vars[ns++] = va;
          supp_vars[ns++] = vb;
        }
        if (valid_setup &&
            try_emit_generator(cnf, n_vars, n_cls, cl_offs.as_const(),
                               sorted_pool.as_const(), sorted_offs.as_const(),
                               ht_keys.as_const(), ht_vals.as_const(), ht_mask,
                               ord.as_const(), n_ord, supp_vars, ns,
                               supp_flag.as_const(), perm_var.as_const(),
                               tmp_img, touch_buf, idx_buf, out, out_cap,
                               wpos)) {
          n_gens += 1u;
          row_used[c2] = 1u;
          prev_c = c2;
        }
        clear_perm(ns);
      }
    }
  }

  // Emit Generator Family 3: Direct Twin / Phase-Flipping & Coupled-Cone
  // Symmetries (Bit-Slice Lanes, Crossbars, Global Polarity Involution!)
  // 3a. Global polarity flip check (when `l` and `l^1` share 1-WL color)
  if (n_gens < kMaxGens && n_vars <= 512u) {
    bool all_sym = true;
    for (uint32_t v = 0u; v < n_vars; ++v) {
      if (lit_col[2u * v] != lit_col[2u * v + 1u]) {
        all_sym = false;
        break;
      }
    }
    if (all_sym) {
      for (uint32_t v = 0u; v < n_vars; ++v) {
        supp_flag[v] = 1u;
        perm_var[v] = 2u * v + 1u;
        supp_vars[v] = v;
      }
      if (try_emit_generator(cnf, n_vars, n_cls, cl_offs.as_const(),
                             sorted_pool.as_const(), sorted_offs.as_const(),
                             ht_keys.as_const(), ht_vals.as_const(), ht_mask,
                             ord.as_const(), n_ord, supp_vars, n_vars,
                             supp_flag.as_const(), perm_var.as_const(), tmp_img,
                             touch_buf, idx_buf, out, out_cap, wpos)) {
        n_gens += 1u;
      }
      clear_perm(n_vars);
    }
  }

  // 3b. Coupled 2-cycle involution search from same-color seed literals
  // (discovers both pure 2-var swaps AND full multi-gate bit-slice lane swaps!)
  Span<uint32_t> paired = occ_wr;
  Span<uint32_t> prop_q = carve(n_vars);
  if (!prop_q.empty() && n_vars <= 1024u) {
    for (uint32_t v = 0u; v < n_vars; ++v) paired[v] = 0u;
    uint32_t probes = 0u;
    for (uint32_t u = 0u; u < n_vars && n_gens < kMaxGens && probes < 256u;
         ++u) {
      if (paired[u] != 0u || (grid_rows >= 2u && var_alo[u] != kNone)) continue;
      uint32_t prev_u = u;
      for (uint32_t v = u + 1u; v < n_vars && n_gens < kMaxGens && probes < 256u;
           ++v) {
        if (paired[v] != 0u || (grid_rows >= 2u && var_alo[v] != kNone))
          continue;
        uint32_t flip0 = 2u;
        if (lit_col[2u * prev_u] == lit_col[2u * v] &&
            lit_col[2u * prev_u + 1u] == lit_col[2u * v + 1u]) {
          flip0 = 0u;
        } else if (lit_col[2u * prev_u] == lit_col[2u * v + 1u] &&
                   lit_col[2u * prev_u + 1u] == lit_col[2u * v]) {
          flip0 = 1u;
        }
        if (flip0 > 1u) continue;
        probes += 1u;

        // Seed `prev_u <-> v` (with polarity `flip0`) and propagate forced
        // clause-neighborhood involutions (bit-slice gate cones!)
        uint32_t ns = 0u;
        uint32_t qh = 0u;
        uint32_t qt = 0u;
        supp_flag[prev_u] = 1u;
        supp_flag[v] = 1u;
        perm_var[prev_u] = (v << 1) | flip0;
        perm_var[v] = (prev_u << 1) | flip0;
        supp_vars[ns++] = prev_u;
        supp_vars[ns++] = v;
        prop_q[qt++] = prev_u;
        prop_q[qt++] = v;

        bool conflict = false;
        while (qh < qt && !conflict) {
          const uint32_t x = prop_q[qh++];
          for (uint32_t pol = 0u; pol < 2u && !conflict; ++pol) {
            const uint32_t lx = (x << 1) | pol;
            for (uint32_t p = occ_cnt[lx]; p < occ_cnt[lx + 1u]; ++p) {
              const uint32_t ci = occ_pool[p];
              const uint32_t off = cl_offs[ci];
              const uint32_t len = cnf[off];
              // Check if exactly 1 variable in `ci` is currently unmapped and
              // a unique same-hash/color partner exists among neighbors of
              // `eval_perm_lit(lx)`.
              uint32_t unmapped_lit = kNone;
              uint32_t unmapped_cnt = 0u;
              for (uint32_t j = 0u; j < len; ++j) {
                const uint32_t lj = cnf[off + 1u + j];
                if (supp_flag[lj >> 1] == 0u) {
                  unmapped_lit = lj;
                  unmapped_cnt += 1u;
                }
              }
              if (unmapped_cnt != 1u) continue;
              const uint32_t img_lx = eval_perm_lit(perm_var.as_const(), lx);
              uint32_t cand_lit = kNone;
              uint32_t cand_matches = 0u;
              for (uint32_t q = occ_cnt[img_lx]; q < occ_cnt[img_lx + 1u];
                   ++q) {
                const uint32_t wci = occ_pool[q];
                const uint32_t woff = cl_offs[wci];
                if (cnf[woff] != len || cl_hash[wci] != cl_hash[ci]) continue;
                // Match the `len - 1` mapped literals
                uint32_t rem_lit = kNone;
                uint32_t rem_cnt = 0u;
                bool ok_m = true;
                for (uint32_t wj = 0u; wj < len; ++wj) {
                  const uint32_t wlj = cnf[woff + 1u + wj];
                  bool hit = false;
                  for (uint32_t j = 0u; j < len; ++j) {
                    const uint32_t lj = cnf[off + 1u + j];
                    if (lj == unmapped_lit) continue;
                    if (eval_perm_lit(perm_var.as_const(), lj) == wlj) {
                      hit = true;
                      break;
                    }
                  }
                  if (!hit) {
                    rem_lit = wlj;
                    rem_cnt += 1u;
                    if (rem_cnt > 1u) {
                      ok_m = false;
                      break;
                    }
                  }
                }
                if (ok_m && rem_cnt == 1u &&
                    lit_col[rem_lit] == lit_col[unmapped_lit]) {
                  if (cand_matches == 0u || cand_lit == rem_lit) {
                    cand_lit = rem_lit;
                    cand_matches = 1u;
                  } else {
                    cand_matches = 2u;
                  }
                }
              }
              if (cand_matches == 1u && cand_lit != unmapped_lit) {
                const uint32_t ux = unmapped_lit >> 1;
                const uint32_t uy = cand_lit >> 1;
                const uint32_t fl = (unmapped_lit & 1u) ^ (cand_lit & 1u);
                if (ux != uy && supp_flag[ux] == 0u && supp_flag[uy] == 0u) {
                  supp_flag[ux] = 1u;
                  supp_flag[uy] = 1u;
                  perm_var[ux] = (uy << 1) | fl;
                  perm_var[uy] = (ux << 1) | fl;
                  supp_vars[ns++] = ux;
                  supp_vars[ns++] = uy;
                  prop_q[qt++] = ux;
                  prop_q[qt++] = uy;
                }
              }
            }
          }
        }

        if (!conflict &&
            try_emit_generator(cnf, n_vars, n_cls, cl_offs.as_const(),
                               sorted_pool.as_const(), sorted_offs.as_const(),
                               ht_keys.as_const(), ht_vals.as_const(), ht_mask,
                               ord.as_const(), n_ord, supp_vars, ns,
                               supp_flag.as_const(), perm_var.as_const(),
                               tmp_img, touch_buf, idx_buf, out, out_cap,
                               wpos)) {
          n_gens += 1u;
          paired[v] = 1u;
          prev_u = v;
        }
        clear_perm(ns);
      }
    }
  }

  if (n_gens == 0u) return 0u;
  out[0u] = kVsb1Magic;
  out[1u] = n_ord;
  out[2u] = n_gens;
  out[3u] = wpos;
  return wpos * 4u;
}

}  // namespace vsb
