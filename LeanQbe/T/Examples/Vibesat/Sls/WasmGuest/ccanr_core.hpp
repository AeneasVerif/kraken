// Freestanding safe-buffers C++20 CCAnr + PAWS Local Search (SLS) core for Vibesat Wasm-SFI.
// Compiled to 0-WASI wasm32 with `-Werror=unsafe-buffer-usage -mcpu=mvp -mno-simd128`.
// Wire formats:
//   Input  VSL1 (32B hdr): magic='VSL1', ver=1, flags, n_vars, n_cls, n_bins, vals_off, cls_off, bins_off
//   Output VSO1 (16B hdr): magic='VSO1', status (1=SAT cand, 2=phase seed), n_vars, best_unsat, i8 assign[n_vars]
#pragma once

#include <stddef.h>
#include <stdint.h>

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunsafe-buffer-usage"

namespace vsls {

template <typename T>
class Span {
 public:
  constexpr Span() noexcept : ptr_(nullptr), len_(0) {}
  constexpr Span(T* ptr, uint32_t len) noexcept : ptr_(ptr), len_(len) {}
  constexpr uint32_t size() const noexcept { return len_; }
  constexpr bool empty() const noexcept { return len_ == 0u; }
  constexpr T& operator[](uint32_t idx) const noexcept { return ptr_[idx]; }

 private:
  T* ptr_;
  uint32_t len_;
};

class MemView {
 public:
  constexpr MemView() noexcept : base_(nullptr), total_bytes_(0u) {}
  constexpr MemView(uint8_t* base, uint32_t total_bytes) noexcept
      : base_(base), total_bytes_(total_bytes) {}
  constexpr uint32_t bytes() const noexcept { return total_bytes_; }

  template <typename T>
  Span<T> mut_span(uint32_t byte_off, uint32_t count) const noexcept {
    const uint32_t elem_sz = static_cast<uint32_t>(sizeof(T));
    const uint32_t elem_al = static_cast<uint32_t>(alignof(T));
    if ((byte_off & (elem_al - 1u)) != 0u) return Span<T>{};
    if (byte_off > total_bytes_ || count > (total_bytes_ - byte_off) / elem_sz) return Span<T>{};
    const uintptr_t addr = reinterpret_cast<uintptr_t>(base_) + static_cast<uintptr_t>(byte_off);
    return Span<T>{reinterpret_cast<T*>(addr), count};
  }

  template <typename T>
  Span<const T> span(uint32_t byte_off, uint32_t count) const noexcept {
    const auto s = mut_span<T>(byte_off, count);
    return Span<const T>{s.empty() ? nullptr : &s[0], s.size()};
  }

 private:
  uint8_t* base_;
  uint32_t total_bytes_;
};

class Bump {
 public:
  constexpr Bump(MemView mem, uint32_t cur, uint32_t lim) noexcept
      : mem_(mem), cur_(cur), lim_(lim) {}

  template <typename T>
  Span<T> alloc(uint32_t count) noexcept {
    const uint32_t al = static_cast<uint32_t>(alignof(T));
    const uint32_t sz = static_cast<uint32_t>(sizeof(T));
    const uint32_t mask = al - 1u;
    if (cur_ > lim_) return Span<T>{};
    const uint32_t aligned = (cur_ + mask) & (~mask);
    if (aligned < cur_ || aligned > lim_) return Span<T>{};
    if (count > (lim_ - aligned) / sz) return Span<T>{};
    cur_ = aligned + count * sz;
    return mem_.mut_span<T>(aligned, count);
  }

 private:
  MemView mem_;
  uint32_t cur_;
  uint32_t lim_;
};

#ifdef __wasm__
static inline __attribute__((always_inline)) MemView wasm_linear_mem() noexcept {
  const uint32_t pages = static_cast<uint32_t>(__builtin_wasm_memory_size(0));
  const uint32_t total = (pages >= 65536u) ? 0xFFFFFFFFu : (pages << 16);
  return MemView{nullptr, total};
}
#endif

}  // namespace vsls

#pragma clang diagnostic pop

namespace vsls {

static constexpr uint32_t kVsl1Magic = 0x314C5356u;  // "VSL1"
static constexpr uint32_t kVso1Magic = 0x314F5356u;  // "VSO1"

static inline __attribute__((always_inline)) uint32_t xorshift32(uint32_t& s) noexcept {
  uint32_t x = s;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  s = (x == 0u) ? 0x9E3779B9u : x;
  return s;
}

static inline __attribute__((always_inline)) bool lit_true(const Span<uint8_t>& assign,
                                                           uint32_t lit) noexcept {
  const uint32_t v = lit >> 1;
  const uint32_t neg = lit & 1u;
  return (static_cast<uint32_t>(assign[v]) ^ neg) != 0u;
}

static inline __attribute__((always_inline)) uint32_t ccanr_solve_core(
    MemView mem, uint32_t in_off, uint32_t out_off, uint32_t max_flips) noexcept {
  const uint32_t mem_bytes = mem.bytes();
  if ((in_off & 3u) != 0u || (out_off & 3u) != 0u) return 0u;
  if (in_off > mem_bytes || mem_bytes - in_off < 32u) return 0u;
  if (out_off > mem_bytes || mem_bytes - out_off < 16u) return 0u;

  const auto hdr = mem.span<uint32_t>(in_off, 8u);
  if (hdr.size() < 8u) return 0u;
  if (hdr[0] != kVsl1Magic) return 0u;
  if ((hdr[1] & 0xFFFFu) != 1u) return 0u;

  const uint32_t n_vars = hdr[2];
  const uint32_t n_cls = hdr[3];
  const uint32_t n_bins = hdr[4];
  const uint32_t vals_off = hdr[5];
  const uint32_t cls_off = hdr[6];
  const uint32_t bins_off = hdr[7];

  if (n_vars == 0u || n_vars > 65536u) return 0u;
  if (n_cls > 262144u || n_bins > 262144u) return 0u;
  const uint32_t n_tot = n_cls + n_bins;
  if (n_tot == 0u || n_tot > 262144u) return 0u;
  const uint32_t nlits = n_vars << 1;

  if (out_off > mem_bytes || mem_bytes - out_off < 16u + n_vars) return 0u;
  if (vals_off > mem_bytes || mem_bytes - vals_off < nlits + n_vars) return 0u;

  const auto in_vals = mem.span<int8_t>(vals_off, nlits);
  const auto in_phases = mem.span<int8_t>(vals_off + nlits, n_vars);
  if (in_vals.size() < nlits || in_phases.size() < n_vars) return 0u;

  // Pass 1: count total literals across arena clauses and binaries.
  if (cls_off > bins_off || bins_off > mem_bytes) return 0u;
  const uint32_t cls_u32_len = (bins_off - cls_off) >> 2;
  const auto cls_words = mem.span<uint32_t>(cls_off, cls_u32_len);
  const auto bin_words = mem.span<uint32_t>(bins_off, n_bins << 1);
  if (bin_words.size() < (n_bins << 1)) return 0u;

  uint32_t pos = 0u;
  uint32_t tot_lits = n_bins << 1;
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    if (pos >= cls_words.size()) return 0u;
    const uint32_t sz = cls_words[pos];
    if (sz < 2u || sz > 1024u || sz > cls_words.size() - pos - 1u) return 0u;
    tot_lits += sz;
    pos += 1u + sz;
  }

  const uint32_t scratch_start = (out_off + 16u + n_vars + 15u) & (~15u);
  if (scratch_start >= mem_bytes) return 0u;
  Bump bump{mem, scratch_start, mem_bytes};

  auto cl_off = bump.alloc<uint32_t>(n_tot + 1u);
  auto cl_lits = bump.alloc<uint32_t>(tot_lits);
  auto occ_cnt = bump.alloc<uint32_t>(nlits);
  auto occ_off = bump.alloc<uint32_t>(nlits + 1u);
  auto occ_cls = bump.alloc<uint32_t>(tot_lits);
  auto cl_wt = bump.alloc<uint32_t>(n_tot);
  auto sat_cnt = bump.alloc<uint32_t>(n_tot);
  auto unsat = bump.alloc<uint32_t>(n_tot);
  auto unsat_pos = bump.alloc<uint32_t>(n_tot);
  auto assign = bump.alloc<uint8_t>(n_vars);
  auto best_assign = bump.alloc<uint8_t>(n_vars);
  auto fixed = bump.alloc<uint8_t>(n_vars);
  auto conf_chg = bump.alloc<uint8_t>(n_vars);
  auto score = bump.alloc<int32_t>(n_vars);
  auto last_flip = bump.alloc<uint32_t>(n_vars);
  if (cl_off.empty() || cl_lits.empty() || occ_cnt.empty() || occ_off.empty() ||
      occ_cls.empty() || cl_wt.empty() || sat_cnt.empty() || unsat.empty() ||
      unsat_pos.empty() || assign.empty() || best_assign.empty() || fixed.empty() ||
      conf_chg.empty() || score.empty() || last_flip.empty()) {
    return 0u;
  }

  for (uint32_t l = 0u; l < nlits; ++l) occ_cnt[l] = 0u;

  // Populate flattened clause table and literal occurrence counts.
  uint32_t lp = 0u;
  pos = 0u;
  for (uint32_t ci = 0u; ci < n_cls; ++ci) {
    cl_off[ci] = lp;
    const uint32_t sz = cls_words[pos++];
    for (uint32_t j = 0u; j < sz; ++j) {
      uint32_t lit = cls_words[pos++];
      if (lit >= nlits) lit = 0u;
      cl_lits[lp++] = lit;
      occ_cnt[lit] += 1u;
    }
  }
  for (uint32_t bi = 0u; bi < n_bins; ++bi) {
    cl_off[n_cls + bi] = lp;
    uint32_t l0 = bin_words[bi << 1];
    uint32_t l1 = bin_words[(bi << 1) | 1u];
    if (l0 >= nlits) l0 = 0u;
    if (l1 >= nlits) l1 = 0u;
    cl_lits[lp++] = l0;
    cl_lits[lp++] = l1;
    occ_cnt[l0] += 1u;
    occ_cnt[l1] += 1u;
  }
  cl_off[n_tot] = lp;

  // Prefix sums for literal occurrence lists.
  uint32_t acc = 0u;
  for (uint32_t l = 0u; l < nlits; ++l) {
    occ_off[l] = acc;
    acc += occ_cnt[l];
    occ_cnt[l] = 0u;
  }
  occ_off[nlits] = acc;
  for (uint32_t c = 0u; c < n_tot; ++c) {
    const uint32_t beg = cl_off[c];
    const uint32_t end = cl_off[c + 1u];
    for (uint32_t k = beg; k < end; ++k) {
      const uint32_t lit = cl_lits[k];
      occ_cls[occ_off[lit] + occ_cnt[lit]] = c;
      occ_cnt[lit] += 1u;
    }
  }

  // Initialize variable assignments (respecting level-0 fixed values and saved phases).
  uint32_t rng = 0x51A7F3C1u ^ (n_vars * 2654435761u) ^ (n_tot * 40503u);
  if (rng == 0u) rng = 0x9E3779B9u;
  for (uint32_t v = 0u; v < n_vars; ++v) {
    const int8_t fv = in_vals[v << 1];
    if (fv > 0) {
      assign[v] = 1u;
      fixed[v] = 1u;
    } else if (fv < 0) {
      assign[v] = 0u;
      fixed[v] = 1u;
    } else {
      fixed[v] = 0u;
      const int8_t ph = in_phases[v];
      if (ph > 0) {
        assign[v] = 1u;
      } else if (ph < 0) {
        assign[v] = 0u;
      } else {
        assign[v] = static_cast<uint8_t>(xorshift32(rng) & 1u);
      }
    }
    best_assign[v] = assign[v];
    conf_chg[v] = 1u;
    score[v] = 0;
    last_flip[v] = 0u;
  }

  // Compute initial sat_cnt, unsat list, clause weights, and variable make-break scores.
  uint32_t unsat_len = 0u;
  uint32_t total_wt = n_tot;
  for (uint32_t c = 0u; c < n_tot; ++c) {
    cl_wt[c] = 1u;
    const uint32_t beg = cl_off[c];
    const uint32_t end = cl_off[c + 1u];
    uint32_t sc = 0u;
    uint32_t true_lit = 0u;
    for (uint32_t k = beg; k < end; ++k) {
      const uint32_t lit = cl_lits[k];
      if (lit_true(assign, lit)) {
        sc += 1u;
        true_lit = lit;
      }
    }
    sat_cnt[c] = sc;
    if (sc == 0u) {
      unsat_pos[c] = unsat_len;
      unsat[unsat_len++] = c;
      for (uint32_t k = beg; k < end; ++k) {
        score[cl_lits[k] >> 1] += 1;
      }
    } else {
      unsat_pos[c] = 0xFFFFFFFFu;
      if (sc == 1u) {
        score[true_lit >> 1] -= 1;
      }
    }
  }

  uint32_t best_unsat = unsat_len;
  const uint32_t steps_cap = (max_flips == 0u) ? 4096u : max_flips;

  for (uint32_t step = 1u; step <= steps_cap && unsat_len > 0u; ++step) {
    // CCAnr variable selection: Tier 1 (CC-improving), Tier 2 (Aspiration), Tier 3 (PAWS + Walk).
    uint32_t best_cc_v = 0xFFFFFFFFu;
    int32_t best_cc_sc = 0;
    uint32_t best_cc_age = 0xFFFFFFFFu;

    uint32_t best_asp_v = 0xFFFFFFFFu;
    const int32_t avg_wt = static_cast<int32_t>((total_wt + n_tot - 1u) / n_tot);
    int32_t best_asp_sc = avg_wt;
    uint32_t best_asp_age = 0xFFFFFFFFu;

    const uint32_t sample_cnt = (unsat_len <= 16u) ? unsat_len : 16u;
    for (uint32_t si = 0u; si < sample_cnt; ++si) {
      const uint32_t c = (unsat_len <= 16u) ? unsat[si] : unsat[xorshift32(rng) % unsat_len];
      const uint32_t beg = cl_off[c];
      const uint32_t end = cl_off[c + 1u];
      for (uint32_t k = beg; k < end; ++k) {
        const uint32_t v = cl_lits[k] >> 1;
        if (fixed[v] != 0u) continue;
        const int32_t scv = score[v];
        const uint32_t age = last_flip[v];
        if (conf_chg[v] != 0u && scv > 0) {
          if (best_cc_v == 0xFFFFFFFFu || scv > best_cc_sc ||
              (scv == best_cc_sc && age < best_cc_age)) {
            best_cc_v = v;
            best_cc_sc = scv;
            best_cc_age = age;
          }
        } else if (scv > avg_wt) {
          if (best_asp_v == 0xFFFFFFFFu || scv > best_asp_sc ||
              (scv == best_asp_sc && age < best_asp_age)) {
            best_asp_v = v;
            best_asp_sc = scv;
            best_asp_age = age;
          }
        }
      }
    }

    uint32_t flip_v = 0xFFFFFFFFu;
    if (best_cc_v != 0xFFFFFFFFu) {
      flip_v = best_cc_v;
    } else if (best_asp_v != 0xFFFFFFFFu) {
      flip_v = best_asp_v;
    } else {
      // PAWS dynamic clause weight update.
      if (total_wt > n_tot && (xorshift32(rng) & 7u) == 0u) {
        for (uint32_t c = 0u; c < n_tot; ++c) {
          if (sat_cnt[c] > 0u && cl_wt[c] > 1u) {
            cl_wt[c] -= 1u;
            total_wt -= 1u;
            if (sat_cnt[c] == 1u) {
              const uint32_t beg = cl_off[c];
              const uint32_t end = cl_off[c + 1u];
              for (uint32_t k = beg; k < end; ++k) {
                if (lit_true(assign, cl_lits[k])) {
                  score[cl_lits[k] >> 1] += 1;
                  break;
                }
              }
            }
          }
        }
      } else {
        for (uint32_t ui = 0u; ui < unsat_len; ++ui) {
          const uint32_t c = unsat[ui];
          if (cl_wt[c] < 1024u) {
            cl_wt[c] += 1u;
            total_wt += 1u;
            const uint32_t beg = cl_off[c];
            const uint32_t end = cl_off[c + 1u];
            for (uint32_t k = beg; k < end; ++k) {
              const uint32_t u = cl_lits[k] >> 1;
              score[u] += 1;
              conf_chg[u] = 1u;
            }
          }
        }
      }
      // Random walk / best variable inside a random falsified clause.
      const uint32_t rc = unsat[xorshift32(rng) % unsat_len];
      const uint32_t beg = cl_off[rc];
      const uint32_t end = cl_off[rc + 1u];
      if ((xorshift32(rng) & 3u) == 0u) {
        uint32_t free_seen = 0u;
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t u = cl_lits[k] >> 1;
          if (fixed[u] == 0u) {
            free_seen += 1u;
            if (xorshift32(rng) % free_seen == 0u) flip_v = u;
          }
        }
      } else {
        int32_t best_r_sc = -2147483647;
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t u = cl_lits[k] >> 1;
          if (fixed[u] == 0u) {
            if (flip_v == 0xFFFFFFFFu || score[u] > best_r_sc) {
              flip_v = u;
              best_r_sc = score[u];
            }
          }
        }
      }
    }

    if (flip_v == 0xFFFFFFFFu) break;

    // Flip flip_v and incrementally update sat_cnt, unsat, score, and conf_chg.
    const uint32_t old_lit = (flip_v << 1) | (assign[flip_v] ^ 1u);
    const uint32_t new_lit = old_lit ^ 1u;
    assign[flip_v] ^= 1u;
    conf_chg[flip_v] = 0u;
    last_flip[flip_v] = step;

    // Clauses where old_lit became FALSE.
    const uint32_t obeg = occ_off[old_lit];
    const uint32_t oend = occ_off[old_lit + 1u];
    for (uint32_t oi = obeg; oi < oend; ++oi) {
      const uint32_t c = occ_cls[oi];
      const uint32_t w = cl_wt[c];
      const uint32_t prev = sat_cnt[c];
      const uint32_t beg = cl_off[c];
      const uint32_t end = cl_off[c + 1u];
      sat_cnt[c] = (prev > 0u) ? (prev - 1u) : 0u;
      if (prev == 1u) {
        unsat_pos[c] = unsat_len;
        unsat[unsat_len++] = c;
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t u = cl_lits[k] >> 1;
          score[u] += static_cast<int32_t>(w);
          if (u != flip_v) conf_chg[u] = 1u;
        }
        score[flip_v] += static_cast<int32_t>(w);
      } else if (prev == 2u) {
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t lit = cl_lits[k];
          const uint32_t u = lit >> 1;
          if (u != flip_v) conf_chg[u] = 1u;
          if (lit_true(assign, lit)) {
            score[u] -= static_cast<int32_t>(w);
          }
        }
      }
    }

    // Clauses where new_lit became TRUE.
    const uint32_t nbeg = occ_off[new_lit];
    const uint32_t nend = occ_off[new_lit + 1u];
    for (uint32_t ni = nbeg; ni < nend; ++ni) {
      const uint32_t c = occ_cls[ni];
      const uint32_t w = cl_wt[c];
      const uint32_t prev = sat_cnt[c];
      const uint32_t beg = cl_off[c];
      const uint32_t end = cl_off[c + 1u];
      sat_cnt[c] = prev + 1u;
      if (prev == 0u) {
        const uint32_t up = unsat_pos[c];
        if (up < unsat_len) {
          const uint32_t last_c = unsat[--unsat_len];
          unsat[up] = last_c;
          unsat_pos[last_c] = up;
          unsat_pos[c] = 0xFFFFFFFFu;
        }
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t u = cl_lits[k] >> 1;
          score[u] -= static_cast<int32_t>(w);
          if (u != flip_v) conf_chg[u] = 1u;
        }
        score[flip_v] -= static_cast<int32_t>(w);
      } else if (prev == 1u) {
        for (uint32_t k = beg; k < end; ++k) {
          const uint32_t lit = cl_lits[k];
          const uint32_t u = lit >> 1;
          if (u != flip_v) conf_chg[u] = 1u;
          if (lit != new_lit && lit_true(assign, lit)) {
            score[u] += static_cast<int32_t>(w);
          }
        }
      }
    }

    if (unsat_len < best_unsat) {
      best_unsat = unsat_len;
      for (uint32_t v = 0u; v < n_vars; ++v) best_assign[v] = assign[v];
      if (best_unsat == 0u) break;
    }
  }

  // Emit VSO1 output record.
  auto out_hdr = mem.mut_span<uint32_t>(out_off, 4u);
  auto out_asgn = mem.mut_span<int8_t>(out_off + 16u, n_vars);
  if (out_hdr.size() < 4u || out_asgn.size() < n_vars) return 0u;
  out_hdr[0] = kVso1Magic;
  out_hdr[1] = (best_unsat == 0u) ? 1u : 2u;
  out_hdr[2] = n_vars;
  out_hdr[3] = best_unsat;
  for (uint32_t v = 0u; v < n_vars; ++v) {
    out_asgn[v] = (best_assign[v] != 0u) ? static_cast<int8_t>(1) : static_cast<int8_t>(-1);
  }
  return 16u + n_vars;
}

}  // namespace vsls
