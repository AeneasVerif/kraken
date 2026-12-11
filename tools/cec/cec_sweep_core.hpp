#pragma once
// Shared simulation, CEX verification, signature hashing, cone extraction, and
// CDCL equivalence-checking helpers for cec_sweep_gen, cec_hyb_gen, and cec_art_pre.

#include "cec_cdcl.hpp"
#include "cec_wire.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cec_tools {

inline uint64_t splitmix64(uint64_t& x) {
  uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

inline std::vector<uint32_t> pack_pi_cex(uint32_t n_pi,
                                         const std::vector<uint8_t>& pi_bits) {
  const uint32_t nw = std::max(1u, (n_pi + 31u) / 32u);
  std::vector<uint32_t> words(nw, 0u);
  for (uint32_t k = 0; k < n_pi; ++k) {
    if (pi_bits[k]) {
      words[k >> 5] |= (1u << (k & 31u));
    }
  }
  return words;
}

inline bool verify_cex_on_orig(const CecProb& prob,
                               const std::vector<uint8_t>& pi_bits) {
  std::vector<uint8_t> ev(prob.orig_len(), 0u);
  for (uint32_t i = 0; i < prob.n_pi; ++i) {
    ev[i + 1u] = pi_bits[i] ? 1u : 0u;
  }
  for (uint32_t i = 0; i < prob.n_gates; ++i) {
    const auto [l0, l1] = prob.gates[i];
    const uint8_t v0 = ev[l0 >> 1] ^ static_cast<uint8_t>(l0 & 1u);
    const uint8_t v1 = ev[l1 >> 1] ^ static_cast<uint8_t>(l1 & 1u);
    ev[prob.n_pi + 1u + i] = v0 & v1;
  }
  for (const auto [ol, or_] : prob.outs) {
    const uint8_t vl = ev[ol >> 1] ^ static_cast<uint8_t>(ol & 1u);
    const uint8_t vr = ev[or_ >> 1] ^ static_cast<uint8_t>(or_ & 1u);
    if (vl != vr) return true;
  }
  return false;
}

inline bool verify_cex_batch_on_orig(const CecProb& prob,
                                     const std::vector<uint64_t>& pi_words,
                                     uint32_t n_pats,
                                     std::vector<uint64_t>& eval_buf,
                                     std::vector<uint8_t>& out_pi_bits) {
  if (n_pats == 0u) return false;
  const uint32_t orig_len = prob.orig_len();
  if (eval_buf.size() < orig_len) eval_buf.resize(orig_len, 0ULL);
  eval_buf[0] = 0ULL;
  for (uint32_t i = 0u; i < prob.n_pi; ++i) {
    eval_buf[i + 1u] = pi_words[i];
  }
  for (uint32_t i = 0u; i < prob.n_gates; ++i) {
    const auto [l0, l1] = prob.gates[i];
    const uint64_t m0 = (l0 & 1u) ? ~0ULL : 0ULL;
    const uint64_t m1 = (l1 & 1u) ? ~0ULL : 0ULL;
    eval_buf[prob.n_pi + 1u + i] =
        (eval_buf[l0 >> 1] ^ m0) & (eval_buf[l1 >> 1] ^ m1);
  }
  const uint64_t active_mask =
      (n_pats >= 64u) ? ~0ULL : ((1ULL << n_pats) - 1ULL);
  for (const auto [ol, or_] : prob.outs) {
    const uint64_t m0 = (ol & 1u) ? ~0ULL : 0ULL;
    const uint64_t m1 = (or_ & 1u) ? ~0ULL : 0ULL;
    const uint64_t diff =
        ((eval_buf[ol >> 1] ^ m0) ^ (eval_buf[or_ >> 1] ^ m1)) & active_mask;
    if (diff != 0ULL) {
      const uint32_t bit = static_cast<uint32_t>(std::countr_zero(diff));
      out_pi_bits.assign(prob.n_pi, 0u);
      for (uint32_t k = 0u; k < prob.n_pi; ++k) {
        out_pi_bits[k] = static_cast<uint8_t>((pi_words[k] >> bit) & 1ULL);
      }
      return true;
    }
  }
  return false;
}

inline void fill_pi_pattern_words(uint64_t* base, uint32_t row_stride,
                                   uint32_t n_pi, uint32_t sim_words,
                                   uint64_t seed) {
  // Word 0: pat 0 = all-0, pat 1 = all-1, pats 2..63 = walking-1 + random.
  // Word 1: walking-1 on PIs 62..125 + random.
  // Words 2..W-1: mixed 50% and biased densities so wide-fanin gates distinguish cleanly.
  uint64_t rng = seed;
  for (uint32_t k = 0; k < n_pi; ++k) {
    uint64_t* row = &base[static_cast<size_t>(k + 1u) * row_stride];
    for (uint32_t w = 0; w < sim_words; ++w) {
      uint64_t v = splitmix64(rng);
      if (w == 0u) {
        v = (v & ~1ULL) | 2ULL;
      } else if (w >= 2u) {
        const uint32_t kind = (w - 2u) % 7u;
        if (kind == 1u) v |= splitmix64(rng);
        else if (kind == 2u) v &= splitmix64(rng);
        else if (kind == 3u) v |= splitmix64(rng) | splitmix64(rng);
        else if (kind == 4u) v &= splitmix64(rng) & splitmix64(rng);
        else if (kind == 5u) v |= splitmix64(rng) | splitmix64(rng) | splitmix64(rng);
        else if (kind == 6u) v &= splitmix64(rng) & splitmix64(rng) & splitmix64(rng);
      }
      row[w] = v;
    }
  }
  const uint32_t walk0 = std::min(n_pi, 62u);
  for (uint32_t k = 0; k < walk0; ++k) {
    const uint32_t p = 2u + k;
    for (uint32_t j = 0; j < walk0; ++j) {
      uint64_t* rj = &base[static_cast<size_t>(j + 1u) * row_stride];
      if (j == k) rj[0] |= (1ULL << p);
      else rj[0] &= ~(1ULL << p);
    }
  }
  if (sim_words > 1u && n_pi > 62u) {
    const uint32_t walk1 = std::min(n_pi, 126u);
    for (uint32_t k = 62u; k < walk1; ++k) {
      const uint32_t p = k - 62u;
      for (uint32_t j = 62u; j < walk1; ++j) {
        uint64_t* rj = &base[static_cast<size_t>(j + 1u) * row_stride];
        if (j == k) rj[1] |= (1ULL << p);
        else rj[1] &= ~(1ULL << p);
      }
    }
  }
}

// Fast 64-bit bit-parallel simulation on `orig` AIG.
// Pattern 0 is always all-0 (used for deterministic phase normalization).
inline bool run_initial_sim(const CecProb& prob, uint32_t W, uint64_t seed,
                            std::vector<uint64_t>& orig_sim,
                            std::vector<uint32_t>& out_cex_words) {
  const uint32_t orig_len = prob.orig_len();
  orig_sim.assign(static_cast<size_t>(orig_len) * W, 0ULL);

  if (prob.n_pi <= 9u &&
      (static_cast<uint64_t>(1u) << prob.n_pi) <= static_cast<uint64_t>(W) * 64ULL) {
    const uint32_t total_pats = 1u << prob.n_pi;
    for (uint32_t k = 0; k < prob.n_pi; ++k) {
      uint64_t* row = &orig_sim[static_cast<size_t>(k + 1u) * W];
      for (uint32_t m = 0; m < total_pats; ++m) {
        if ((m >> k) & 1u) {
          row[m >> 6] |= (1ULL << (m & 63u));
        }
      }
    }
  } else {
    fill_pi_pattern_words(orig_sim.data(), W, prob.n_pi, W, seed);
  }

  for (uint32_t g = 0; g < prob.n_gates; ++g) {
    const uint32_t nd = prob.n_pi + 1u + g;
    const auto [l0, l1] = prob.gates[g];
    const uint64_t* a = &orig_sim[static_cast<size_t>(l0 >> 1) * W];
    const uint64_t* b = &orig_sim[static_cast<size_t>(l1 >> 1) * W];
    uint64_t* dst = &orig_sim[static_cast<size_t>(nd) * W];
    const uint64_t m0 = (l0 & 1u) ? ~0ULL : 0ULL;
    const uint64_t m1 = (l1 & 1u) ? ~0ULL : 0ULL;
    for (uint32_t w = 0; w < W; ++w) {
      dst[w] = (a[w] ^ m0) & (b[w] ^ m1);
    }
  }

  const uint64_t last_mask =
      (prob.n_pi < 6u) ? ((1ULL << (1u << prob.n_pi)) - 1ULL) : ~0ULL;

  for (const auto [ol, or_] : prob.outs) {
    const uint64_t* a = &orig_sim[static_cast<size_t>(ol >> 1) * W];
    const uint64_t* b = &orig_sim[static_cast<size_t>(or_ >> 1) * W];
    const uint64_t m0 = (ol & 1u) ? ~0ULL : 0ULL;
    const uint64_t m1 = (or_ & 1u) ? ~0ULL : 0ULL;
    for (uint32_t w = 0; w < W; ++w) {
      uint64_t diff = (a[w] ^ m0) ^ (b[w] ^ m1);
      if (w + 1u == W) diff &= last_mask;
      if (diff != 0ULL) {
        const uint32_t bit = static_cast<uint32_t>(std::countr_zero(diff));
        std::vector<uint8_t> pi_bits(prob.n_pi, 0u);
        for (uint32_t k = 0; k < prob.n_pi; ++k) {
          pi_bits[k] = static_cast<uint8_t>(
              (orig_sim[static_cast<size_t>(k + 1u) * W + w] >> bit) & 1ULL);
        }
        out_cex_words = pack_pi_cex(prob.n_pi, pi_bits);
        return true;
      }
    }
  }
  return false;
}

struct SigKey {
  uint64_t w[8];
  bool operator==(const SigKey& o) const {
    return std::memcmp(w, o.w, sizeof(w)) == 0;
  }
};

struct SigKeyHash {
  size_t operator()(const SigKey& k) const {
    uint64_t h = 0x517cc1b727220a95ULL;
    for (uint64_t v : k.w) {
      h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return static_cast<size_t>(h);
  }
};

// Bit-parallel simulation table over `WorkingAig` nodes (`stride` 64-bit words,
// up to 16 words = 1024 bits; first `sig_words <= 8` index `SigKey`).
struct SimTable {
  uint32_t stride = 8u;
  uint32_t sig_words = 8u;
  std::vector<uint64_t> data;

  void init(uint32_t n_pi, uint32_t sim_words,
            const std::vector<uint64_t>* orig_sim, uint32_t orig_stride) {
    stride = std::min(std::max(sim_words, 1u), 16u);
    sig_words = std::min(stride, 8u);
    data.assign(static_cast<size_t>(n_pi + 1u) * stride, 0ULL);
    if (orig_sim != nullptr && orig_stride > 0u &&
        orig_sim->size() >= static_cast<size_t>(n_pi + 1u) * orig_stride) {
      const uint32_t copy_w = std::min(stride, orig_stride);
      for (uint32_t i = 1u; i <= n_pi; ++i) {
        const uint64_t* src = &(*orig_sim)[static_cast<size_t>(i) * orig_stride];
        uint64_t* dst = &data[static_cast<size_t>(i) * stride];
        for (uint32_t w = 0u; w < copy_w; ++w) dst[w] = src[w];
      }
      return;
    }
    fill_pi_pattern_words(data.data(), stride, n_pi, stride, 0x5EED2026ULL);
  }

  void ensure(uint32_t nid) {
    const size_t need = static_cast<size_t>(nid + 1u) * stride;
    if (data.size() < need) data.resize(need, 0ULL);
  }

  void append(uint32_t nid, uint32_t l, uint32_t r) {
    ensure(nid);
    const uint64_t ml = (l & 1u) ? ~0ULL : 0ULL;
    const uint64_t mr = (r & 1u) ? ~0ULL : 0ULL;
    const uint64_t* sl = &data[static_cast<size_t>(l >> 1) * stride];
    const uint64_t* sr = &data[static_cast<size_t>(r >> 1) * stride];
    uint64_t* dst = &data[static_cast<size_t>(nid) * stride];
    for (uint32_t w = 0u; w < stride; ++w) {
      dst[w] = (sl[w] ^ ml) & (sr[w] ^ mr);
    }
  }

  SigKey norm_key(uint32_t lit, uint32_t& out_pol) const {
    const uint32_t nd = lit >> 1;
    const uint64_t* row = &data[static_cast<size_t>(nd) * stride];
    const uint32_t p0 = static_cast<uint32_t>(row[0] & 1ULL);
    out_pol = (lit & 1u) ^ p0;
    const uint64_t flip = out_pol ? ~0ULL : 0ULL;
    SigKey k{};
    for (uint32_t w = 0u; w < sig_words; ++w) k.w[w] = row[w] ^ flip;
    return k;
  }

  bool extra_words_match(uint32_t lit_a, uint32_t lit_b) const {
    if (stride <= 8u) return true;
    const uint64_t* ra = &data[static_cast<size_t>(lit_a >> 1) * stride];
    const uint64_t* rb = &data[static_cast<size_t>(lit_b >> 1) * stride];
    const uint64_t ma = (lit_a & 1u) ? ~0ULL : 0ULL;
    const uint64_t mb = (lit_b & 1u) ? ~0ULL : 0ULL;
    for (uint32_t w = 8u; w < stride; ++w) {
      if ((ra[w] ^ ma) != (rb[w] ^ mb)) return false;
    }
    return true;
  }
};

// 256-bit counterexample tracker: words 0..2 retain the first 192 CEXs
// permanently, word 3 cycles slots 192..255. Batches `WorkingAig` re-evaluation
// after the first 8 immediate CEXs so repeated SAT failures stay O(1) per gate.
struct CexSimState {
  static constexpr uint32_t kWords = 4u;
  uint32_t n_pi = 0u;
  uint32_t slot = 0u;
  uint32_t pending = 0u;
  std::array<uint64_t, kWords> mask{};
  std::array<uint64_t, kWords> dirty_bits{};
  std::vector<std::array<uint64_t, kWords>> sim;

  void init(uint32_t num_pi) {
    n_pi = num_pi;
    slot = 0u;
    pending = 0u;
    mask.fill(0ULL);
    dirty_bits.fill(0ULL);
    sim.assign(n_pi + 1u, std::array<uint64_t, kWords>{});
  }

  bool active() const {
    return (mask[0] | mask[1] | mask[2] | mask[3]) != 0ULL;
  }

  void ensure_gate(uint32_t nid, uint32_t l, uint32_t r) {
    if (sim.size() < static_cast<size_t>(nid) + 1u) {
      sim.resize(static_cast<size_t>(nid) + 1u, std::array<uint64_t, kWords>{});
    }
    if (active()) {
      const auto& sl = sim[l >> 1];
      const auto& sr = sim[r >> 1];
      auto& dst = sim[nid];
      for (uint32_t w = 0u; w < kWords; ++w) {
        const uint64_t ml = (l & 1u) ? mask[w] : 0ULL;
        const uint64_t mr = (r & 1u) ? mask[w] : 0ULL;
        dst[w] = (sl[w] ^ ml) & (sr[w] ^ mr);
      }
    }
  }

  void record(const WorkingAig& waig, const std::vector<uint8_t>& pi_bits) {
    const uint32_t wi = (slot < 192u) ? (slot >> 6) : 3u;
    const uint32_t b = slot & 63u;
    ++slot;
    const uint64_t bit = 1ULL << b;
    dirty_bits[wi] |= bit;
    sim[0][wi] &= ~bit;
    for (uint32_t i = 0u; i < n_pi; ++i) {
      if (pi_bits[i]) sim[i + 1u][wi] |= bit;
      else sim[i + 1u][wi] &= ~bit;
    }
    ++pending;
    if (slot <= 8u || pending >= 32u) {
      flush(waig);
    }
  }

  void flush(const WorkingAig& waig) {
    if (pending == 0u) return;
    const uint32_t wlen = waig.new_len();
    if (sim.size() < wlen) {
      sim.resize(wlen, std::array<uint64_t, kWords>{});
    }
    for (uint32_t w = 0u; w < kWords; ++w) {
      const uint64_t db = dirty_bits[w];
      if (db == 0ULL) continue;
      mask[w] |= db;
      const uint64_t keep = ~db;
      for (uint32_t nid = n_pi + 1u; nid < wlen; ++nid) {
        const auto [l0, l1] = waig.gate(nid);
        const uint64_t v0 = sim[l0 >> 1][w] ^ ((l0 & 1u) ? ~0ULL : 0ULL);
        const uint64_t v1 = sim[l1 >> 1][w] ^ ((l1 & 1u) ? ~0ULL : 0ULL);
        sim[nid][w] = (sim[nid][w] & keep) | (v0 & v1 & db);
      }
      dirty_bits[w] = 0ULL;
    }
    pending = 0u;
  }

  bool mismatch(uint32_t a, uint32_t b) const {
    const uint32_t na = a >> 1;
    const uint32_t nb = b >> 1;
    if (na >= sim.size() || nb >= sim.size()) return false;
    const uint32_t pa = a & 1u;
    const uint32_t pb = b & 1u;
    for (uint32_t w = 0u; w < kWords; ++w) {
      const uint64_t m = mask[w];
      if (m == 0ULL) continue;
      const uint64_t va = sim[na][w] ^ (pa ? m : 0ULL);
      const uint64_t vb = sim[nb][w] ^ (pb ? m : 0ULL);
      if (va != vb) return true;
    }
    return false;
  }
};

// Batches `verify_cex_on_orig` up to 64 CEXs per full original-AIG evaluation.
struct PendingOrigCexBatch {
  uint32_t n_pi = 0u;
  uint32_t total_seen = 0u;
  uint32_t cnt = 0u;
  std::vector<uint64_t> pi_words;
  std::vector<uint64_t> eval_buf;

  void init(uint32_t num_pi) {
    n_pi = num_pi;
    total_seen = 0u;
    cnt = 0u;
    pi_words.assign(n_pi, 0ULL);
  }

  bool push_and_maybe_verify(const CecProb& prob,
                             const std::vector<uint8_t>& pi_bits,
                             std::vector<uint8_t>& hit_pi_bits) {
    ++total_seen;
    if (total_seen <= 4u && cnt == 0u) {
      if (verify_cex_on_orig(prob, pi_bits)) {
        hit_pi_bits = pi_bits;
        return true;
      }
      return false;
    }
    const uint64_t bit = 1ULL << cnt;
    for (uint32_t k = 0u; k < n_pi; ++k) {
      if (pi_bits[k]) pi_words[k] |= bit;
    }
    ++cnt;
    if (cnt >= 64u) return flush(prob, hit_pi_bits);
    return false;
  }

  bool flush(const CecProb& prob, std::vector<uint8_t>& hit_pi_bits) {
    if (cnt == 0u) return false;
    const uint32_t n = cnt;
    cnt = 0u;
    const bool hit =
        verify_cex_batch_on_orig(prob, pi_words, n, eval_buf, hit_pi_bits);
    std::fill(pi_words.begin(), pi_words.end(), 0ULL);
    return hit;
  }
};

// Reusable scratch state for fast O(|cone|) extraction and zero-alloc CDCL solving.
struct ConeScratch {
  std::vector<uint32_t> stamp0;
  std::vector<uint32_t> n2l;
  std::vector<uint32_t> heap;
  std::vector<uint32_t> q;
  std::vector<uint32_t> l2n;
  std::vector<uint32_t> cone_buf;
  CdclSolver solver;
  uint32_t cur_stamp = 4u;

  void ensure(uint32_t n) {
    if (stamp0.size() < n) {
      stamp0.resize(n, 0u);
      n2l.resize(n, kCecNone);
    }
  }

  uint32_t next_stamp_base(uint32_t n) {
    ensure(n);
    if (cur_stamp >= 0xFFFFFFF0u) {
      std::fill(stamp0.begin(), stamp0.end(), 0u);
      cur_stamp = 4u;
    } else {
      cur_stamp += 4u;
    }
    return cur_stamp;
  }

  // Extract sorted gate IDs in cone of {lhs, rhs}.
  // If `stop_shared` is true, walks descending topological node IDs and stops at shared
  // nodes (O(|cone| log |cone|) instead of O(|COI|)).
  // If `max_gates > 0` and cone exceeds `max_gates`, bounds the cut at `max_gates`.
  void extract(const WorkingAig& waig, uint32_t lhs, uint32_t rhs,
               bool stop_shared, uint32_t max_gates,
               std::vector<uint32_t>& out_cone, bool& has_internal_cut) {
    const uint32_t sbase = next_stamp_base(waig.new_len());
    out_cone.clear();
    has_internal_cut = false;
    const uint32_t n_pi = waig.n_pi;

    if (stop_shared) {
      auto get_side = [&](uint32_t nd) -> uint32_t {
        const uint32_t v = stamp0[nd];
        return (v >= sbase && v < sbase + 4u) ? (v - sbase) : 0u;
      };
      heap.clear();
      auto push_side = [&](uint32_t nd, uint32_t mask) {
        if (nd > n_pi) {
          const uint32_t prev = get_side(nd);
          stamp0[nd] = sbase + (prev | mask);
          if (prev == 0u) {
            heap.push_back(nd);
            std::push_heap(heap.begin(), heap.end());
          }
        }
      };
      push_side(lhs >> 1, 1u);
      push_side(rhs >> 1, 2u);
      while (!heap.empty()) {
        std::pop_heap(heap.begin(), heap.end());
        const uint32_t nd = heap.back();
        heap.pop_back();
        const uint32_t side = get_side(nd);
        if (side == 3u) {
          has_internal_cut = true;
          continue;
        }
        out_cone.push_back(nd);
        if (max_gates > 0u && out_cone.size() >= max_gates) {
          has_internal_cut = true;
          break;
        }
        const auto [l0, l1] = waig.gate(nd);
        push_side(l0 >> 1, side);
        push_side(l1 >> 1, side);
      }
      std::reverse(out_cone.begin(), out_cone.end());
      return;
    }

    q.clear();
    size_t qh = 0;
    auto push_bfs = [&](uint32_t nd) {
      if (nd > n_pi && stamp0[nd] != sbase) {
        stamp0[nd] = sbase;
        q.push_back(nd);
      }
    };
    push_bfs(lhs >> 1);
    if (rhs >= 2u) push_bfs(rhs >> 1);
    while (qh < q.size()) {
      if (max_gates > 0u && q.size() >= max_gates) {
        has_internal_cut = true;
        break;
      }
      const uint32_t nd = q[qh++];
      const auto [l0, l1] = waig.gate(nd);
      push_bfs(l0 >> 1);
      push_bfs(l1 >> 1);
    }
    if (qh < q.size()) has_internal_cut = true;
    out_cone.assign(q.begin(), q.end());
    std::sort(out_cone.begin(), out_cone.end());
  }
};

struct VerifyResult {
  SatStatus status = SatStatus::Unknown;
  bool has_cex = false;
  std::vector<uint32_t> cone;
  std::vector<uint8_t> pi_bits;
};

inline VerifyResult solve_cone_with_core(const WorkingAig& waig,
                                         ConeScratch& scratch,
                                         const std::vector<uint32_t>& cone,
                                         uint32_t lhs,
                                         uint32_t rhs,
                                         bool has_internal_cut,
                                         uint64_t conflict_budget) {
  VerifyResult res;
  if (lhs == rhs) {
    res.status = SatStatus::Unsat;
    return res;
  }
  if (lhs == (rhs ^ 1u)) {
    res.status = SatStatus::Sat;
    res.has_cex = true;
    res.pi_bits.assign(waig.n_pi, 0u);
    return res;
  }

  scratch.ensure(waig.new_len());
  uint32_t nv = 0;
  auto& l2n = scratch.l2n;
  l2n.clear();
  auto map_local = [&](uint32_t lit) -> uint32_t {
    const uint32_t nd = lit >> 1;
    uint32_t v = scratch.n2l[nd];
    if (v == kCecNone) {
      v = nv++;
      scratch.n2l[nd] = v;
      l2n.push_back(nd);
    }
    return (v << 1) | (lit & 1u);
  };

  for (uint32_t nd : cone) map_local(nd << 1);
  for (uint32_t nd : cone) {
    const auto [l0, l1] = waig.gate(nd);
    map_local(l0);
    map_local(l1);
  }
  uint32_t a = lhs;
  uint32_t b = rhs;
  if (a < 2u) std::swap(a, b);
  const uint32_t tl = map_local(a);
  const uint32_t rl = (b >= 2u) ? map_local(b) : 0u;

  CdclSolver& solver = scratch.solver;
  solver.init(nv);
  const uint32_t nc = static_cast<uint32_t>(cone.size());
  solver.reserve_clauses(3u * nc + 2u, 7u * nc + 4u);
  for (uint32_t nd : cone) {
    const auto [l0, l1] = waig.gate(nd);
    const uint32_t vo = scratch.n2l[nd] << 1;
    const uint32_t va = (scratch.n2l[l0 >> 1] << 1) | (l0 & 1u);
    const uint32_t vb = (scratch.n2l[l1 >> 1] << 1) | (l1 & 1u);
    solver.add_clause_2(vo ^ 1u, va);
    solver.add_clause_2(vo ^ 1u, vb);
    solver.add_clause_3(vo, va ^ 1u, vb ^ 1u);
  }
  if (b <= 1u) {
    solver.add_clause({tl ^ (b & 1u)});
  } else {
    solver.add_clause({tl, rl});
    solver.add_clause({tl ^ 1u, rl ^ 1u});
  }

  const SatStatus st = solver.solve(conflict_budget);
  res.status = st;
  if (st == SatStatus::Unsat) {
    const std::vector<uint8_t> used = solver.extract_unsat_core();
    res.cone.reserve(cone.size());
    for (size_t i = 0; i < cone.size(); ++i) {
      const size_t base = 3u * i;
      if ((base + 2u < used.size()) &&
          (used[base] || used[base + 1u] || used[base + 2u])) {
        res.cone.push_back(cone[i]);
      }
    }
  } else if (st == SatStatus::Sat && !has_internal_cut) {
    bool pure_pi = true;
    for (uint32_t v = static_cast<uint32_t>(cone.size()); v < nv; ++v) {
      if (l2n[v] > waig.n_pi) {
        pure_pi = false;
        break;
      }
    }
    if (pure_pi) {
      res.has_cex = true;
      res.pi_bits.assign(waig.n_pi, 0u);
      for (uint32_t v = static_cast<uint32_t>(cone.size()); v < nv; ++v) {
        const uint32_t nd = l2n[v];
        if (nd >= 1u && nd <= waig.n_pi && solver.var_value(v) > 0) {
          res.pi_bits[nd - 1u] = 1u;
        }
      }
    } else {
      res.status = SatStatus::Unknown;
    }
  } else if (st == SatStatus::Sat) {
    res.status = SatStatus::Unknown;
  }

  for (uint32_t nd : l2n) scratch.n2l[nd] = kCecNone;
  return res;
}

inline VerifyResult verify_equiv_sat(const WorkingAig& waig, ConeScratch& scratch,
                                     uint32_t lhs, uint32_t rhs,
                                     uint32_t cut_limit, uint64_t conflict_budget,
                                     bool allow_full_coi_fallback = true) {
  if (lhs == rhs) return {SatStatus::Unsat, false, {}, {}};
  if (lhs == (rhs ^ 1u)) {
    return {SatStatus::Sat, true, {}, std::vector<uint8_t>(waig.n_pi, 0u)};
  }
  auto& cone = scratch.cone_buf;
  bool has_cut = false;
  scratch.extract(waig, lhs, rhs, /*stop_shared=*/true, cut_limit, cone, has_cut);
  auto r1 = solve_cone_with_core(waig, scratch, cone, lhs, rhs, has_cut,
                                 std::min<uint64_t>(conflict_budget, 2000ULL));
  if (r1.status == SatStatus::Unsat || r1.status == SatStatus::Sat) {
    return r1;
  }
  if (!allow_full_coi_fallback || (!has_cut && conflict_budget <= 2000ULL)) {
    return r1;
  }
  scratch.extract(waig, lhs, rhs, /*stop_shared=*/false, 0u, cone, has_cut);
  return solve_cone_with_core(waig, scratch, cone, lhs, rhs, false, conflict_budget);
}

struct OutDischargeOpts {
  uint32_t jobs = 1u;
  uint32_t sim_max_cut = 0u;
  uint32_t sat_flags = 0u;
  uint32_t cut_limit = 8192u;
  uint64_t out_budget = 200000ULL;
  bool allow_full_coi_fallback = true;
  bool art_small_full_fallback = false;
  bool early_stop_art_unknown = false;
  uint32_t total_unknown_sat = 0u;
};

struct OutSolveWork {
  bool used_sim = false;
  bool sim_proved = false;
  bool sim_cex = false;
  std::vector<uint32_t> cut_nodes;
  std::vector<uint32_t> cone_nodes;
  VerifyResult sat;
  std::vector<uint8_t> sim_pi_bits;
};

inline OutSolveWork solve_single_output_pair(const WorkingAig& waig,
                                             ConeScratch& scratch,
                                             SimCutScratch& sim_scratch,
                                             uint32_t nl, uint32_t nr,
                                             const OutDischargeOpts& opts) {
  OutSolveWork w;
  if (opts.sim_max_cut > 0u) {
    const auto sres = verify_equiv_sim(waig, sim_scratch, nl, nr, opts.sim_max_cut);
    if (sres.status == SimCutStatus::CexPi) {
      w.used_sim = true;
      w.sim_cex = true;
      w.sim_pi_bits = sres.pi_bits;
      return w;
    }
    if (sres.status == SimCutStatus::Proved) {
      w.used_sim = true;
      w.sim_proved = true;
      w.cut_nodes = sres.cut_nodes;
      w.cone_nodes = sres.cone_nodes;
      return w;
    }
  }
  w.sat = verify_equiv_sat(waig, scratch, nl, nr, opts.cut_limit,
                           opts.out_budget, opts.allow_full_coi_fallback);
  if (w.sat.status == SatStatus::Unknown && opts.art_small_full_fallback) {
    bool hit_lim = false;
    scratch.extract(waig, nl, nr, /*stop_shared=*/false, 4096u,
                    scratch.cone_buf, hit_lim);
    if (!hit_lim) {
      w.sat = solve_cone_with_core(waig, scratch, scratch.cone_buf, nl, nr, false,
                                   std::min<uint64_t>(opts.out_budget, 1000ULL));
    }
  }
  return w;
}

// Discharges unresolved miter outputs sequentially or in parallel (`opts.jobs`),
// preserving deterministic CEH2 replay order and verifying CEXs in batches.
inline bool discharge_outputs(const CecProb& prob, const WorkingAig& waig,
                              ConeScratch& scratch, SimCutScratch& sim_scratch,
                              std::vector<uint32_t>& subst, Ceh2Writer& writer,
                              uint32_t& merges_out, const OutDischargeOpts& opts,
                              std::vector<uint32_t>* out_unresolved,
                              std::string& sat_status_out) {
  std::vector<uint32_t> cands;
  for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
    const auto [ol, or_] = prob.outs[idx];
    const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
    const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
    if (nl != nr) cands.push_back(idx);
  }
  if (cands.empty()) return false;

  PendingOrigCexBatch cex_batch;
  cex_batch.init(prob.n_pi);
  std::vector<uint8_t> hit_pi;

  auto record_sat_cex = [&](const std::vector<uint8_t>& pi_bits) -> bool {
    if (cex_batch.push_and_maybe_verify(prob, pi_bits, hit_pi)) {
      writer.clear();
      writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
      sat_status_out = "SAT_OUTPUT";
      return true;
    }
    return false;
  };

  auto apply_work = [&](uint32_t idx, uint32_t ol, uint32_t or_,
                        const OutSolveWork& w) -> bool {
    if (w.sim_cex) {
      return record_sat_cex(w.sim_pi_bits);
    }
    if (w.sim_proved) {
      const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
      const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
      if ((ol >> 1) > prob.n_pi) {
        const uint32_t tgt = ol >> 1;
        const uint32_t rw = nr ^ (ol & 1u);
        writer.add_equiv_sim(tgt, rw, 0u, w.cut_nodes, w.cone_nodes);
        subst[tgt] = rw;
        ++merges_out;
      } else if ((or_ >> 1) > prob.n_pi) {
        const uint32_t tgt = or_ >> 1;
        const uint32_t rw = nl ^ (or_ & 1u);
        writer.add_equiv_sim(tgt, rw, 0u, w.cut_nodes, w.cone_nodes);
        subst[tgt] = rw;
        ++merges_out;
      }
      return false;
    }
    if (w.sat.status == SatStatus::Sat && w.sat.has_cex) {
      return record_sat_cex(w.sat.pi_bits);
    }
    if (w.sat.status == SatStatus::Unsat) {
      const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
      const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
      if ((ol >> 1) > prob.n_pi) {
        const uint32_t tgt = ol >> 1;
        const uint32_t rw = nr ^ (ol & 1u);
        writer.add_equiv_sat(tgt, rw, opts.sat_flags, w.sat.cone);
        subst[tgt] = rw;
        ++merges_out;
      } else if ((or_ >> 1) > prob.n_pi) {
        const uint32_t tgt = or_ >> 1;
        const uint32_t rw = nl ^ (or_ & 1u);
        writer.add_equiv_sat(tgt, rw, opts.sat_flags, w.sat.cone);
        subst[tgt] = rw;
        ++merges_out;
      }
    } else if (out_unresolved != nullptr) {
      out_unresolved->push_back(idx);
    }
    return false;
  };

  if (!opts.early_stop_art_unknown && opts.jobs > 1u && cands.size() >= 8u) {
    struct Snap {
      uint32_t idx, ol, or_, nl, nr;
    };
    std::vector<Snap> snaps;
    snaps.reserve(cands.size());
    for (uint32_t idx : cands) {
      const auto [ol, or_] = prob.outs[idx];
      snaps.push_back({idx, ol, or_, subst[ol >> 1] ^ (ol & 1u),
                       subst[or_ >> 1] ^ (or_ & 1u)});
    }
    std::vector<OutSolveWork> works(snaps.size());
    std::atomic<size_t> next_task{0u};
    const uint32_t n_thr =
        std::min<uint32_t>(opts.jobs, static_cast<uint32_t>(snaps.size() / 4u + 1u));
    std::vector<std::thread> workers;
    workers.reserve(n_thr);
    for (uint32_t t = 0u; t < n_thr; ++t) {
      workers.emplace_back([&]() {
        ConeScratch t_scratch;
        SimCutScratch t_sim;
        for (;;) {
          const size_t k = next_task.fetch_add(1u, std::memory_order_relaxed);
          if (k >= snaps.size()) break;
          works[k] = solve_single_output_pair(waig, t_scratch, t_sim,
                                              snaps[k].nl, snaps[k].nr, opts);
        }
      });
    }
    for (auto& th : workers) th.join();

    for (size_t k = 0u; k < snaps.size(); ++k) {
      const auto& s = snaps[k];
      const uint32_t cur_nl = subst[s.ol >> 1] ^ (s.ol & 1u);
      const uint32_t cur_nr = subst[s.or_ >> 1] ^ (s.or_ & 1u);
      if (cur_nl == cur_nr) continue;
      if (cur_nl == s.nl && cur_nr == s.nr) {
        if (apply_work(s.idx, s.ol, s.or_, works[k])) return true;
      } else {
        OutSolveWork w = solve_single_output_pair(waig, scratch, sim_scratch,
                                                  cur_nl, cur_nr, opts);
        if (apply_work(s.idx, s.ol, s.or_, w)) return true;
      }
    }
    if (cex_batch.flush(prob, hit_pi)) {
      writer.clear();
      writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
      sat_status_out = "SAT_OUTPUT";
      return true;
    }
    return false;
  }

  uint32_t out_unknown_cnt = 0u;
  for (uint32_t idx : cands) {
    const auto [ol, or_] = prob.outs[idx];
    const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
    const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
    if (nl == nr) continue;
    if (opts.early_stop_art_unknown && opts.total_unknown_sat >= 8u &&
        out_unknown_cnt >= 4u) {
      if (out_unresolved != nullptr) out_unresolved->push_back(idx);
      continue;
    }
    OutSolveWork w = solve_single_output_pair(waig, scratch, sim_scratch, nl, nr, opts);
    if (!w.sim_proved && !w.sim_cex && w.sat.status == SatStatus::Unknown) {
      ++out_unknown_cnt;
    }
    if (apply_work(idx, ol, or_, w)) return true;
  }
  if (cex_batch.flush(prob, hit_pi)) {
    writer.clear();
    writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
    sat_status_out = "SAT_OUTPUT";
    return true;
  }
  return false;
}

inline void seed_sig_map(
    const SimTable& sim_tbl, uint32_t n_pi,
    std::unordered_map<SigKey, std::vector<uint32_t>, SigKeyHash>& sig_map) {
  uint32_t p = 0u;
  sig_map[sim_tbl.norm_key(0u, p)].push_back(0u);
  for (uint32_t i = 1u; i <= n_pi; ++i) {
    const uint32_t lit = 2u * i;
    const SigKey k = sim_tbl.norm_key(lit, p);
    sig_map[k].push_back(lit ^ p);
  }
}

inline void fold_and_solve_final_miter(
    const CecProb& prob, WorkingAig& waig, const std::vector<uint32_t>& subst,
    ConeScratch& scratch, uint64_t out_budget, Ceh2Writer& writer,
    const char* strash_status, const char* sat_status, std::string& status_out) {
  uint32_t acc = 0u;
  for (const auto [ol, or_] : prob.outs) {
    const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
    const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
    acc = waig.aig_or(acc, waig.aig_xor(nl, nr));
  }
  if (acc == 0u) {
    writer.add_output_sat({});
    status_out = strash_status;
    return;
  }
  std::vector<uint32_t> out_cone;
  bool dummy_cut = false;
  scratch.extract(waig, acc, 0u, false, 0u, out_cone, dummy_cut);
  auto final_res = solve_cone_with_core(waig, scratch, out_cone, acc, 0u, false, out_budget);
  if (final_res.status == SatStatus::Sat && final_res.has_cex &&
      verify_cex_on_orig(prob, final_res.pi_bits)) {
    writer.clear();
    writer.add_cex_pi(pack_pi_cex(prob.n_pi, final_res.pi_bits));
    status_out = "SAT_FINAL";
    return;
  }
  if (final_res.status == SatStatus::Unsat) {
    writer.add_output_sat(final_res.cone);
    status_out = sat_status;
    return;
  }
  writer.add_output_sat(out_cone);
  status_out = "UNKNOWN";
}

struct CommonSweepConfig {
  std::string prob_path;
  std::string hints_path;
  std::string mode = "fraig";
  uint64_t seed = 0x5EED2026ULL;
  uint64_t merge_budget = 4000ULL;
  uint64_t out_budget = 200000ULL;
  uint32_t sim_words = 16u;
  uint32_t cut_limit = 8192u;
  uint32_t jobs = 1u;
  bool quiet = false;
};

inline bool parse_u64_arg(const char* s, uint64_t& out) {
  if (!s || !*s || s[0] == '-') return false;
  errno = 0;
  char* end = nullptr;
  const unsigned long long v = std::strtoull(s, &end, 10);
  if (errno != 0 || !end || *end != '\0') return false;
  out = static_cast<uint64_t>(v);
  return true;
}

// Returns: 1 = handled cleanly, 0 = not a common flag, 2 = invalid common option (error printed).
inline int parse_common_sweep_cli_arg(int argc, char** argv, int& i, const char* prog,
                                      CommonSweepConfig& cfg, void (*print_usage)()) {
  const std::string arg = argv[i];
  if (arg == "-q" || arg == "--quiet") {
    cfg.quiet = true;
    return 1;
  }
  if (arg == "--mode" && i + 1 < argc) {
    cfg.mode = argv[++i];
    if (cfg.mode != "fraig" && cfg.mode != "mono" && cfg.mode != "empty") {
      std::cerr << prog << ": unknown --mode '" << cfg.mode << "'\n";
      print_usage();
      return 2;
    }
    return 1;
  }
  if (arg == "--seed" && i + 1 < argc) {
    if (!parse_u64_arg(argv[++i], cfg.seed)) {
      std::cerr << prog << ": invalid --seed\n";
      return 2;
    }
    return 1;
  }
  if (arg == "--sim-words" && i + 1 < argc) {
    uint64_t sw = 0;
    if (!parse_u64_arg(argv[++i], sw) || sw == 0 || sw > 1024ULL) {
      std::cerr << prog << ": --sim-words expects integer in [1, 1024]\n";
      return 2;
    }
    cfg.sim_words = static_cast<uint32_t>(sw);
    return 1;
  }
  if (arg == "--merge-budget" && i + 1 < argc) {
    if (!parse_u64_arg(argv[++i], cfg.merge_budget)) {
      std::cerr << prog << ": invalid --merge-budget\n";
      return 2;
    }
    return 1;
  }
  if (arg == "--out-budget" && i + 1 < argc) {
    if (!parse_u64_arg(argv[++i], cfg.out_budget)) {
      std::cerr << prog << ": invalid --out-budget\n";
      return 2;
    }
    return 1;
  }
  if ((arg == "-j" || arg == "--jobs") && i + 1 < argc) {
    uint64_t jv = 0;
    if (!parse_u64_arg(argv[++i], jv) || jv == 0 || jv > 128ULL) {
      std::cerr << prog << ": -j/--jobs expects integer in [1, 128]\n";
      return 2;
    }
    cfg.jobs = static_cast<uint32_t>(jv);
    return 1;
  }
  return 0;
}

inline int assign_positional_cli_arg(const std::string& arg, const char* prog,
                                     CommonSweepConfig& cfg, void (*print_usage)()) {
  if (!arg.empty() && arg[0] == '-') {
    std::cerr << prog << ": unknown option " << arg << "\n";
    print_usage();
    return 2;
  }
  if (cfg.prob_path.empty()) {
    cfg.prob_path = arg;
  } else if (cfg.hints_path.empty()) {
    cfg.hints_path = arg;
  } else {
    std::cerr << prog << ": unexpected argument " << arg << "\n";
    print_usage();
    return 2;
  }
  return 0;
}

inline void write_ceh2_or_empty(const std::string& mode, const std::string& hints_path,
                                Ceh2Writer& writer) {
  if (mode == "empty") {
    std::ofstream ofs(hints_path, std::ios::binary);
    if (!ofs) throw std::runtime_error("cannot open " + hints_path);
  } else {
    writer.write_file(hints_path);
  }
}

}  // namespace cec_tools
