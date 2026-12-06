#pragma once
// Shared simulation, CEX verification, signature hashing, cone extraction, and
// CDCL equivalence-checking helpers for cec_sweep_gen, cec_hyb_gen, and cec_art_pre.

#include "cec_cdcl.hpp"
#include "cec_wire.hpp"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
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

// Fast 64-bit bit-parallel simulation on `orig` AIG.
// Pattern 0 is always all-0 (used for deterministic phase normalization).
inline bool run_initial_sim(const CecProb& prob, uint32_t W, uint64_t seed,
                            std::vector<uint64_t>& orig_sim,
                            std::vector<uint32_t>& out_cex_words) {
  const uint32_t orig_len = prob.orig_len();
  orig_sim.assign(static_cast<size_t>(orig_len) * W, 0ULL);
  uint64_t rng = seed;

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
    // Word 0: pat 0 = all-0, pat 1 = all-1, pats 2..63 = walking-1 + random.
    // Word 1..W-1: walking-1 on PIs 62..125 + random.
    for (uint32_t k = 0; k < prob.n_pi; ++k) {
      uint64_t* row = &orig_sim[static_cast<size_t>(k + 1u) * W];
      for (uint32_t w = 0; w < W; ++w) {
        uint64_t v = splitmix64(rng);
        if (w == 0) {
          v &= ~1ULL;  // pat 0 = all-0
          v |= 2ULL;   // pat 1 = all-1
        }
        row[w] = v;
      }
    }
    const uint32_t walk0 = std::min(prob.n_pi, 62u);
    for (uint32_t k = 0; k < walk0; ++k) {
      const uint32_t p = 2u + k;
      for (uint32_t j = 0; j < walk0; ++j) {
        uint64_t* rj = &orig_sim[static_cast<size_t>(j + 1u) * W];
        if (j == k) rj[0] |= (1ULL << p);
        else rj[0] &= ~(1ULL << p);
      }
    }
    if (W > 1u && prob.n_pi > 62u) {
      const uint32_t walk1 = std::min(prob.n_pi, 126u);
      for (uint32_t k = 62u; k < walk1; ++k) {
        const uint32_t p = k - 62u;
        for (uint32_t j = 62u; j < walk1; ++j) {
          uint64_t* rj = &orig_sim[static_cast<size_t>(j + 1u) * W];
          if (j == k) rj[1] |= (1ULL << p);
          else rj[1] &= ~(1ULL << p);
        }
      }
    }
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
  uint64_t w[6];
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

// Reusable scratch state for fast O(|cone|) extraction without full-AIG clearing.
struct ConeScratch {
  std::vector<uint32_t> stamp0;
  std::vector<uint32_t> stamp1;
  std::vector<uint32_t> n2l;
  uint32_t cur_stamp = 0;

  void ensure(uint32_t n) {
    if (stamp0.size() < n) {
      stamp0.resize(n, 0u);
      stamp1.resize(n, 0u);
      n2l.resize(n, kCecNone);
    }
  }

  // Extract sorted gate IDs in cone of {lhs, rhs}.
  // If `stop_shared` is true, stops at nodes reachable from both lhs and rhs (except roots).
  // If `max_gates > 0` and cone exceeds `max_gates`, uses a BFS depth-bounded cut.
  void extract(const WorkingAig& waig, uint32_t lhs, uint32_t rhs,
               bool stop_shared, uint32_t max_gates,
               std::vector<uint32_t>& out_cone, bool& has_internal_cut) {
    ensure(waig.new_len());
    out_cone.clear();
    has_internal_cut = false;
    const uint32_t n_pi = waig.n_pi;
    std::vector<uint32_t> stk;

    if (stop_shared) {
      const uint32_t s0 = ++cur_stamp;
      const uint32_t s1 = ++cur_stamp;
      if ((lhs >> 1) > n_pi) {
        stamp0[lhs >> 1] = s0;
        stk.push_back(lhs >> 1);
        while (!stk.empty()) {
          const uint32_t nd = stk.back();
          stk.pop_back();
          const auto [l0, l1] = waig.gate(nd);
          if ((l0 >> 1) > n_pi && stamp0[l0 >> 1] != s0) {
            stamp0[l0 >> 1] = s0;
            stk.push_back(l0 >> 1);
          }
          if ((l1 >> 1) > n_pi && stamp0[l1 >> 1] != s0) {
            stamp0[l1 >> 1] = s0;
            stk.push_back(l1 >> 1);
          }
        }
      }
      if ((rhs >> 1) > n_pi) {
        stamp1[rhs >> 1] = s1;
        stk.push_back(rhs >> 1);
        while (!stk.empty()) {
          const uint32_t nd = stk.back();
          stk.pop_back();
          const auto [l0, l1] = waig.gate(nd);
          if ((l0 >> 1) > n_pi && stamp1[l0 >> 1] != s1) {
            stamp1[l0 >> 1] = s1;
            stk.push_back(l0 >> 1);
          }
          if ((l1 >> 1) > n_pi && stamp1[l1 >> 1] != s1) {
            stamp1[l1 >> 1] = s1;
            stk.push_back(l1 >> 1);
          }
        }
      }
      const uint32_t sv = ++cur_stamp;
      auto push_root = [&](uint32_t lit) {
        const uint32_t nd = lit >> 1;
        if (nd > n_pi && stamp0[nd] != sv) {
          if (stamp0[nd] == s0 && stamp1[nd] == s1) {
            has_internal_cut = true;
            return;
          }
          stamp0[nd] = sv;
          stk.push_back(nd);
        }
      };
      push_root(lhs);
      push_root(rhs);
      while (!stk.empty()) {
        const uint32_t nd = stk.back();
        stk.pop_back();
        out_cone.push_back(nd);
        if (max_gates > 0u && out_cone.size() >= max_gates) {
          has_internal_cut = true;
          break;
        }
        const auto [l0, l1] = waig.gate(nd);
        for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
          if (ch > n_pi) {
            if (stamp0[ch] == s0 && stamp1[ch] == s1) {
              has_internal_cut = true;
            } else if (stamp0[ch] != sv) {
              stamp0[ch] = sv;
              stk.push_back(ch);
            }
          }
        }
      }
      std::sort(out_cone.begin(), out_cone.end());
      return;
    }

    const uint32_t sv = ++cur_stamp;
    std::vector<uint32_t> q;
    size_t qh = 0;
    auto push_bfs = [&](uint32_t nd) {
      if (nd > n_pi && stamp0[nd] != sv) {
        stamp0[nd] = sv;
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
    out_cone = std::move(q);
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
  std::vector<uint32_t> l2n;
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

  CdclSolver solver(nv);
  for (uint32_t nd : cone) {
    const auto [l0, l1] = waig.gate(nd);
    const uint32_t vo = scratch.n2l[nd] << 1;
    const uint32_t va = (scratch.n2l[l0 >> 1] << 1) | (l0 & 1u);
    const uint32_t vb = (scratch.n2l[l1 >> 1] << 1) | (l1 & 1u);
    solver.add_clause({vo ^ 1u, va});
    solver.add_clause({vo ^ 1u, vb});
    solver.add_clause({vo, va ^ 1u, vb ^ 1u});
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
  std::vector<uint32_t> cone;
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

}  // namespace cec_tools
