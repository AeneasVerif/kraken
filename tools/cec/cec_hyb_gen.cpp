// Self-contained C++20 hybrid CEC2 sweeper & CEH2 hint generator with
// 2-pass freeze-before-art arithmetic word-bundle detection and in-process
// native ARiSCA (`arisca::solve_aig(..., SpecKind::Miter)`) pre-verification.
//
// Pipeline:
//   1. Fast 64-bit bit-parallel simulation for immediate CEX bailout (`OP_CEX_PI`).
//   2. Pass 1: standard FRAIG sweep (`OP_STRASH` + `OP_EQUIV_SAT` + `OP_OUTPUT_SAT`).
//      Zero overhead when Pass 1 closes all outputs (`UNSAT_*` or `SAT_*`).
//   3. If Pass 1 ends `UNKNOWN` and `--art-cut` is enabled:
//      - Detect and ARiSCA-verify arithmetic word bundles (`cec_art_detect.hpp`).
//      - Pass 2: freeze bundle cones until `max_orig_gate`, replay FRAIG sweep,
//        emit `OP_EQUIV_ART_CUT` (`tag = 3`) cleanly with `subst[orig_targets[j]] == lhs[j]`,
//        unfreeze, and finish sweeping downstream logic.

#include "cec_art_detect.hpp"
#include "cec_cdcl.hpp"
#include "cec_wire.hpp"

#include <algorithm>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using namespace cec_tools;

struct HybridConfig {
  std::string prob_path;
  std::string hints_path;
  std::string mode = "fraig";  // fraig | mono | empty
  uint64_t seed = 0x5EED2026ULL;
  uint64_t merge_budget = 4000ULL;
  uint64_t out_budget = 200000ULL;
  uint32_t sim_words = 8u;
  uint32_t cut_limit = 8192u;
  bool art_cut = true;
  ArtDetectConfig art_cfg;
  bool quiet = false;
};

uint64_t splitmix64(uint64_t& x) {
  uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

std::vector<uint32_t> pack_pi_cex(uint32_t n_pi, const std::vector<uint8_t>& pi_bits) {
  const uint32_t nw = std::max(1u, (n_pi + 31u) / 32u);
  std::vector<uint32_t> words(nw, 0u);
  for (uint32_t k = 0; k < n_pi; ++k) {
    if (pi_bits[k]) {
      words[k >> 5] |= (1u << (k & 31u));
    }
  }
  return words;
}

bool verify_cex_on_orig(const CecProb& prob, const std::vector<uint8_t>& pi_bits) {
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

bool run_initial_sim(const CecProb& prob, uint32_t W, uint64_t seed,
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
    for (uint32_t k = 0; k < prob.n_pi; ++k) {
      uint64_t* row = &orig_sim[static_cast<size_t>(k + 1u) * W];
      for (uint32_t w = 0; w < W; ++w) {
        uint64_t v = splitmix64(rng);
        if (w == 0) {
          v &= ~1ULL;
          v |= 2ULL;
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

VerifyResult solve_cone_with_core(const WorkingAig& waig,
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

VerifyResult verify_equiv_sat(const WorkingAig& waig, ConeScratch& scratch,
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

struct SweepPassOutput {
  std::string status;
  uint32_t merges = 0u;
  uint32_t art_cuts = 0u;
  std::vector<uint32_t> unresolved_pos;
  std::vector<UnknownOrigPair> unknown_pairs;
  std::vector<UnknownOrigPair> merges_list;
};

SweepPassOutput run_sweep_pass(
    const CecProb& prob,
    const HybridConfig& cfg,
    const std::vector<uint64_t>& orig_sim,
    const std::vector<ArtBundleCandidate>* bundles,
    Ceh2Writer& writer) {
  SweepPassOutput out;
  constexpr uint32_t kBaseWords = 6u;
  const uint32_t use_words = std::min(cfg.sim_words, kBaseWords);
  const uint32_t orig_len = prob.orig_len();
  WorkingAig waig(prob.n_pi, prob.n_gates + 4u * prob.n_out);
  std::vector<uint32_t> subst(orig_len, 0u);
  std::vector<uint32_t> waig_origin(prob.n_pi + 1u, 0u);
  for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
    subst[i] = 2u * i;
    waig_origin[i] = 2u * i;
  }

  std::vector<uint32_t> frozen_cnt;
  std::vector<uint8_t> waig_frozen;
  std::unordered_map<uint32_t, std::vector<size_t>> bundles_at_gate;
  if (bundles != nullptr && !bundles->empty()) {
    frozen_cnt.assign(orig_len, 0u);
    waig_frozen.assign(prob.n_pi + 1u, 0u);
    for (size_t bi = 0u; bi < bundles->size(); ++bi) {
      const auto& b = (*bundles)[bi];
      for (uint32_t g : b.frozen_orig_gates) {
        if (g < orig_len) ++frozen_cnt[g];
      }
      bundles_at_gate[b.max_orig_gate].push_back(bi);
    }
  }

  std::vector<uint64_t> new_sim((prob.n_pi + 1u) * kBaseWords, 0ULL);
  for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
    for (uint32_t w = 0; w < use_words; ++w) {
      new_sim[static_cast<size_t>(i) * kBaseWords + w] =
          orig_sim[static_cast<size_t>(i) * cfg.sim_words + w];
    }
  }
  std::vector<uint64_t> cex_sim(prob.n_pi + 1u, 0ULL);
  uint64_t cex_mask = 0ULL;
  uint32_t cex_slot = 0u;

  auto append_new_sim = [&](uint32_t nid, uint32_t l, uint32_t r, bool is_frozen) {
    if (new_sim.size() < static_cast<size_t>(nid + 1u) * kBaseWords) {
      new_sim.resize(static_cast<size_t>(nid + 1u) * kBaseWords, 0ULL);
    }
    const uint64_t ml = (l & 1u) ? ~0ULL : 0ULL;
    const uint64_t mr = (r & 1u) ? ~0ULL : 0ULL;
    const uint64_t* sl = &new_sim[static_cast<size_t>(l >> 1) * kBaseWords];
    const uint64_t* sr = &new_sim[static_cast<size_t>(r >> 1) * kBaseWords];
    uint64_t* dst = &new_sim[static_cast<size_t>(nid) * kBaseWords];
    for (uint32_t w = 0; w < kBaseWords; ++w) {
      dst[w] = (sl[w] ^ ml) & (sr[w] ^ mr);
    }
    if (cex_sim.size() < nid + 1u) cex_sim.resize(nid + 1u, 0ULL);
    if (cex_mask != 0ULL) {
      cex_sim[nid] = (cex_sim[l >> 1] ^ ((l & 1u) ? cex_mask : 0ULL)) &
                     (cex_sim[r >> 1] ^ ((r & 1u) ? cex_mask : 0ULL));
    }
    if (!waig_frozen.empty() && waig_frozen.size() < nid + 1u) {
      waig_frozen.resize(nid + 1u, 0u);
    }
    if (!waig_frozen.empty()) {
      waig_frozen[nid] = is_frozen ? 1u : 0u;
    }
  };

  auto record_pi_cex = [&](const std::vector<uint8_t>& pi_bits) {
    const uint32_t b = cex_slot & 63u;
    ++cex_slot;
    const uint64_t bit = 1ULL << b;
    cex_mask |= bit;
    cex_sim[0] &= ~bit;
    for (uint32_t i = 0; i < prob.n_pi; ++i) {
      if (pi_bits[i]) cex_sim[i + 1u] |= bit;
      else cex_sim[i + 1u] &= ~bit;
    }
    for (uint32_t nid = prob.n_pi + 1u; nid < waig.new_len(); ++nid) {
      const auto [l0, l1] = waig.gate(nid);
      const uint64_t v0 = ((cex_sim[l0 >> 1] >> b) & 1ULL) ^ (l0 & 1u);
      const uint64_t v1 = ((cex_sim[l1 >> 1] >> b) & 1ULL) ^ (l1 & 1u);
      if (v0 & v1) cex_sim[nid] |= bit;
      else cex_sim[nid] &= ~bit;
    }
  };

  auto norm_key = [&](uint32_t lit, uint32_t& out_pol) -> SigKey {
    const uint32_t nd = lit >> 1;
    const uint32_t p0 = static_cast<uint32_t>(
        new_sim[static_cast<size_t>(nd) * kBaseWords] & 1ULL);
    out_pol = (lit & 1u) ^ p0;
    const uint64_t flip = out_pol ? ~0ULL : 0ULL;
    SigKey k{};
    for (uint32_t w = 0; w < kBaseWords; ++w) {
      k.w[w] = new_sim[static_cast<size_t>(nd) * kBaseWords + w] ^ flip;
    }
    return k;
  };

  auto cex_val = [&](uint32_t lit) -> uint64_t {
    return cex_sim[lit >> 1] ^ ((lit & 1u) ? cex_mask : 0ULL);
  };

  auto lit_to_orig = [&](uint32_t wlit) -> uint32_t {
    const uint32_t nd = wlit >> 1;
    if (nd < waig_origin.size()) return waig_origin[nd] ^ (wlit & 1u);
    return 0u;
  };

  std::unordered_map<SigKey, std::vector<uint32_t>, SigKeyHash> sig_map;
  sig_map.reserve(prob.n_gates + prob.n_pi + 16u);
  {
    uint32_t p = 0;
    sig_map[norm_key(0u, p)].push_back(0u);
    for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
      const uint32_t lit = 2u * i;
      SigKey k = norm_key(lit, p);
      sig_map[k].push_back(lit ^ p);
    }
  }

  ConeScratch scratch;
  uint32_t cur = prob.n_pi + 1u;
  uint32_t pass1_unknown_sat = 0u;
  const bool do_fraig = (cfg.mode == "fraig");

  for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
    const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
    const uint32_t s0 = subst[l0 >> 1] ^ (l0 & 1u);
    const uint32_t s1 = subst[l1 >> 1] ^ (l1 & 1u);
    bool created = false;
    const uint32_t t_w = waig.mk_and(s0, s1, &created);
    subst[g] = t_w;
    const bool g_frozen = (!frozen_cnt.empty() && frozen_cnt[g] > 0u);
    if (created) {
      const uint32_t nid = t_w >> 1;
      if (waig_origin.size() <= nid) waig_origin.resize(nid + 1u, 0u);
      waig_origin[nid] = g << 1;
      append_new_sim(nid, s0, s1, g_frozen);
    }

    if (do_fraig && !g_frozen) {
      uint32_t t_pol = 0;
      const SigKey key = norm_key(t_w, t_pol);
      auto& bucket = sig_map[key];
      bool merged = false;
      const uint64_t t_cex = cex_val(t_w);

      for (uint32_t cand_norm : bucket) {
        const uint32_t r_w = cand_norm ^ t_pol;
        if (r_w == t_w) {
          merged = true;
          break;
        }
        if (!waig_frozen.empty() &&
            (waig_frozen[t_w >> 1] || waig_frozen[r_w >> 1])) {
          continue;
        }
        if (cex_mask != 0ULL && t_cex != cex_val(r_w)) {
          continue;
        }
        const bool fast_pass1_probe =
            (bundles == nullptr && cfg.art_cut && pass1_unknown_sat >= 8u);
        const uint64_t eff_merge_budget =
            fast_pass1_probe ? std::min<uint64_t>(cfg.merge_budget, 250ULL) : cfg.merge_budget;
        auto res = verify_equiv_sat(waig, scratch, t_w, r_w,
                                    cfg.cut_limit, eff_merge_budget, !fast_pass1_probe);
        if (res.status == SatStatus::Unsat) {
          if (cur < g + 1u) {
            writer.add_strash(g + 1u);
            cur = g + 1u;
          }
          writer.add_equiv_sat(g, r_w, 0u, res.cone);
          subst[g] = r_w;
          ++out.merges;
          if (bundles == nullptr) {
            out.merges_list.push_back({g, lit_to_orig(r_w)});
          }
          merged = true;
          break;
        }
        if (res.status == SatStatus::Sat && res.has_cex) {
          if (verify_cex_on_orig(prob, res.pi_bits)) {
            writer.clear();
            writer.add_cex_pi(pack_pi_cex(prob.n_pi, res.pi_bits));
            out.status = "SAT_SWEEP";
            return out;
          }
          record_pi_cex(res.pi_bits);
        } else if (res.status == SatStatus::Unknown && bundles == nullptr) {
          ++pass1_unknown_sat;
          out.unknown_pairs.push_back({g, lit_to_orig(r_w)});
        }
      }
      if (!merged && bucket.size() < 16u) {
        bucket.push_back(t_w ^ t_pol);
      }
    }

    auto it_b = bundles_at_gate.find(g);
    if (it_b != bundles_at_gate.end()) {
      for (size_t bi : it_b->second) {
        const auto& b = (*bundles)[bi];
        if (cur < g + 1u) {
          writer.add_strash(g + 1u);
          cur = g + 1u;
        }
        ArtCutHint hint;
        if (build_pass2_art_cut_hint(waig, subst, b, cfg.art_cfg, hint)) {
          writer.add_equiv_art_cut(hint);
          for (size_t j = 0u; j < b.orig_targets.size(); ++j) {
            subst[b.orig_targets[j]] = hint.rhs[j];
            ++out.merges;
          }
          ++out.art_cuts;
        }
        for (uint32_t fg : b.frozen_orig_gates) {
          if (fg < frozen_cnt.size() && frozen_cnt[fg] > 0u) --frozen_cnt[fg];
        }
        for (uint32_t lit : hint.lhs) {
          const uint32_t nd = lit >> 1;
          if (nd < waig_frozen.size()) waig_frozen[nd] = 0u;
        }
        for (uint32_t lit : hint.rhs) {
          const uint32_t nd = lit >> 1;
          if (nd < waig_frozen.size()) waig_frozen[nd] = 0u;
        }
      }
    }
  }

  if (cur < orig_len) {
    writer.add_strash(orig_len);
    cur = orig_len;
  }

  if (do_fraig) {
    // In Pass 1 with `--art-cut`, cap per-output SAT probing to avoid spending
    // minutes on wide multiplier outputs before ARiSCA bundle detection runs.
    const uint64_t per_out_budget =
        (bundles == nullptr && cfg.art_cut)
            ? std::min<uint64_t>(cfg.out_budget, 2000ULL)
            : cfg.out_budget;
    for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
      const auto [ol, or_] = prob.outs[idx];
      const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
      const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
      if (nl == nr) continue;
      auto res = verify_equiv_sat(waig, scratch, nl, nr,
                                  cfg.cut_limit, per_out_budget,
                                  !(bundles == nullptr && cfg.art_cut));
      if (res.status == SatStatus::Sat && res.has_cex) {
        if (verify_cex_on_orig(prob, res.pi_bits)) {
          writer.clear();
          writer.add_cex_pi(pack_pi_cex(prob.n_pi, res.pi_bits));
          out.status = "SAT_OUTPUT";
          return out;
        }
      } else if (res.status == SatStatus::Unsat) {
        if ((ol >> 1) > prob.n_pi) {
          const uint32_t tgt = ol >> 1;
          const uint32_t rw = nr ^ (ol & 1u);
          writer.add_equiv_sat(tgt, rw, 0u, res.cone);
          subst[tgt] = rw;
          ++out.merges;
        } else if ((or_ >> 1) > prob.n_pi) {
          const uint32_t tgt = or_ >> 1;
          const uint32_t rw = nl ^ (or_ & 1u);
          writer.add_equiv_sat(tgt, rw, 0u, res.cone);
          subst[tgt] = rw;
          ++out.merges;
        }
      } else {
        out.unresolved_pos.push_back(idx);
      }
    }
  }

  uint32_t acc = 0u;
  for (const auto [ol, or_] : prob.outs) {
    const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
    const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
    const uint32_t x = waig.aig_xor(nl, nr);
    acc = waig.aig_or(acc, x);
  }
  if (acc == 0u) {
    writer.add_output_sat({});
    out.status = (out.art_cuts > 0u) ? "UNSAT_ART_STRASH" : "UNSAT_STRASH";
    return out;
  }

  std::vector<uint32_t> out_cone;
  bool dummy_cut = false;
  scratch.extract(waig, acc, 0u, /*stop_shared=*/false, 0u, out_cone, dummy_cut);
  const uint64_t final_budget =
      (bundles == nullptr && cfg.art_cut && !out.unresolved_pos.empty())
          ? std::min<uint64_t>(cfg.out_budget, 2000ULL)
          : cfg.out_budget;
  auto final_res = solve_cone_with_core(waig, scratch, out_cone, acc, 0u,
                                        false, final_budget);
  if (final_res.status == SatStatus::Sat && final_res.has_cex) {
    if (verify_cex_on_orig(prob, final_res.pi_bits)) {
      writer.clear();
      writer.add_cex_pi(pack_pi_cex(prob.n_pi, final_res.pi_bits));
      out.status = "SAT_FINAL";
      return out;
    }
  }
  if (final_res.status == SatStatus::Unsat) {
    writer.add_output_sat(final_res.cone);
    out.status = (out.art_cuts > 0u) ? "UNSAT_ART_SAT" : "UNSAT_SAT";
    return out;
  }

  writer.add_output_sat(out_cone);
  out.status = "UNKNOWN";
  return out;
}

SweepPassOutput run_hybrid_sweeper(const CecProb& prob, const HybridConfig& cfg,
                                   Ceh2Writer& writer) {
  SweepPassOutput out;
  if (cfg.mode == "empty") {
    out.status = "EMPTY";
    return out;
  }

  std::vector<uint64_t> orig_sim;
  std::vector<uint32_t> cex_words;
  if (run_initial_sim(prob, cfg.sim_words, cfg.seed, orig_sim, cex_words)) {
    writer.add_cex_pi(cex_words);
    out.status = "SAT_SIM";
    return out;
  }

  // Pass 1: standard FRAIG sweep (`0` ARiSCA overhead if Pass 1 resolves everything).
  out = run_sweep_pass(prob, cfg, orig_sim, nullptr, writer);
  if (out.status != "UNKNOWN" || !cfg.art_cut || cfg.mode != "fraig") {
    return out;
  }
  if (out.unresolved_pos.empty() && cfg.art_cfg.spec_path.empty()) {
    return out;
  }

  // Detect & ARiSCA-verify arithmetic word bundles, then run Pass 2 (freeze-before-art).
  std::vector<ArtBundleCandidate> bundles = detect_art_word_bundles(
      prob, out.unresolved_pos, out.unknown_pairs, out.merges_list, cfg.art_cfg);
  if (bundles.empty()) {
    return out;
  }

  Ceh2Writer pass2_writer;
  SweepPassOutput pass2_out =
      run_sweep_pass(prob, cfg, orig_sim, &bundles, pass2_writer);
  if (pass2_out.art_cuts > 0u || pass2_out.status.rfind("SAT_", 0) == 0u) {
    writer = std::move(pass2_writer);
    return pass2_out;
  }
  return out;
}

void print_usage() {
  std::cerr << "usage: cec_hyb_gen <problem.cec2> <hints.ceh2> "
            << "[--mode fraig|mono|empty] [--seed N] [--sim-words N] "
            << "[--merge-budget N] [--out-budget N] "
            << "[--art-cut | --no-art-cut] [--art-cut-spec <file>] "
            << "[--art-deadline-ms N] [-q|--quiet]\n";
}

bool parse_u64_arg(const char* s, uint64_t& out) {
  if (!s || !*s || s[0] == '-') return false;
  errno = 0;
  char* end = nullptr;
  const unsigned long long v = std::strtoull(s, &end, 10);
  if (errno != 0 || !end || *end != '\0') return false;
  out = static_cast<uint64_t>(v);
  return true;
}

}  // namespace

int main(int argc, char** argv) {
  HybridConfig cfg;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "-h" || arg == "--help") {
      print_usage();
      return 0;
    } else if (arg == "-q" || arg == "--quiet") {
      cfg.quiet = true;
    } else if (arg == "--art-cut") {
      cfg.art_cut = true;
    } else if (arg == "--no-art-cut") {
      cfg.art_cut = false;
    } else if (arg == "--art-cut-spec" && i + 1 < argc) {
      cfg.art_cfg.spec_path = argv[++i];
      cfg.art_cut = true;
    } else if (arg == "--art-deadline-ms" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.art_cfg.arisca_deadline_ms)) {
        std::cerr << "cec_hyb_gen: invalid --art-deadline-ms\n";
        return 2;
      }
    } else if (arg == "--mode" && i + 1 < argc) {
      cfg.mode = argv[++i];
      if (cfg.mode != "fraig" && cfg.mode != "mono" && cfg.mode != "empty") {
        std::cerr << "cec_hyb_gen: unknown --mode '" << cfg.mode << "'\n";
        print_usage();
        return 2;
      }
    } else if (arg == "--seed" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.seed)) {
        std::cerr << "cec_hyb_gen: invalid --seed\n";
        return 2;
      }
    } else if (arg == "--sim-words" && i + 1 < argc) {
      uint64_t sw = 0;
      if (!parse_u64_arg(argv[++i], sw) || sw == 0 || sw > 1024ULL) {
        std::cerr << "cec_hyb_gen: --sim-words expects integer in [1, 1024]\n";
        return 2;
      }
      cfg.sim_words = static_cast<uint32_t>(sw);
    } else if (arg == "--merge-budget" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.merge_budget)) {
        std::cerr << "cec_hyb_gen: invalid --merge-budget\n";
        return 2;
      }
    } else if (arg == "--out-budget" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.out_budget)) {
        std::cerr << "cec_hyb_gen: invalid --out-budget\n";
        return 2;
      }
    } else if (!arg.empty() && arg[0] == '-') {
      std::cerr << "cec_hyb_gen: unknown option " << arg << "\n";
      print_usage();
      return 2;
    } else if (cfg.prob_path.empty()) {
      cfg.prob_path = arg;
    } else if (cfg.hints_path.empty()) {
      cfg.hints_path = arg;
    } else {
      std::cerr << "cec_hyb_gen: unexpected argument " << arg << "\n";
      print_usage();
      return 2;
    }
  }
  if (cfg.prob_path.empty() || cfg.hints_path.empty()) {
    print_usage();
    return 2;
  }

  try {
    const auto t0 = std::chrono::steady_clock::now();
    const CecProb prob = read_cec2_file(cfg.prob_path);
    Ceh2Writer writer;
    SweepPassOutput res = run_hybrid_sweeper(prob, cfg, writer);
    if (cfg.mode == "empty") {
      std::ofstream ofs(cfg.hints_path, std::ios::binary);
      if (!ofs) throw std::runtime_error("cannot open " + cfg.hints_path);
    } else {
      writer.write_file(cfg.hints_path);
    }
    const auto t1 = std::chrono::steady_clock::now();
    const double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (!cfg.quiet) {
      std::printf(
          "cec_hyb_gen: status=%s n_pi=%u n_gates=%u n_out=%u "
          "merges=%u art_cuts=%u ops=%u time_ms=%.2f\n",
          res.status.c_str(), prob.n_pi, prob.n_gates, prob.n_out,
          res.merges, res.art_cuts, writer.num_ops(), ms);
    }
  } catch (const std::exception& e) {
    std::cerr << "cec_hyb_gen: error: " << e.what() << "\n";
    return 1;
  }
  return 0;
}
