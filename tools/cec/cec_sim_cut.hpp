#pragma once
// Bounded k <= 12 chunk-outer 64-bit exhaustive truth-table cut prover (`OP_EQUIV_SIM`).
// Matches `LeanQbe.T.Examples.Cec.Src.ConeSim` bit-for-bit.

#include "cec_wire.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace cec_tools {

enum class SimCutStatus : uint8_t { Unknown = 0, Proved = 1, CexPi = 2 };

struct SimCutResult {
  SimCutStatus status = SimCutStatus::Unknown;
  std::vector<uint32_t> cut_nodes;
  std::vector<uint32_t> cone_nodes;
  std::vector<uint8_t> pi_bits;
};

struct SimCutScratch {
  std::vector<uint32_t> stamp;
  std::vector<uint32_t> n2l;
  std::vector<uint64_t> sim_val;
  std::vector<uint32_t> frontier;
  std::vector<uint32_t> expanded;
  std::vector<uint32_t> tmp_cut;
  std::vector<uint32_t> tmp_cone;
  std::vector<uint8_t> tmp_pi_bits;
  uint32_t cur_stamp = 4u;

  void ensure_nodes(uint32_t n) {
    if (stamp.size() < n) {
      stamp.resize(n, 0u);
    }
    if (n2l.size() < n) {
      n2l.resize(n, kCecNone);
    }
  }

  uint32_t next_stamp_base(uint32_t n) {
    ensure_nodes(n);
    if (cur_stamp >= 0xFFFFFFF0u) {
      std::fill(stamp.begin(), stamp.end(), 0u);
      cur_stamp = 4u;
    } else {
      cur_stamp += 4u;
    }
    return cur_stamp;
  }
};

inline uint64_t sim_cut_word(uint32_t j, uint32_t chunk) {
  if (j == 0u) return 0xAAAAAAAAAAAAAAAAULL;
  if (j == 1u) return 0xCCCCCCCCCCCCCCCCULL;
  if (j == 2u) return 0xF0F0F0F0F0F0F0F0ULL;
  if (j == 3u) return 0xFF00FF00FF00FF00ULL;
  if (j == 4u) return 0xFFFF0000FFFF0000ULL;
  if (j == 5u) return 0xFFFFFFFF00000000ULL;
  const uint32_t bit = (chunk >> (j - 6u)) & 1u;
  return (bit != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
}

inline bool extract_sim_cut_once(const WorkingAig& waig, SimCutScratch& scratch,
                                 uint32_t lhs, uint32_t rhs, uint32_t max_cut,
                                 uint32_t max_cone, bool freeze_shared,
                                 std::vector<uint32_t>& out_cut,
                                 std::vector<uint32_t>& out_cone, bool& out_pure_pi) {
  out_cut.clear();
  out_cone.clear();
  out_pure_pi = false;

  const uint32_t new_len = waig.new_len();
  const uint32_t n_pi = waig.n_pi;
  const uint32_t sbase = scratch.next_stamp_base(new_len);

  auto get_side = [&](uint32_t nd) -> uint32_t {
    const uint32_t v = scratch.stamp[nd];
    return (v >= sbase && v < sbase + 4u) ? (v - sbase) : 0u;
  };

  auto& frontier = scratch.frontier;
  frontier.clear();
  auto push_frontier = [&](uint32_t nd, uint32_t mask) {
    if (nd == 0u || nd >= new_len) return;
    const uint32_t prev = get_side(nd);
    scratch.stamp[nd] = sbase + (prev | mask);
    if (prev == 0u) {
      auto it = std::lower_bound(frontier.begin(), frontier.end(), nd);
      if (it == frontier.end() || *it != nd) {
        frontier.insert(it, nd);
      }
    }
  };

  push_frontier(lhs >> 1, 1u);
  push_frontier(rhs >> 1, 2u);

  auto& expanded = scratch.expanded;
  expanded.clear();
  constexpr uint32_t kMaxFrontier = 64u;
  while (true) {
    if (frontier.size() > kMaxFrontier || expanded.size() >= max_cone) {
      return false;
    }
    size_t pick = frontier.size();
    for (size_t i = frontier.size(); i-- > 0;) {
      const uint32_t nd = frontier[i];
      if (nd <= n_pi) break;
      if (!freeze_shared || get_side(nd) != 3u) {
        pick = i;
        break;
      }
    }
    if (pick == frontier.size()) {
      break;
    }
    const uint32_t nd = frontier[pick];
    const uint32_t side = get_side(nd);
    frontier.erase(frontier.begin() + static_cast<std::ptrdiff_t>(pick));
    expanded.push_back(nd);
    const auto [l0, l1] = waig.gate(nd);
    push_frontier(l0 >> 1, side);
    push_frontier(l1 >> 1, side);
  }

  if (frontier.size() > max_cut || frontier.size() > kCecSimMaxCut) {
    return false;
  }
  const uint64_t nv = 1ULL + frontier.size() + expanded.size();
  if (nv > new_len || nv > 4096ULL) {
    return false;
  }
  const uint64_t n_chunks =
      (frontier.size() <= 6u) ? 1ULL : (1ULL << (frontier.size() - 6u));
  if (expanded.size() * n_chunks > 65536ULL) {
    return false;
  }

  out_cut.assign(frontier.begin(), frontier.end());
  out_cone.assign(expanded.rbegin(), expanded.rend());
  out_pure_pi = out_cut.empty() || out_cut.back() <= n_pi;
  return true;
}

inline SimCutStatus eval_sim_cut(const WorkingAig& waig, SimCutScratch& scratch,
                                 uint32_t lhs, uint32_t rhs,
                                 const std::vector<uint32_t>& cut_nodes,
                                 const std::vector<uint32_t>& cone_nodes,
                                 bool pure_pi, std::vector<uint8_t>& pi_bits_out) {
  const uint32_t n_cut = static_cast<uint32_t>(cut_nodes.size());
  const uint32_t n_cone = static_cast<uint32_t>(cone_nodes.size());
  const uint32_t nv = 1u + n_cut + n_cone;
  scratch.ensure_nodes(waig.new_len());
  if (scratch.sim_val.size() < nv) {
    scratch.sim_val.resize(nv, 0ULL);
  }

  scratch.n2l[0] = 0u;
  uint32_t idx = 1u;
  for (uint32_t nd : cut_nodes) {
    scratch.n2l[nd] = idx++;
  }
  for (uint32_t nd : cone_nodes) {
    scratch.n2l[nd] = idx++;
  }

  auto clear_map = [&]() {
    scratch.n2l[0] = kCecNone;
    for (uint32_t nd : cut_nodes) scratch.n2l[nd] = kCecNone;
    for (uint32_t nd : cone_nodes) scratch.n2l[nd] = kCecNone;
  };

  uint64_t* val = scratch.sim_val.data();
  const uint32_t* n2l = scratch.n2l.data();
  const uint64_t ml = (lhs & 1u) ? ~0ULL : 0ULL;
  const uint64_t mr = (rhs & 1u) ? ~0ULL : 0ULL;
  const uint32_t n_chunks = (n_cut <= 6u) ? 1u : (1u << (n_cut - 6u));

  for (uint32_t c = 0u; c < n_chunks; ++c) {
    val[0] = 0ULL;
    for (uint32_t j = 0u; j < n_cut; ++j) {
      val[1u + j] = sim_cut_word(j, c);
    }
    for (uint32_t i = 0u; i < n_cone; ++i) {
      const uint32_t nd = cone_nodes[i];
      const auto [l0, l1] = waig.gate(nd);
      const uint64_t m0 = (l0 & 1u) ? ~0ULL : 0ULL;
      const uint64_t m1 = (l1 & 1u) ? ~0ULL : 0ULL;
      val[1u + n_cut + i] =
          (val[n2l[l0 >> 1]] ^ m0) & (val[n2l[l1 >> 1]] ^ m1);
    }
    const uint64_t vl = val[n2l[lhs >> 1]] ^ ml;
    const uint64_t vr = val[n2l[rhs >> 1]] ^ mr;
    const uint64_t diff = vl ^ vr;
    if (diff != 0ULL) {
      if (pure_pi) {
        const uint32_t bit = static_cast<uint32_t>(std::countr_zero(diff));
        pi_bits_out.assign(waig.n_pi, 0u);
        for (uint32_t j = 0u; j < n_cut; ++j) {
          const uint32_t nd = cut_nodes[j];
          if (nd >= 1u && nd <= waig.n_pi) {
            pi_bits_out[nd - 1u] =
                static_cast<uint8_t>((sim_cut_word(j, c) >> bit) & 1ULL);
          }
        }
        clear_map();
        return SimCutStatus::CexPi;
      }
      clear_map();
      return SimCutStatus::Unknown;
    }
  }

  clear_map();
  return SimCutStatus::Proved;
}

inline SimCutResult verify_equiv_sim(const WorkingAig& waig, SimCutScratch& scratch,
                                     uint32_t lhs, uint32_t rhs, uint32_t max_cut,
                                     uint32_t max_cone = 1024u) {
  SimCutResult out;
  const uint32_t cap_cut = std::min(max_cut, kCecSimMaxCut);
  if (cap_cut == 0u) {
    return out;
  }

  for (bool freeze_shared : {true, false}) {
    auto& cut = scratch.tmp_cut;
    auto& cone = scratch.tmp_cone;
    bool pure_pi = false;
    if (!extract_sim_cut_once(waig, scratch, lhs, rhs, cap_cut, max_cone,
                              freeze_shared, cut, cone, pure_pi)) {
      continue;
    }
    auto& pi_bits = scratch.tmp_pi_bits;
    const SimCutStatus st =
        eval_sim_cut(waig, scratch, lhs, rhs, cut, cone, pure_pi, pi_bits);
    if (st == SimCutStatus::Proved) {
      out.status = SimCutStatus::Proved;
      out.cut_nodes = cut;
      out.cone_nodes = cone;
      return out;
    }
    if (st == SimCutStatus::CexPi) {
      out.status = SimCutStatus::CexPi;
      out.pi_bits = pi_bits;
      return out;
    }
  }
  return out;
}

}  // namespace cec_tools
