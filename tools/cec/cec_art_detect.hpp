#pragma once
// General-purpose arithmetic word-bundle detector and 2-pass freeze-before-art
// support for hybrid CEC2/CEH2 hint generation (`OP_EQUIV_ART_CUT`, tag = 3).
//
// Detects arithmetic word output bundles (multipliers, MACs, and mid-circuit
// arithmetic blocks) purely from structural AIG topology without relying on
// signal names, and validates every candidate in-process against ARiSCA
// (`arisca::solve_aig` with `SpecKind::Miter`).

#include "cec_wire.hpp"
#include "io.hpp"
#include "reduce.hpp"

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cec_tools {

struct UnknownOrigPair {
  uint32_t orig_gate = 0u;
  uint32_t orig_other_lit = 0u;
};

struct ArtBundleCandidate {
  std::vector<uint32_t> orig_targets;
  std::vector<uint32_t> orig_other_lits;
  std::vector<uint8_t> target_pol;
  uint32_t max_orig_gate = 0u;
  std::vector<uint32_t> frozen_orig_gates;
  std::vector<uint32_t> covered_out_indices;
  std::string tag;
};

struct ArtDetectConfig {
  uint64_t arisca_deadline_ms = 3000ULL;
  size_t arisca_max_terms = 500'000ULL;
  size_t arisca_max_steps = 2'000'000ULL;
  uint32_t min_bundle_width = 2u;
  uint32_t max_bundle_width = kCecMaxArtWidth;
  std::string spec_path;
  bool verbose = false;
};

namespace detail {

// Uniform read-only AIG view covering both `CecProb` (original) and `WorkingAig`.
struct AigView {
  uint32_t n_pi = 0u;
  uint32_t len = 0u;
  const std::pair<uint32_t, uint32_t>* gates = nullptr;

  static AigView from_prob(const CecProb& p) {
    return {p.n_pi, p.orig_len(), p.gates.data()};
  }
  static AigView from_waig(const WorkingAig& w) {
    return {w.n_pi, w.new_len(), w.gates.data()};
  }

  std::pair<uint32_t, uint32_t> gate(uint32_t nd) const {
    return gates[nd - (n_pi + 1u)];
  }
};

inline void mark_reachable(const AigView& aig, const std::vector<uint32_t>& roots,
                           std::vector<uint8_t>& mark) {
  mark.assign(aig.len, 0u);
  std::vector<uint32_t> stk;
  stk.reserve(256);
  for (uint32_t lit : roots) {
    const uint32_t nd = lit >> 1;
    if (nd > 0u && nd < aig.len && !mark[nd]) {
      mark[nd] = 1u;
      stk.push_back(nd);
    }
  }
  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    if (nd <= aig.n_pi) continue;
    const auto [l0, l1] = aig.gate(nd);
    for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
      if (ch > 0u && !mark[ch]) {
        mark[ch] = 1u;
        stk.push_back(ch);
      }
    }
  }
}

// Check if gate `root_nd > n_pi` can be expanded cleanly over `(stop \ {root_nd}) | {0}`
// using at most `kMaxExpandGates` internal gates without introducing new leaves.
inline bool can_expand_over_stop(const AigView& aig, uint32_t root_nd,
                                 const std::vector<uint8_t>& stop,
                                 std::vector<uint32_t>& stamp, uint32_t& cur_stamp) {
  constexpr size_t kMaxExpandGates = 16u;
  const uint32_t sv = ++cur_stamp;
  std::vector<uint32_t> stk;
  const auto [r0, r1] = aig.gate(root_nd);
  for (uint32_t ch : {r0 >> 1, r1 >> 1}) {
    if (ch > 0u && stamp[ch] != sv) {
      stamp[ch] = sv;
      stk.push_back(ch);
    }
  }
  size_t internal = 0u;
  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    if (nd != root_nd && stop[nd]) continue;
    if (nd <= aig.n_pi) return false;
    if (++internal > kMaxExpandGates) return false;
    const auto [l0, l1] = aig.gate(nd);
    for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
      if (ch > 0u && stamp[ch] != sv) {
        stamp[ch] = sv;
        stk.push_back(ch);
      }
    }
  }
  return true;
}

// Extract `(cut_nodes, cone)` in `aig` for `lhs[0..w-1]` vs `rhs[0..w-1]`,
// stopping at shared boundary nodes and eliminating algebraically dependent
// shared nodes (such as strashed partial products `a[0] & b[0]`).
inline void extract_aig_cut_and_cone(const AigView& aig,
                                     const std::vector<uint32_t>& lhs,
                                     const std::vector<uint32_t>& rhs,
                                     std::vector<uint32_t>& out_cut_nodes,
                                     std::vector<uint32_t>& out_cone) {
  out_cut_nodes.clear();
  out_cone.clear();
  std::vector<uint8_t> in_l;
  std::vector<uint8_t> in_r;
  mark_reachable(aig, lhs, in_l);
  mark_reachable(aig, rhs, in_r);

  std::vector<uint8_t> stop(aig.len, 0u);
  for (uint32_t nd = 1u; nd <= aig.n_pi && nd < aig.len; ++nd) {
    if (in_l[nd] || in_r[nd]) stop[nd] = 1u;
  }
  for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
    if (in_l[nd] && in_r[nd]) stop[nd] = 1u;
  }

  std::vector<uint32_t> stamp(aig.len, 0u);
  uint32_t cur_stamp = 0u;
  for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
    if (stop[nd] && can_expand_over_stop(aig, nd, stop, stamp, cur_stamp)) {
      stop[nd] = 0u;
    }
  }

  std::vector<uint8_t> visited(aig.len, 0u);
  std::vector<uint32_t> stk;
  auto push_root = [&](uint32_t lit) {
    const uint32_t nd = lit >> 1;
    if (nd > 0u && nd < aig.len && !visited[nd]) {
      visited[nd] = 1u;
      stk.push_back(nd);
    }
  };
  for (uint32_t lit : lhs) push_root(lit);
  for (uint32_t lit : rhs) push_root(lit);

  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    if (stop[nd]) {
      out_cut_nodes.push_back(nd);
      continue;
    }
    if (nd <= aig.n_pi) {
      out_cut_nodes.push_back(nd);
      continue;
    }
    out_cone.push_back(nd);
    const auto [l0, l1] = aig.gate(nd);
    for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
      if (ch > 0u && !visited[ch]) {
        visited[ch] = 1u;
        stk.push_back(ch);
      }
    }
  }

  std::sort(out_cut_nodes.begin(), out_cut_nodes.end());
  std::sort(out_cone.begin(), out_cone.end());
}

inline bool verify_with_arisca(const AigView& aig,
                               const std::vector<uint32_t>& lhs,
                               const std::vector<uint32_t>& rhs,
                               const std::vector<uint32_t>& cut_nodes,
                               const std::vector<uint32_t>& cone,
                               const ArtDetectConfig& cfg) {
  const size_t w = lhs.size();
  if (w == 0u || w > kCecMaxArtWidth || rhs.size() != w) return false;
  if (cut_nodes.size() + cone.size() >= aig.len) return false;

  std::vector<uint32_t> n2l(aig.len, kCecNone);
  n2l[0] = 0u;
  uint32_t nv = 1u;
  for (uint32_t nd : cut_nodes) {
    if (nd == 0u || nd >= aig.len || n2l[nd] != kCecNone) return false;
    n2l[nd] = nv++;
  }

  arisca::RawAig raw;
  raw.n_in = static_cast<uint32_t>(cut_nodes.size());
  raw.ands.reserve(cone.size());
  for (uint32_t nd : cone) {
    if (nd <= aig.n_pi || nd >= aig.len || n2l[nd] != kCecNone) return false;
    const auto [l0, l1] = aig.gate(nd);
    const uint32_t v0 = n2l[l0 >> 1];
    const uint32_t v1 = n2l[l1 >> 1];
    if (v0 == kCecNone || v1 == kCecNone) return false;
    uint32_t r0 = (v0 << 1) | (l0 & 1u);
    uint32_t r1 = (v1 << 1) | (l1 & 1u);
    if (r0 < r1) std::swap(r0, r1);
    raw.ands.push_back(arisca::AndGate{r0, r1});
    n2l[nd] = nv++;
  }

  raw.outs.reserve(2u * w);
  for (size_t j = 0u; j < w; ++j) {
    const uint32_t lit = lhs[j];
    const uint32_t v = n2l[lit >> 1];
    if (v == kCecNone) return false;
    raw.outs.push_back((v << 1) | (lit & 1u));
  }
  for (size_t j = 0u; j < w; ++j) {
    const uint32_t lit = rhs[j];
    const uint32_t v = n2l[lit >> 1];
    if (v == kCecNone) return false;
    raw.outs.push_back((v << 1) | (lit & 1u));
  }

  if (arisca::sim_finds_cex(raw, arisca::SpecKind::Miter)) {
    return false;
  }

  arisca::SolveConfig sc;
  sc.spec = arisca::SpecKind::Miter;
  sc.deadline_ms = cfg.arisca_deadline_ms;
  sc.max_terms = cfg.arisca_max_terms;
  sc.max_steps = cfg.arisca_max_steps;
  sc.threads = 1u;
  const arisca::SolveOutcome out = arisca::solve_aig(raw, sc);
  return out.status == arisca::SolveStatus::Ok;
}

struct OrigStats {
  uint32_t n_pi = 0u;
  uint32_t orig_len = 0u;
  std::vector<uint64_t> bloom64;
  std::vector<uint32_t> topo_depth;
  mutable std::vector<uint32_t> stamp;
  mutable uint32_t cur_stamp = 0u;

  explicit OrigStats(const CecProb& prob)
      : n_pi(prob.n_pi),
        orig_len(prob.orig_len()),
        bloom64(prob.orig_len(), 0ULL),
        topo_depth(prob.orig_len(), 0u),
        stamp(prob.orig_len(), 0u) {
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      bloom64[i] = 1ULL << ((i - 1u) & 63u);
      topo_depth[i] = 0u;
    }
    for (uint32_t g = 0u; g < prob.n_gates; ++g) {
      const uint32_t nd = n_pi + 1u + g;
      const auto [l0, l1] = prob.gates[g];
      const uint32_t n0 = l0 >> 1;
      const uint32_t n1 = l1 >> 1;
      bloom64[nd] = bloom64[n0] | bloom64[n1];
      topo_depth[nd] = std::max(topo_depth[n0], topo_depth[n1]) + 1u;
    }
  }

  void compute_pi_support(const CecProb& prob, uint32_t lit_a, uint32_t lit_b,
                          std::vector<uint32_t>& out_pis, uint32_t& out_coi_gates) const {
    out_pis.clear();
    out_coi_gates = 0u;
    const uint32_t sv = ++cur_stamp;
    std::vector<uint32_t> stk;
    auto push = [&](uint32_t nd) {
      if (nd > 0u && stamp[nd] != sv) {
        stamp[nd] = sv;
        stk.push_back(nd);
      }
    };
    push(lit_a >> 1);
    push(lit_b >> 1);
    while (!stk.empty()) {
      const uint32_t nd = stk.back();
      stk.pop_back();
      if (nd <= n_pi) {
        out_pis.push_back(nd);
      } else {
        ++out_coi_gates;
        const auto [l0, l1] = prob.gates[nd - (n_pi + 1u)];
        push(l0 >> 1);
        push(l1 >> 1);
      }
    }
    std::sort(out_pis.begin(), out_pis.end());
  }
};

struct PairFeature {
  uint32_t index = 0u;  // output index (PO) or index into pair array
  uint32_t ol = 0u;
  uint32_t or_ = 0u;
  std::vector<uint32_t> supp;
  uint32_t coi_gates = 0u;
  uint32_t depth = 0u;
};

inline size_t sorted_intersection_count(const std::vector<uint32_t>& a,
                                        const std::vector<uint32_t>& b) {
  size_t i = 0u, j = 0u, cnt = 0u;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) {
      ++cnt;
      ++i;
      ++j;
    } else if (a[i] < b[j]) {
      ++i;
    } else {
      ++j;
    }
  }
  return cnt;
}

inline bool sorted_is_subset(const std::vector<uint32_t>& sub,
                             const std::vector<uint32_t>& sup) {
  if (sub.size() > sup.size()) return false;
  size_t i = 0u, j = 0u;
  while (i < sub.size() && j < sup.size()) {
    if (sub[i] == sup[j]) {
      ++i;
      ++j;
    } else if (sub[i] > sup[j]) {
      ++j;
    } else {
      return false;
    }
  }
  return i == sub.size();
}

inline bool supports_compatible(const std::vector<uint32_t>& a,
                                const std::vector<uint32_t>& b) {
  if (a.empty() || b.empty()) return false;
  const size_t inter = sorted_intersection_count(a, b);
  if (inter == 0u) return false;
  const size_t min_sz = std::min(a.size(), b.size());
  const size_t uni = a.size() + b.size() - inter;
  // High overlap catches low-bit vs high-bit multiplier cones (`supp(bit_0) ⊂ supp(bit_k)`);
  // Jaccard catches equal-width partial-word slices.
  return (inter * 4u >= min_sz * 3u) || (inter * 2u >= uni);
}

inline bool try_orient_and_verify_orig(
    const CecProb& prob,
    const std::vector<std::pair<uint32_t, uint32_t>>& pairs_in,
    const std::vector<uint32_t>& covered_out_indices,
    const ArtDetectConfig& cfg,
    const std::string& tag,
    ArtBundleCandidate& out_cand) {
  if (pairs_in.size() < cfg.min_bundle_width) return false;

  // Trim leading trivially-equal constant/PI LSBs (`ol == or` and `<= n_pi`):
  // `2^s * (A - B) ≡ 0 mod 2^w` <=> `A - B ≡ 0 mod 2^(w-s)`.
  size_t lsb_trim = 0u;
  while (lsb_trim < pairs_in.size() &&
         pairs_in[lsb_trim].first == pairs_in[lsb_trim].second &&
         (pairs_in[lsb_trim].first >> 1) <= prob.n_pi) {
    ++lsb_trim;
  }
  if (pairs_in.size() - lsb_trim < cfg.min_bundle_width ||
      pairs_in.size() - lsb_trim > cfg.max_bundle_width) {
    return false;
  }

  const size_t w = pairs_in.size() - lsb_trim;
  const AigView orig_view = AigView::from_prob(prob);

  for (int orient = 0; orient < 2; ++orient) {
    std::vector<uint32_t> targets(w, 0u);
    std::vector<uint32_t> others(w, 0u);
    std::vector<uint8_t> pols(w, 0u);
    std::vector<uint32_t> lhs_lits(w, 0u);
    std::vector<uint32_t> rhs_lits(w, 0u);
    std::unordered_set<uint32_t> seen_targets;
    seen_targets.reserve(w * 2u);

    bool ok_targets = true;
    uint32_t max_gate = 0u;
    for (size_t j = 0u; j < w; ++j) {
      const auto [pa, pb] = pairs_in[lsb_trim + j];
      const uint32_t tgt_lit = (orient == 0) ? pa : pb;
      const uint32_t oth_lit = (orient == 0) ? pb : pa;
      const uint32_t tgt_nd = tgt_lit >> 1;
      if (tgt_nd <= prob.n_pi || !seen_targets.insert(tgt_nd).second) {
        ok_targets = false;
        break;
      }
      const uint8_t p = static_cast<uint8_t>(tgt_lit & 1u);
      targets[j] = tgt_nd;
      pols[j] = p;
      others[j] = oth_lit ^ p;
      lhs_lits[j] = tgt_nd << 1;
      rhs_lits[j] = others[j];
      max_gate = std::max(max_gate, std::max(tgt_nd, others[j] >> 1));
    }
    if (!ok_targets) continue;

    std::vector<uint32_t> cut_nodes;
    std::vector<uint32_t> cone;
    extract_aig_cut_and_cone(orig_view, lhs_lits, rhs_lits, cut_nodes, cone);
    if (!verify_with_arisca(orig_view, lhs_lits, rhs_lits, cut_nodes, cone, cfg)) {
      continue;
    }

    out_cand.orig_targets = std::move(targets);
    out_cand.orig_other_lits = std::move(others);
    out_cand.target_pol = std::move(pols);
    out_cand.max_orig_gate = max_gate;
    out_cand.frozen_orig_gates = std::move(cone);
    for (uint32_t t : out_cand.orig_targets) {
      if (t > prob.n_pi) out_cand.frozen_orig_gates.push_back(t);
    }
    for (uint32_t ol : out_cand.orig_other_lits) {
      if ((ol >> 1) > prob.n_pi) out_cand.frozen_orig_gates.push_back(ol >> 1);
    }
    std::sort(out_cand.frozen_orig_gates.begin(), out_cand.frozen_orig_gates.end());
    out_cand.frozen_orig_gates.erase(
        std::unique(out_cand.frozen_orig_gates.begin(), out_cand.frozen_orig_gates.end()),
        out_cand.frozen_orig_gates.end());
    out_cand.covered_out_indices = covered_out_indices;
    out_cand.tag = tag;
    return true;
  }
  return false;
}

inline std::vector<ArtBundleCandidate> load_spec_bundles(
    const CecProb& prob, const ArtDetectConfig& cfg) {
  std::ifstream ifs(cfg.spec_path);
  if (!ifs) {
    throw std::runtime_error("cannot open --art-cut-spec file: " + cfg.spec_path);
  }
  std::vector<ArtBundleCandidate> out;
  std::string line;
  while (std::getline(ifs, line)) {
    const size_t hash = line.find('#');
    if (hash != std::string::npos) line.resize(hash);
    const size_t colon = line.find(':');
    std::string rest = (colon != std::string::npos) ? line.substr(colon + 1u) : line;
    std::istringstream iss(rest);
    std::vector<uint32_t> idxs;
    uint32_t v = 0u;
    while (iss >> v) {
      if (v >= prob.n_out) {
        throw std::runtime_error("--art-cut-spec output index out of range");
      }
      idxs.push_back(v);
    }
    if (idxs.empty()) continue;
    std::vector<std::pair<uint32_t, uint32_t>> pairs;
    pairs.reserve(idxs.size());
    for (uint32_t idx : idxs) pairs.push_back(prob.outs[idx]);
    ArtBundleCandidate cand;
    if (try_orient_and_verify_orig(prob, pairs, idxs, cfg, "spec", cand)) {
      out.push_back(std::move(cand));
    }
  }
  return out;
}

inline void add_if_disjoint(const ArtBundleCandidate& cand,
                            std::vector<uint8_t>& used_target,
                            std::vector<ArtBundleCandidate>& accepted) {
  for (uint32_t t : cand.orig_targets) {
    if (used_target[t]) return;
  }
  for (uint32_t t : cand.orig_targets) {
    used_target[t] = 1u;
  }
  accepted.push_back(cand);
}

inline bool try_po_bundle_variants(
    const CecProb& prob,
    const OrigStats& stats,
    const std::vector<PairFeature>& cluster,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    std::vector<uint8_t>& po_covered) {
  // Compute union of supports S(B) and bloom mask.
  std::vector<uint32_t> union_supp;
  uint64_t union_bloom = 0ULL;
  uint32_t min_idx = prob.n_out;
  uint32_t max_idx = 0u;
  size_t min_unres_supp = SIZE_MAX;
  uint32_t max_coi = 0u;
  for (const auto& pf : cluster) {
    union_supp.insert(union_supp.end(), pf.supp.begin(), pf.supp.end());
    union_bloom |= stats.bloom64[pf.ol >> 1] | stats.bloom64[pf.or_ >> 1];
    min_idx = std::min(min_idx, pf.index);
    max_idx = std::max(max_idx, pf.index);
    min_unres_supp = std::min(min_unres_supp, pf.supp.size());
    max_coi = std::max(max_coi, pf.coi_gates);
  }
  std::sort(union_supp.begin(), union_supp.end());
  union_supp.erase(std::unique(union_supp.begin(), union_supp.end()), union_supp.end());

  auto po_fits_union = [&](uint32_t idx, PairFeature& out_pf) -> bool {
    if (po_covered[idx]) return false;
    const auto [ol, or_] = prob.outs[idx];
    const uint64_t bm = stats.bloom64[ol >> 1] | stats.bloom64[or_ >> 1];
    if ((bm & ~union_bloom) != 0ULL) return false;
    out_pf.index = idx;
    out_pf.ol = ol;
    out_pf.or_ = or_;
    stats.compute_pi_support(prob, ol, or_, out_pf.supp, out_pf.coi_gates);
    if (out_pf.supp.empty()) {
      // Constant 0 == 0 LSB (e.g., even-shifted product); allowed inside contiguous span.
      return true;
    }
    if (out_pf.coi_gates > max_coi * 2u + 16u) return false;
    return sorted_is_subset(out_pf.supp, union_supp);
  };

  std::unordered_set<uint32_t> unres_set;
  for (const auto& pf : cluster) unres_set.insert(pf.index);

  // Variant 1: Contiguous span [min_idx..max_idx] + adjacent low-bit completion.
  std::vector<PairFeature> contig;
  for (const auto& pf : cluster) contig.push_back(pf);
  for (uint32_t idx = min_idx; idx <= max_idx; ++idx) {
    if (unres_set.count(idx)) continue;
    PairFeature pf;
    if (po_fits_union(idx, pf)) contig.push_back(std::move(pf));
  }
  // Extend downward for low bits merged in Pass 1 (`min_idx - 1, min_idx - 2, ...`).
  for (uint32_t step = 1u; step <= 32u && min_idx >= step; ++step) {
    const uint32_t idx = min_idx - step;
    if (unres_set.count(idx)) break;
    PairFeature pf;
    if (!po_fits_union(idx, pf) || pf.supp.size() > min_unres_supp + 2u) break;
    contig.push_back(std::move(pf));
  }
  // Extend upward for descending-order low bits (`max_idx + 1, ...`).
  for (uint32_t step = 1u; step <= 32u && max_idx + step < prob.n_out; ++step) {
    const uint32_t idx = max_idx + step;
    if (unres_set.count(idx)) break;
    PairFeature pf;
    if (!po_fits_union(idx, pf) || pf.supp.size() > min_unres_supp + 2u) break;
    contig.push_back(std::move(pf));
  }

  for (auto& pf : contig) {
    pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
  }

  auto try_ordered = [&](std::vector<PairFeature> items, const std::string& tag) -> bool {
    if (items.size() < cfg.min_bundle_width || items.size() > cfg.max_bundle_width) {
      return false;
    }
    std::vector<std::pair<uint32_t, uint32_t>> pairs;
    std::vector<uint32_t> idxs;
    pairs.reserve(items.size());
    idxs.reserve(items.size());
    for (const auto& pf : items) {
      pairs.emplace_back(pf.ol, pf.or_);
      idxs.push_back(pf.index);
    }
    ArtBundleCandidate cand;
    if (!try_orient_and_verify_orig(prob, pairs, idxs, cfg, tag, cand)) {
      return false;
    }
    const size_t before = accepted.size();
    add_if_disjoint(cand, used_target, accepted);
    if (accepted.size() > before) {
      for (uint32_t idx : idxs) po_covered[idx] = 1u;
      return true;
    }
    return false;
  };

  auto run_orders = [&](std::vector<PairFeature> items, const std::string& pfx) -> bool {
    std::sort(items.begin(), items.end(), [](const PairFeature& a, const PairFeature& b) {
      return a.index < b.index;
    });
    if (try_ordered(items, pfx + "_asc")) return true;

    std::vector<PairFeature> desc = items;
    std::reverse(desc.begin(), desc.end());
    if (try_ordered(std::move(desc), pfx + "_desc")) return true;

    std::vector<PairFeature> struc = std::move(items);
    std::sort(struc.begin(), struc.end(), [](const PairFeature& a, const PairFeature& b) {
      if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
      if (a.depth != b.depth) return a.depth < b.depth;
      if (a.coi_gates != b.coi_gates) return a.coi_gates < b.coi_gates;
      return a.index < b.index;
    });
    return try_ordered(std::move(struc), pfx + "_struct");
  };

  if (run_orders(contig, "po_contig")) return true;

  // Variant 2: Split contiguous runs if `|contig| > max_bundle_width` or mixed widths.
  if (contig.size() > cfg.max_bundle_width) {
    std::sort(contig.begin(), contig.end(), [](const PairFeature& a, const PairFeature& b) {
      return a.index < b.index;
    });
    for (size_t off = 0u; off < contig.size(); off += cfg.max_bundle_width) {
      const size_t end = std::min(contig.size(), off + cfg.max_bundle_width);
      std::vector<PairFeature> slice(contig.begin() + off, contig.begin() + end);
      run_orders(std::move(slice), "po_split");
    }
    bool any_cov = false;
    for (const auto& pf : cluster) {
      if (po_covered[pf.index]) any_cov = true;
    }
    if (any_cov) return true;
  }

  // Variant 3: Non-contiguous / shuffled low-bit completion over all resolved POs.
  if (contig.size() == cluster.size()) {
    std::vector<PairFeature> completed = cluster;
    for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
      if (unres_set.count(idx) || po_covered[idx]) continue;
      PairFeature pf;
      if (po_fits_union(idx, pf) && !pf.supp.empty() && pf.supp.size() < min_unres_supp) {
        pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
        completed.push_back(std::move(pf));
      }
    }
    if (completed.size() > cluster.size() && run_orders(std::move(completed), "po_alllow")) {
      return true;
    }
  }

  // Variant 4: Uncompleted raw cluster (when all bits stayed unresolved).
  return run_orders(cluster, "po_raw");
}

inline std::vector<std::vector<PairFeature>> cluster_by_support(
    std::vector<PairFeature>& items) {
  std::vector<std::vector<PairFeature>> clusters;
  std::vector<uint8_t> assigned(items.size(), 0u);
  for (size_t i = 0u; i < items.size(); ++i) {
    if (assigned[i] || items[i].supp.empty()) continue;
    assigned[i] = 1u;
    std::vector<PairFeature> cl;
    cl.push_back(items[i]);
    std::vector<uint32_t> cl_supp = items[i].supp;
    bool grew = true;
    while (grew) {
      grew = false;
      for (size_t j = 0u; j < items.size(); ++j) {
        if (assigned[j] || items[j].supp.empty()) continue;
        if (supports_compatible(cl_supp, items[j].supp)) {
          assigned[j] = 1u;
          cl_supp.insert(cl_supp.end(), items[j].supp.begin(), items[j].supp.end());
          std::sort(cl_supp.begin(), cl_supp.end());
          cl_supp.erase(std::unique(cl_supp.begin(), cl_supp.end()), cl_supp.end());
          cl.push_back(items[j]);
          grew = true;
        }
      }
    }
    clusters.push_back(std::move(cl));
  }
  return clusters;
}

inline void detect_internal_bundles(
    const CecProb& prob,
    const OrigStats& stats,
    const std::vector<uint32_t>& remaining_pos,
    const std::vector<UnknownOrigPair>& unknown_pairs,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted) {
  if (remaining_pos.empty() || unknown_pairs.empty()) return;

  // Restrict to gates in backward COI of remaining unresolved POs.
  std::vector<uint32_t> rem_roots;
  rem_roots.reserve(remaining_pos.size() * 2u);
  for (uint32_t idx : remaining_pos) {
    rem_roots.push_back(prob.outs[idx].first);
    rem_roots.push_back(prob.outs[idx].second);
  }
  std::vector<uint8_t> in_rem_coi;
  mark_reachable(AigView::from_prob(prob), rem_roots, in_rem_coi);

  std::vector<uint8_t> seen_unk(prob.orig_len(), 0u);
  std::vector<PairFeature> unk_feats;
  for (const auto& up : unknown_pairs) {
    if (up.orig_gate <= prob.n_pi || up.orig_gate >= prob.orig_len()) continue;
    if (!in_rem_coi[up.orig_gate] || used_target[up.orig_gate]) continue;
    if (seen_unk[up.orig_gate]) continue;
    seen_unk[up.orig_gate] = 1u;
    PairFeature pf;
    pf.index = up.orig_gate;
    pf.ol = up.orig_gate << 1;
    pf.or_ = up.orig_other_lit;
    stats.compute_pi_support(prob, pf.ol, pf.or_, pf.supp, pf.coi_gates);
    pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
    if (!pf.supp.empty()) unk_feats.push_back(std::move(pf));
  }
  if (unk_feats.empty()) return;

  // Build fanout-in-rem-coi flag: true for nodes directly consumed by a gate in `in_rem_coi`.
  std::vector<uint32_t> merge_other(prob.orig_len(), kCecNone);
  for (const auto& mp : pass1_merges) {
    if (mp.orig_gate > prob.n_pi && mp.orig_gate < prob.orig_len() &&
        merge_other[mp.orig_gate] == kCecNone) {
      merge_other[mp.orig_gate] = mp.orig_other_lit;
    }
  }

  auto clusters = cluster_by_support(unk_feats);
  for (auto& cl : clusters) {
    if (cl.empty()) continue;
    // Mark strict internal backward cones of `cl` (excluding roots of `cl` themselves)
    // so internal partial products (e.g. `pp[0][1]`) are NOT mistaken for low output bits.
    std::vector<uint32_t> cl_children;
    for (const auto& pf : cl) {
      for (uint32_t root_lit : {pf.ol, pf.or_}) {
        const uint32_t r_nd = root_lit >> 1;
        if (r_nd > prob.n_pi) {
          const auto [l0, l1] = prob.gates[r_nd - (prob.n_pi + 1u)];
          cl_children.push_back(l0);
          cl_children.push_back(l1);
        }
      }
    }
    std::vector<uint8_t> in_cl_internal;
    mark_reachable(AigView::from_prob(prob), cl_children, in_cl_internal);

    std::vector<uint32_t> union_supp;
    uint64_t union_bloom = 0ULL;
    size_t min_unk_supp = SIZE_MAX;
    uint32_t max_cl_gate = 0u;
    for (const auto& pf : cl) {
      union_supp.insert(union_supp.end(), pf.supp.begin(), pf.supp.end());
      union_bloom |= stats.bloom64[pf.ol >> 1] | stats.bloom64[pf.or_ >> 1];
      min_unk_supp = std::min(min_unk_supp, pf.supp.size());
      max_cl_gate = std::max(max_cl_gate, std::max(pf.ol >> 1, pf.or_ >> 1));
    }
    std::sort(union_supp.begin(), union_supp.end());
    union_supp.erase(std::unique(union_supp.begin(), union_supp.end()), union_supp.end());

    // Pull low output bits from `pass1_merges`: in `in_rem_coi`, NOT strictly inside
    // `in_cl_internal`, support strictly inside `union_supp`, and smaller support than `cl`.
    std::vector<PairFeature> completed = cl;
    for (const auto& mp : pass1_merges) {
      const uint32_t g = mp.orig_gate;
      if (g <= prob.n_pi || g >= prob.orig_len() || g > max_cl_gate) continue;
      if (!in_rem_coi[g] || in_cl_internal[g] || seen_unk[g] || used_target[g]) continue;
      if ((stats.bloom64[g] & ~union_bloom) != 0ULL) continue;
      PairFeature pf;
      pf.index = g;
      pf.ol = g << 1;
      pf.or_ = mp.orig_other_lit;
      stats.compute_pi_support(prob, pf.ol, pf.or_, pf.supp, pf.coi_gates);
      if (pf.supp.empty() || pf.supp.size() >= min_unk_supp) continue;
      if (!sorted_is_subset(pf.supp, union_supp)) continue;
      pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
      completed.push_back(std::move(pf));
    }

    auto try_internal_order = [&](std::vector<PairFeature> items, const std::string& tag) -> bool {
      if (items.size() < cfg.min_bundle_width || items.size() > cfg.max_bundle_width) {
        return false;
      }
      std::vector<std::pair<uint32_t, uint32_t>> pairs;
      pairs.reserve(items.size());
      for (const auto& pf : items) pairs.emplace_back(pf.ol, pf.or_);
      ArtBundleCandidate cand;
      if (!try_orient_and_verify_orig(prob, pairs, {}, cfg, tag, cand)) {
        return false;
      }
      const size_t before = accepted.size();
      add_if_disjoint(cand, used_target, accepted);
      return accepted.size() > before;
    };

    std::vector<PairFeature> by_struct = completed;
    std::sort(by_struct.begin(), by_struct.end(), [](const PairFeature& a, const PairFeature& b) {
      if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
      if (a.depth != b.depth) return a.depth < b.depth;
      if (a.coi_gates != b.coi_gates) return a.coi_gates < b.coi_gates;
      return a.index < b.index;
    });
    if (try_internal_order(std::move(by_struct), "internal_struct")) continue;

    std::sort(completed.begin(), completed.end(), [](const PairFeature& a, const PairFeature& b) {
      return a.index < b.index;
    });
    try_internal_order(std::move(completed), "internal_gate_asc");
  }
}

}  // namespace detail

// Detect and ARiSCA-verify arithmetic word bundles on a CEC2 problem after Pass 1
// leaves `unresolved_pos` unresolved.
inline std::vector<ArtBundleCandidate> detect_art_word_bundles(
    const CecProb& prob,
    const std::vector<uint32_t>& unresolved_pos,
    const std::vector<UnknownOrigPair>& unknown_pairs,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg) {
  if (!cfg.spec_path.empty()) {
    return detail::load_spec_bundles(prob, cfg);
  }
  if (unresolved_pos.empty()) return {};

  const detail::OrigStats stats(prob);
  std::vector<detail::PairFeature> unres_feats;
  unres_feats.reserve(unresolved_pos.size());
  for (uint32_t idx : unresolved_pos) {
    detail::PairFeature pf;
    pf.index = idx;
    pf.ol = prob.outs[idx].first;
    pf.or_ = prob.outs[idx].second;
    stats.compute_pi_support(prob, pf.ol, pf.or_, pf.supp, pf.coi_gates);
    pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
    unres_feats.push_back(std::move(pf));
  }

  std::vector<uint8_t> used_target(prob.orig_len(), 0u);
  std::vector<uint8_t> po_covered(prob.n_out, 0u);
  std::vector<ArtBundleCandidate> accepted;

  auto clusters = detail::cluster_by_support(unres_feats);
  for (const auto& cl : clusters) {
    detail::try_po_bundle_variants(prob, stats, cl, cfg, used_target, accepted, po_covered);
  }

  std::vector<uint32_t> remaining_pos;
  for (uint32_t idx : unresolved_pos) {
    if (!po_covered[idx]) remaining_pos.push_back(idx);
  }
  if (!remaining_pos.empty()) {
    detail::detect_internal_bundles(
        prob, stats, remaining_pos, unknown_pairs, pass1_merges, cfg, used_target, accepted);
  }
  return accepted;
}

// Extract and verify `ArtCutHint` in Pass 2's working AIG (`waig`) right after `OP_STRASH`
// reaches `max_orig_gate + 1` and while `bundle.orig_targets[j]` are still unmerged.
inline bool build_pass2_art_cut_hint(
    const WorkingAig& waig,
    const std::vector<uint32_t>& subst,
    const ArtBundleCandidate& bundle,
    const ArtDetectConfig& cfg,
    ArtCutHint& out_hint) {
  const size_t w = bundle.orig_targets.size();
  out_hint.lhs.resize(w);
  out_hint.rhs.resize(w);
  out_hint.orig_targets = bundle.orig_targets;
  for (size_t j = 0u; j < w; ++j) {
    const uint32_t tgt = bundle.orig_targets[j];
    const uint32_t oth = bundle.orig_other_lits[j];
    out_hint.lhs[j] = subst[tgt];
    out_hint.rhs[j] = subst[oth >> 1] ^ (oth & 1u);
  }
  const detail::AigView waig_view = detail::AigView::from_waig(waig);
  detail::extract_aig_cut_and_cone(
      waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone);
  return detail::verify_with_arisca(
      waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone, cfg);
}

}  // namespace cec_tools
