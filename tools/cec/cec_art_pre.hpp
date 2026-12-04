#pragma once
// Core AIG cut/cone extraction, SAT equivalence helpers, bounded ARiSCA
// verification, and pre-ART operand-cone sweeper shared by `cec_art_detect.hpp`
// and `cec_hyb_gen.cpp`.

#include "cec_cdcl.hpp"
#include "cec_sim_cut.hpp"
#include "cec_wire.hpp"
#include "io.hpp"
#include "reduce.hpp"

#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstring>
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
  std::vector<uint32_t> re_strash_gates;
  std::vector<UnknownOrigPair> pre_art_merges;
  std::vector<uint32_t> covered_out_indices;
  std::string tag;
  arisca::RawAig verified_raw;
  bool has_verified_raw = false;
  bool was_promoted = false;
};

struct ArtDetectConfig {
  uint64_t arisca_deadline_ms = 2000ULL;
  bool deadline_explicit = false;
  uint64_t arisca_promo_ms = 60000ULL;
  bool promo_ms_explicit = false;
  size_t arisca_max_terms = 500'000ULL;
  size_t arisca_promo_max_terms = 2'000'000ULL;
  bool promo_max_terms_explicit = false;
  size_t arisca_max_steps = 2'000'000ULL;
  uint32_t min_bundle_width = 3u;
  uint32_t max_bundle_width = kCecMaxArtWidth;
  bool pre_art_sweep = true;
  bool enable_re_strash = true;
  uint64_t pre_art_merge_budget = 4000ULL;
  uint32_t pre_art_cut_limit = 8192u;
  uint32_t pre_art_max_supp = 12u;
  std::string spec_path;
  bool verbose = false;
};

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

namespace detail {

inline uint64_t splitmix64_art(uint64_t& x) {
  uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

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

// Extract `(cut_nodes, cone)` in `aig` for `lhs[0..w-1]` vs `rhs[0..w-1]`,
// stopping at the first shared boundary frontier `F` and eliminating ONLY
// algebraically dependent shared nodes (such as strashed partial products `a[0]&b[0]`)
// whose expansion introduces zero private single-owner leaves (so canonical
// merged upstream operand muxes `a_i, b_j` remain in `cut_nodes`).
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

  std::vector<uint8_t> shared(aig.len, 0u);
  for (uint32_t nd = 1u; nd <= aig.n_pi && nd < aig.len; ++nd) {
    if (in_l[nd] || in_r[nd]) shared[nd] = 1u;
  }
  for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
    if (in_l[nd] && in_r[nd]) shared[nd] = 1u;
  }

  // Initial frontier `F` (first shared nodes encountered from roots) and `C`.
  std::vector<uint8_t> in_F(aig.len, 0u);
  std::vector<uint8_t> in_C(aig.len, 0u);
  {
    std::vector<uint8_t> vis(aig.len, 0u);
    std::vector<uint32_t> stk;
    auto push_r = [&](uint32_t lit) {
      const uint32_t nd = lit >> 1;
      if (nd > 0u && nd < aig.len && !vis[nd]) {
        vis[nd] = 1u;
        stk.push_back(nd);
      }
    };
    for (uint32_t lit : lhs) push_r(lit);
    for (uint32_t lit : rhs) push_r(lit);
    while (!stk.empty()) {
      const uint32_t nd = stk.back();
      stk.pop_back();
      if (shared[nd] || nd <= aig.n_pi) {
        in_F[nd] = 1u;
        continue;
      }
      in_C[nd] = 1u;
      const auto [l0, l1] = aig.gate(nd);
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > 0u && !vis[ch]) {
          vis[ch] = 1u;
          stk.push_back(ch);
        }
      }
    }
  }

  constexpr uint32_t kOwnerMulti = 0xFFFFFFFFu;
  constexpr size_t kMaxExpandGates = 16u;
  std::vector<uint32_t> owner(aig.len, 0u);
  std::vector<uint8_t> used_by_C(aig.len, 0u);
  std::vector<uint32_t> stamp(aig.len, 0u);
  uint32_t cur_stamp = 0u;

  auto recompute_owners = [&]() {
    std::fill(owner.begin(), owner.end(), 0u);
    std::fill(used_by_C.begin(), used_by_C.end(), 0u);
    for (uint32_t nd = aig.len; nd-- > 1u;) {
      if (!in_l[nd] && !in_r[nd]) continue;
      uint32_t prop = 0u;
      bool from_c = false;
      if (in_F[nd]) {
        prop = nd;
      } else if (in_C[nd]) {
        prop = kOwnerMulti;
        from_c = true;
      } else {
        prop = owner[nd];
        if (prop == 0u) continue;
        if (shared[nd] && prop == kOwnerMulti) continue;
        from_c = (used_by_C[nd] != 0u);
      }
      if (nd <= aig.n_pi) continue;
      const auto [l0, l1] = aig.gate(nd);
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch == 0u) continue;
        if (from_c) used_by_C[ch] = 1u;
        if (in_F[ch]) continue;
        if (owner[ch] == 0u) {
          owner[ch] = prop;
        } else if (owner[ch] != prop) {
          owner[ch] = kOwnerMulti;
        }
      }
    }
  };

  auto try_expand_frontier = [&](uint32_t root_nd,
                                 std::vector<uint32_t>& out_internal,
                                 std::vector<uint32_t>& out_new_leaves) -> bool {
    out_internal.clear();
    out_new_leaves.clear();
    const uint32_t sv = ++cur_stamp;
    std::vector<uint32_t> stk;
    std::vector<uint32_t> priv_pis;
    bool touches_c_leaf = false;
    const auto [r0, r1] = aig.gate(root_nd);
    for (uint32_t ch : {r0 >> 1, r1 >> 1}) {
      if (ch > 0u && stamp[ch] != sv) {
        stamp[ch] = sv;
        stk.push_back(ch);
      }
    }
    while (!stk.empty()) {
      const uint32_t nd = stk.back();
      stk.pop_back();
      if (nd != root_nd && in_F[nd]) {
        if (used_by_C[nd]) touches_c_leaf = true;
        continue;
      }
      if (shared[nd] && owner[nd] == kOwnerMulti) {
        if (used_by_C[nd]) touches_c_leaf = true;
        out_new_leaves.push_back(nd);
        continue;
      }
      if (nd <= aig.n_pi) {
        priv_pis.push_back(nd);
        continue;
      }
      out_internal.push_back(nd);
      if (out_internal.size() > kMaxExpandGates) return false;
      const auto [l0, l1] = aig.gate(nd);
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > 0u && stamp[ch] != sv) {
          stamp[ch] = sv;
          stk.push_back(ch);
        }
      }
    }
    if (!priv_pis.empty()) {
      // Only absorb a small shared gate with a private PI (e.g. `~sel & d_k`)
      // when it shares a live cone variable (`used_by_C`), avoiding expansion
      // of standalone upstream operand muxes (`mux(sel, x0, x1)`).
      if (!touches_c_leaf || out_internal.size() > 3u || priv_pis.size() > 1u) {
        return false;
      }
      for (uint32_t pi : priv_pis) out_new_leaves.push_back(pi);
    }
    return true;
  };

  std::vector<uint32_t> exp_internal;
  std::vector<uint32_t> exp_leaves;
  for (int iter = 0; iter < 8; ++iter) {
    recompute_owners();
    bool changed = false;
    for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
      if (!in_F[nd]) continue;
      if (try_expand_frontier(nd, exp_internal, exp_leaves)) {
        in_F[nd] = 0u;
        in_C[nd] = 1u;
        for (uint32_t mid : exp_internal) {
          in_C[mid] = 1u;
        }
        for (uint32_t lf : exp_leaves) {
          if (!in_C[lf]) in_F[lf] = 1u;
        }
        changed = true;
      }
    }
    if (!changed) break;
  }

  size_t pi_coi_cnt = 0u;
  for (uint32_t nd = 1u; nd <= aig.n_pi && nd < aig.len; ++nd) {
    if (in_l[nd] || in_r[nd]) ++pi_coi_cnt;
  }
  for (uint32_t nd = 1u; nd < aig.len; ++nd) {
    if (in_F[nd]) {
      out_cut_nodes.push_back(nd);
    } else if (in_C[nd]) {
      out_cone.push_back(nd);
    }
  }
  // If internal frontier splitting produced more cut leaves than reachable PIs,
  // collapsing to the PI cut strictly reduces cut width and avoids breaking
  // downstream HA/FA extraction across partial-product cut boundaries.
  if (out_cut_nodes.size() > pi_coi_cnt) {
    out_cut_nodes.clear();
    out_cone.clear();
    for (uint32_t nd = 1u; nd <= aig.n_pi && nd < aig.len; ++nd) {
      if (in_l[nd] || in_r[nd]) out_cut_nodes.push_back(nd);
    }
    for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
      if (in_l[nd] || in_r[nd]) out_cone.push_back(nd);
    }
    return;
  }

  // 256-bit cut consistency check + 4-step iterative selective cut widening.
  using Sim256 = std::array<uint64_t, 4>;
  auto check_cut_sim_valid = [&](const std::vector<uint32_t>& cut_nds,
                                 const std::vector<uint32_t>& cone_nds,
                                 std::vector<Sim256>& vals,
                                 const std::vector<Sim256>* override_cut,
                                 const std::vector<uint8_t>* use_override,
                                 std::vector<uint8_t>* bad_out_mask) -> bool {
    if (vals.size() < aig.len) vals.resize(aig.len, Sim256{});
    vals[0] = Sim256{0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    for (uint32_t c : cut_nds) {
      if (override_cut != nullptr && use_override != nullptr && (*use_override)[c] != 0u) {
        vals[c] = (*override_cut)[c];
      } else {
        for (size_t w = 0u; w < 4u; ++w) vals[c][w] = splitmix64_art(rng);
      }
    }
    for (uint32_t nd : cone_nds) {
      const auto [l0, l1] = aig.gate(nd);
      const uint64_t m0 = (l0 & 1u) ? ~0ULL : 0ULL;
      const uint64_t m1 = (l1 & 1u) ? ~0ULL : 0ULL;
      const Sim256& v0 = vals[l0 >> 1];
      const Sim256& v1 = vals[l1 >> 1];
      Sim256& dst = vals[nd];
      for (size_t w = 0u; w < 4u; ++w) {
        dst[w] = (v0[w] ^ m0) & (v1[w] ^ m1);
      }
    }
    bool all_ok = true;
    if (bad_out_mask != nullptr) bad_out_mask->assign(lhs.size(), 0u);
    for (size_t j = 0u; j < lhs.size(); ++j) {
      const uint32_t la = lhs[j];
      const uint32_t lb = rhs[j];
      const uint64_t flip = ((la ^ lb) & 1u) ? ~0ULL : 0ULL;
      const Sim256& va = vals[la >> 1];
      const Sim256& vb = vals[lb >> 1];
      bool eq = true;
      for (size_t w = 0u; w < 4u; ++w) {
        if ((va[w] ^ vb[w] ^ flip) != 0ULL) {
          eq = false;
          break;
        }
      }
      if (!eq) {
        all_ok = false;
        if (bad_out_mask != nullptr) (*bad_out_mask)[j] = 1u;
      }
    }
    return all_ok;
  };

  std::vector<Sim256> sim_vals(aig.len, Sim256{});
  std::vector<uint8_t> bad_outs;
  if (check_cut_sim_valid(out_cut_nodes, out_cone, sim_vals, nullptr, nullptr, &bad_outs)) {
    return;
  }

  // Check PI-level consistency once; skip widening on genuinely non-equivalent cuts.
  std::vector<Sim256> pi_vals(aig.len, Sim256{});
  {
    uint64_t rng = 0xD1B54A32D192ED03ULL;
    for (uint32_t pi = 1u; pi <= aig.n_pi && pi < aig.len; ++pi) {
      for (size_t w = 0u; w < 4u; ++w) pi_vals[pi][w] = splitmix64_art(rng);
    }
    for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
      if (!in_l[nd] && !in_r[nd]) continue;
      const auto [l0, l1] = aig.gate(nd);
      const uint64_t m0 = (l0 & 1u) ? ~0ULL : 0ULL;
      const uint64_t m1 = (l1 & 1u) ? ~0ULL : 0ULL;
      const Sim256& v0 = pi_vals[l0 >> 1];
      const Sim256& v1 = pi_vals[l1 >> 1];
      for (size_t w = 0u; w < 4u; ++w) {
        pi_vals[nd][w] = (v0[w] ^ m0) & (v1[w] ^ m1);
      }
    }
    for (size_t j = 0u; j < lhs.size(); ++j) {
      const uint32_t la = lhs[j];
      const uint32_t lb = rhs[j];
      const uint64_t flip = ((la ^ lb) & 1u) ? ~0ULL : 0ULL;
      const Sim256& va = pi_vals[la >> 1];
      const Sim256& vb = pi_vals[lb >> 1];
      for (size_t w = 0u; w < 4u; ++w) {
        if ((va[w] ^ vb[w] ^ flip) != 0ULL) {
          return;
        }
      }
    }
  }

  const size_t max_widen_cut =
      std::max<size_t>(256u, static_cast<size_t>(aig.n_pi));
  if (out_cut_nodes.size() > std::max<size_t>(512u, 2u * max_widen_cut)) {
    return;
  }

  std::vector<Sim256> pi_supp(aig.len, Sim256{});
  for (uint32_t pi = 1u; pi <= aig.n_pi && pi < aig.len; ++pi) {
    const uint32_t b = (pi - 1u) & 255u;
    pi_supp[pi][b >> 6] |= 1ULL << (b & 63u);
  }
  for (uint32_t nd = aig.n_pi + 1u; nd < aig.len; ++nd) {
    if (!in_l[nd] && !in_r[nd]) continue;
    const auto [l0, l1] = aig.gate(nd);
    for (size_t w = 0u; w < 4u; ++w) {
      pi_supp[nd][w] = pi_supp[l0 >> 1][w] | pi_supp[l1 >> 1][w];
    }
  }

  for (int step = 0; step < 4; ++step) {
    std::vector<uint32_t> int_cuts;
    for (uint32_t c : out_cut_nodes) {
      if (c > aig.n_pi) int_cuts.push_back(c);
    }
    if (int_cuts.empty()) break;

    const size_t nc = int_cuts.size();
    std::vector<uint32_t> uf(nc);
    for (size_t i = 0u; i < nc; ++i) uf[i] = static_cast<uint32_t>(i);
    auto uf_find = [&](uint32_t x) {
      while (uf[x] != x) {
        uf[x] = uf[uf[x]];
        x = uf[x];
      }
      return x;
    };
    for (size_t i = 0u; i < nc; ++i) {
      const Sim256& sa = pi_supp[int_cuts[i]];
      for (size_t j = i + 1u; j < nc; ++j) {
        const Sim256& sb = pi_supp[int_cuts[j]];
        bool overlap = false;
        for (size_t w = 0u; w < 4u; ++w) {
          if ((sa[w] & sb[w]) != 0ULL) {
            overlap = true;
            break;
          }
        }
        if (overlap) {
          const uint32_t ra = uf_find(static_cast<uint32_t>(i));
          const uint32_t rb = uf_find(static_cast<uint32_t>(j));
          if (ra != rb) uf[rb] = ra;
        }
      }
    }

    // Find internal cuts reachable from mismatching outputs.
    std::vector<uint8_t> in_bad_coi(aig.len, 0u);
    {
      std::vector<uint32_t> stk;
      for (size_t j = 0u; j < lhs.size(); ++j) {
        if (j < bad_outs.size() && bad_outs[j] == 0u) continue;
        for (uint32_t lit : {lhs[j], rhs[j]}) {
          const uint32_t nd = lit >> 1;
          if (nd > 0u && nd < aig.len && !in_bad_coi[nd]) {
            in_bad_coi[nd] = 1u;
            stk.push_back(nd);
          }
        }
      }
      while (!stk.empty()) {
        const uint32_t nd = stk.back();
        stk.pop_back();
        if (in_F[nd] || nd <= aig.n_pi) continue;
        const auto [l0, l1] = aig.gate(nd);
        for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
          if (ch > 0u && !in_bad_coi[ch]) {
            in_bad_coi[ch] = 1u;
            stk.push_back(ch);
          }
        }
      }
    }

    std::vector<std::vector<uint32_t>> comps(nc);
    for (size_t i = 0u; i < nc; ++i) {
      comps[uf_find(static_cast<uint32_t>(i))].push_back(int_cuts[i]);
    }
    std::vector<uint32_t> widen_seeds;
    std::vector<uint8_t> use_pi_override(aig.len, 1u);
    for (size_t ci = 0u; ci < nc; ++ci) {
      if (comps[ci].empty()) continue;
      bool touches_bad = false;
      for (uint32_t c : comps[ci]) {
        if (in_bad_coi[c]) {
          touches_bad = true;
          break;
        }
      }
      if (!touches_bad) continue;
      for (uint32_t c : comps[ci]) use_pi_override[c] = 0u;
      const bool ok_with_comp_rand = check_cut_sim_valid(
          out_cut_nodes, out_cone, sim_vals, &pi_vals, &use_pi_override, nullptr);
      for (uint32_t c : comps[ci]) use_pi_override[c] = 1u;
      if (!ok_with_comp_rand) {
        widen_seeds.insert(widen_seeds.end(), comps[ci].begin(), comps[ci].end());
      }
    }
    if (widen_seeds.empty()) {
      for (uint32_t c : int_cuts) {
        if (in_bad_coi[c]) widen_seeds.push_back(c);
      }
    }
    if (widen_seeds.empty()) break;

    const int expand_depth = (step == 0) ? 2 : (step == 1) ? 4 : (step == 2) ? 8 : 1024;
    std::vector<uint8_t> next_F = in_F;
    std::vector<uint8_t> next_C = in_C;
    std::vector<uint32_t> bfs_q;
    std::vector<int> bfs_d;
    std::vector<uint8_t> bfs_vis(aig.len, 0u);
    std::vector<uint32_t> frontier_add;
    for (uint32_t s : widen_seeds) {
      if (s > aig.n_pi && !bfs_vis[s]) {
        bfs_vis[s] = 1u;
        bfs_q.push_back(s);
        bfs_d.push_back(0);
      }
    }
    for (size_t qh = 0u; qh < bfs_q.size(); ++qh) {
      const uint32_t nd = bfs_q[qh];
      const int d = bfs_d[qh];
      if (nd <= aig.n_pi || d >= expand_depth) {
        frontier_add.push_back(nd);
        continue;
      }
      next_F[nd] = 0u;
      next_C[nd] = 1u;
      const auto [l0, l1] = aig.gate(nd);
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch == 0u || next_C[ch] || bfs_vis[ch]) continue;
        if (next_F[ch]) {
          frontier_add.push_back(ch);
          continue;
        }
        if (ch <= aig.n_pi || d + 1 >= expand_depth) {
          frontier_add.push_back(ch);
        } else {
          bfs_vis[ch] = 1u;
          bfs_q.push_back(ch);
          bfs_d.push_back(d + 1);
        }
      }
    }
    for (uint32_t fnd : frontier_add) {
      if (fnd > 0u && !next_C[fnd]) next_F[fnd] = 1u;
    }

    std::vector<uint32_t> cand_cut;
    std::vector<uint32_t> cand_cone;
    for (uint32_t nd = 1u; nd < aig.len; ++nd) {
      if (next_F[nd]) cand_cut.push_back(nd);
      else if (next_C[nd]) cand_cone.push_back(nd);
    }
    const size_t step_cut_cap =
        (step < 3) ? std::max<size_t>(max_widen_cut, out_cut_nodes.size() + 64u) : max_widen_cut;
    if (cand_cut.size() > step_cut_cap || cand_cone.size() > 250'000u) {
      break;
    }
    in_F = std::move(next_F);
    in_C = std::move(next_C);
    out_cut_nodes = std::move(cand_cut);
    out_cone = std::move(cand_cone);
    if (check_cut_sim_valid(out_cut_nodes, out_cone, sim_vals, nullptr, nullptr, &bad_outs)) {
      break;
    }
  }
}

inline uint64_t effective_arisca_deadline_ms(const ArtDetectConfig& cfg) {
  uint64_t ms = cfg.arisca_deadline_ms;
#if defined(__SANITIZE_ADDRESS__)
  if (!cfg.deadline_explicit && ms > 0ULL) {
    ms = std::max<uint64_t>(ms * 8ULL, 15000ULL);
  }
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(undefined_behavior_sanitizer)
  if (!cfg.deadline_explicit && ms > 0ULL) {
    ms = std::max<uint64_t>(ms * 8ULL, 15000ULL);
  }
#endif
#endif
  return ms;
}

inline bool run_arisca_bounded(const arisca::RawAig& raw,
                               const arisca::SolveConfig& sc,
                               uint64_t wall_ms) {
  if (wall_ms == 0ULL) {
    return arisca::solve_aig(raw, sc).status == arisca::SolveStatus::Ok;
  }
  int pfd[2] = {-1, -1};
  if (pipe(pfd) != 0) {
    return arisca::solve_aig(raw, sc).status == arisca::SolveStatus::Ok;
  }
  const pid_t pid = fork();
  if (pid < 0) {
    close(pfd[0]);
    close(pfd[1]);
    return arisca::solve_aig(raw, sc).status == arisca::SolveStatus::Ok;
  }
  if (pid == 0) {
    close(pfd[0]);
    const arisca::SolveOutcome out = arisca::solve_aig(raw, sc);
    const uint8_t ok = (out.status == arisca::SolveStatus::Ok) ? 1u : 0u;
    ssize_t wr = write(pfd[1], &ok, 1);
    (void)wr;
    close(pfd[1]);
    _exit(0);
  }
  close(pfd[1]);
  const auto deadline =
      std::chrono::steady_clock::now() + std::chrono::milliseconds(wall_ms);
  uint8_t ok_byte = 0u;
  bool got_res = false;
  while (true) {
    const auto now = std::chrono::steady_clock::now();
    if (now >= deadline) break;
    const auto rem_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
    const int wait_ms = static_cast<int>(std::max<int64_t>(1, rem_ms));
    struct pollfd pf{pfd[0], POLLIN, 0};
    const int pr = poll(&pf, 1, wait_ms);
    if (pr < 0) {
      if (errno == EINTR) continue;
      break;
    }
    if (pr == 0) break;
    if (pf.revents & (POLLIN | POLLHUP)) {
      const ssize_t rd = read(pfd[0], &ok_byte, 1);
      if (rd == 1) got_res = true;
      break;
    }
  }
  close(pfd[0]);
  if (!got_res) {
    kill(pid, SIGKILL);
  }
  int status = 0;
  while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {
  }
  return got_res && ok_byte != 0u;
}

inline uint64_t effective_arisca_promo_ms(const ArtDetectConfig& cfg) {
  if (cfg.promo_ms_explicit) {
    return cfg.arisca_promo_ms;
  }
  if (cfg.deadline_explicit) {
    return cfg.arisca_deadline_ms;
  }
  uint64_t ms = std::max<uint64_t>(cfg.arisca_promo_ms, effective_arisca_deadline_ms(cfg));
#if defined(__SANITIZE_ADDRESS__)
  if (ms > 0ULL) {
    ms = std::max<uint64_t>(ms, cfg.arisca_promo_ms * 8ULL);
  }
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(undefined_behavior_sanitizer)
  if (ms > 0ULL) {
    ms = std::max<uint64_t>(ms, cfg.arisca_promo_ms * 8ULL);
  }
#endif
#endif
  return ms;
}

inline size_t effective_arisca_promo_max_terms(const ArtDetectConfig& cfg) {
  if (cfg.promo_max_terms_explicit) {
    return cfg.arisca_promo_max_terms;
  }
  return std::max<size_t>(cfg.arisca_max_terms, cfg.arisca_promo_max_terms);
}

inline bool build_arisca_raw_aig(const AigView& aig,
                                 const std::vector<uint32_t>& lhs,
                                 const std::vector<uint32_t>& rhs,
                                 const std::vector<uint32_t>& cut_nodes,
                                 const std::vector<uint32_t>& cone,
                                 arisca::RawAig& out_raw) {
  const size_t w = lhs.size();
  if (w == 0u || w > kCecMaxArtWidth || rhs.size() != w) return false;
  if (cut_nodes.size() + cone.size() >= aig.len) return false;
  if (cone.size() > 300'000u) return false;

  std::vector<uint32_t> n2l(aig.len, kCecNone);
  n2l[0] = 0u;
  uint32_t nv = 1u;
  for (uint32_t nd : cut_nodes) {
    if (nd == 0u || nd >= aig.len || n2l[nd] != kCecNone) return false;
    n2l[nd] = nv++;
  }

  out_raw = arisca::RawAig{};
  out_raw.n_in = static_cast<uint32_t>(cut_nodes.size());
  out_raw.ands.reserve(cone.size());
  for (uint32_t nd : cone) {
    if (nd <= aig.n_pi || nd >= aig.len || n2l[nd] != kCecNone) return false;
    const auto [l0, l1] = aig.gate(nd);
    const uint32_t v0 = n2l[l0 >> 1];
    const uint32_t v1 = n2l[l1 >> 1];
    if (v0 == kCecNone || v1 == kCecNone) return false;
    uint32_t r0 = (v0 << 1) | (l0 & 1u);
    uint32_t r1 = (v1 << 1) | (l1 & 1u);
    if (r0 < r1) std::swap(r0, r1);
    out_raw.ands.push_back(arisca::AndGate{r0, r1});
    n2l[nd] = nv++;
  }

  out_raw.outs.reserve(2u * w);
  for (size_t j = 0u; j < w; ++j) {
    const uint32_t lit = lhs[j];
    const uint32_t v = n2l[lit >> 1];
    if (v == kCecNone) return false;
    out_raw.outs.push_back((v << 1) | (lit & 1u));
  }
  for (size_t j = 0u; j < w; ++j) {
    const uint32_t lit = rhs[j];
    const uint32_t v = n2l[lit >> 1];
    if (v == kCecNone) return false;
    out_raw.outs.push_back((v << 1) | (lit & 1u));
  }
  return true;
}

inline bool raw_aig_equal(const arisca::RawAig& a, const arisca::RawAig& b) {
  if (a.n_in != b.n_in || a.outs != b.outs || a.ands.size() != b.ands.size()) {
    return false;
  }
  for (size_t i = 0u; i < a.ands.size(); ++i) {
    if (a.ands[i].rhs0 != b.ands[i].rhs0 || a.ands[i].rhs1 != b.ands[i].rhs1) {
      return false;
    }
  }
  return true;
}

inline bool verify_raw_with_arisca(const arisca::RawAig& raw,
                                   uint64_t wall_ms,
                                   size_t max_terms,
                                   size_t max_steps) {
  if (arisca::sim_finds_cex(raw, arisca::SpecKind::Miter)) {
    return false;
  }
  arisca::SolveConfig sc;
  sc.spec = arisca::SpecKind::Miter;
  sc.deadline_ms = wall_ms;
  sc.max_terms = max_terms;
  sc.max_steps = max_steps;
  sc.threads = 1u;
  sc.cap_heavy_fallback = true;
  return run_arisca_bounded(raw, sc, wall_ms);
}

inline bool verify_with_arisca(const AigView& aig,
                               const std::vector<uint32_t>& lhs,
                               const std::vector<uint32_t>& rhs,
                               const std::vector<uint32_t>& cut_nodes,
                               const std::vector<uint32_t>& cone,
                               const ArtDetectConfig& cfg,
                               uint64_t wall_ms,
                               size_t max_terms,
                               arisca::RawAig* out_raw = nullptr) {
  arisca::RawAig raw;
  if (!build_arisca_raw_aig(aig, lhs, rhs, cut_nodes, cone, raw)) {
    return false;
  }
  if (!verify_raw_with_arisca(raw, wall_ms, max_terms, cfg.arisca_max_steps)) {
    return false;
  }
  if (out_raw != nullptr) {
    *out_raw = std::move(raw);
  }
  return true;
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
  uint32_t index = 0u;
  uint32_t ol = 0u;
  uint32_t or_ = 0u;
  uint32_t outer_ol = 0u;
  uint32_t outer_or = 0u;
  bool peeled = false;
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
  return (inter * 4u >= min_sz * 3u) || (inter * 2u >= uni);
}

// Pre-ART swept AIG state over the backward cone of unresolved/spec bundles.
// Sweeps narrow-support / mux-select upstream operand cones via SAT while
// blocking internal partial-product/compressor arithmetic nodes so canonical
// operand literals (`a_i`, `b_j`) are shared BEFORE ARiSCA cut extraction.
struct PreArtSwept {
  uint32_t n_pi = 0u;
  uint32_t orig_len = 0u;
  WorkingAig pre_waig;
  std::vector<uint32_t> pre_subst;
  std::vector<UnknownOrigPair> pre_merges;

  PreArtSwept(const CecProb& prob,
              const std::vector<uint32_t>& roots,
              const std::vector<UnknownOrigPair>& pass1_merges,
              const ArtDetectConfig& cfg,
              const std::vector<uint64_t>* orig_sim,
              uint32_t sim_words,
              const std::vector<UnknownOrigPair>& force_merges = {},
              bool allow_normal_sweep = true)
      : n_pi(prob.n_pi),
        orig_len(prob.orig_len()),
        pre_waig(prob.n_pi, std::max<uint32_t>(1024u, prob.n_gates)),
        pre_subst(prob.orig_len(), 0u) {
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      pre_subst[i] = 2u * i;
    }

    std::vector<uint8_t> in_B;
    mark_reachable(AigView::from_prob(prob), roots, in_B);

    const bool do_normal_sweep = (cfg.pre_art_sweep && allow_normal_sweep);
    if ((!do_normal_sweep && force_merges.empty()) || roots.empty()) {
      for (uint32_t g = n_pi + 1u; g < orig_len; ++g) {
        if (!in_B[g]) continue;
        const auto [l0, l1] = prob.gates[g - (n_pi + 1u)];
        const uint32_t s0 = pre_subst[l0 >> 1] ^ (l0 & 1u);
        const uint32_t s1 = pre_subst[l1 >> 1] ^ (l1 & 1u);
        pre_subst[g] = pre_waig.mk_and(s0, s1);
      }
      return;
    }

    // 1. Local PI bitset support sizes inside `in_B`.
    std::vector<uint32_t> pi_local(n_pi + 1u, kCecNone);
    uint32_t k_pi = 0u;
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      if (in_B[i]) pi_local[i] = k_pi++;
    }
    const bool use_exact_supp = (k_pi > 0u && k_pi <= 1024u);
    const size_t n_words = use_exact_supp ? ((k_pi + 63u) / 64u) : 1u;
    std::vector<uint64_t> supp_bits(static_cast<size_t>(orig_len) * n_words, 0ULL);
    std::vector<uint32_t> supp_sz(orig_len, 0u);
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      if (!in_B[i]) continue;
      if (use_exact_supp) {
        const uint32_t li = pi_local[i];
        supp_bits[static_cast<size_t>(i) * n_words + (li >> 6)] = 1ULL << (li & 63u);
      } else {
        supp_bits[i] = 1ULL << ((i - 1u) & 63u);
      }
      supp_sz[i] = 1u;
    }

    auto supp_is_subset = [&](uint32_t a, uint32_t b) -> bool {
      if (a == 0u) return true;
      if (b == 0u) return false;
      const uint64_t* pa = &supp_bits[static_cast<size_t>(a) * n_words];
      const uint64_t* pb = &supp_bits[static_cast<size_t>(b) * n_words];
      for (size_t w = 0u; w < n_words; ++w) {
        if ((pa[w] & ~pb[w]) != 0ULL) return false;
      }
      return true;
    };

    // Track exact literal-pair AND occurrences (nearest gate ids) and detect HA/FA/mux patterns.
    auto lit_pair_key = [](uint32_t a, uint32_t b) -> uint64_t {
      if (a > b) std::swap(a, b);
      return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
    };
    std::unordered_map<uint64_t, std::vector<uint32_t>> lit_pair_gates;
    lit_pair_gates.reserve(prob.n_gates / 2u + 16u);
    std::vector<uint32_t> fanout_B(orig_len, 0u);
    for (uint32_t g = n_pi + 1u; g < orig_len; ++g) {
      if (!in_B[g]) continue;
      const auto [l0, l1] = prob.gates[g - (n_pi + 1u)];
      const uint32_t n0 = l0 >> 1;
      const uint32_t n1 = l1 >> 1;
      if (n0 > 0u) ++fanout_B[n0];
      if (n1 > 0u && n1 != n0) ++fanout_B[n1];
      if (n0 > 0u && n1 > 0u) {
        auto& vec = lit_pair_gates[lit_pair_key(l0, l1)];
        if (vec.size() < 8u) vec.push_back(g);
      }
    }

    auto has_nearby_carry = [&](uint32_t xor_g, uint32_t and_nd, uint32_t a0, uint32_t a1) -> bool {
      if (fanout_B[and_nd] >= 2u) return true;
      auto it = lit_pair_gates.find(lit_pair_key(a0, a1));
      if (it == lit_pair_gates.end()) return false;
      for (uint32_t cg : it->second) {
        if (cg == and_nd) continue;
        const uint32_t dist = (cg > xor_g) ? (cg - xor_g) : (xor_g - cg);
        if (dist <= 16u) return true;
      }
      return false;
    };

    std::vector<uint8_t> is_core_arith(orig_len, 0u);
    std::vector<uint8_t> is_mux_node(orig_len, 0u);
    for (uint32_t g = n_pi + 1u; g < orig_len; ++g) {
      if (!in_B[g]) continue;
      const auto [l0, l1] = prob.gates[g - (n_pi + 1u)];
      const uint32_t n0 = l0 >> 1;
      const uint32_t n1 = l1 >> 1;
      uint32_t cnt_pop = 0u;
      const uint64_t* p0 = &supp_bits[static_cast<size_t>(n0) * n_words];
      const uint64_t* p1 = &supp_bits[static_cast<size_t>(n1) * n_words];
      uint64_t* pd = &supp_bits[static_cast<size_t>(g) * n_words];
      for (size_t w = 0u; w < n_words; ++w) {
        pd[w] = p0[w] | p1[w];
        cnt_pop += static_cast<uint32_t>(std::popcount(pd[w]));
      }
      supp_sz[g] = cnt_pop;

      bool local_and_or_mux = false;
      bool local_xor_mux = false;
      bool local_ha = false;
      if ((l0 & 1u) != 0u && (l1 & 1u) != 0u && n0 > n_pi && n1 > n_pi) {
        const auto [a0, a1] = prob.gates[n0 - (n_pi + 1u)];
        const auto [b0, b1] = prob.gates[n1 - (n_pi + 1u)];
        // XOR root: ~(~(x&y) & ~(~x&~y))
        const bool is_xor =
            (a0 == (b0 ^ 1u) && a1 == (b1 ^ 1u)) ||
            (a0 == (b1 ^ 1u) && a1 == (b0 ^ 1u));
        if (is_xor) {
          const uint32_t u = a0 >> 1;
          const uint32_t v = a1 >> 1;
          const bool indep = !supp_is_subset(u, v) && !supp_is_subset(v, u);
          const bool has_carry =
              has_nearby_carry(g, n0, a0, a1) || has_nearby_carry(g, n1, b0, b1);
          if (has_carry || is_core_arith[u] || is_core_arith[v]) {
            local_ha = true;
            is_core_arith[n0] = 1u;
            is_core_arith[n1] = 1u;
          } else if (!indep) {
            // XOR-based mux `f ^ (s & (t ^ f))` has `supp(f) ⊆ supp(s & (t ^ f))` and no carry.
            local_xor_mux = true;
          }
        } else if (a0 == (b0 ^ 1u) || a0 == (b1 ^ 1u) ||
                   a1 == (b0 ^ 1u) || a1 == (b1 ^ 1u)) {
          // 2:1 AND-OR mux root: OR(s & t, ~s & f)
          local_and_or_mux = true;
        }
      }
      if (local_ha || is_core_arith[n0] || is_core_arith[n1]) {
        is_core_arith[g] = 1u;
      } else if (local_and_or_mux || local_xor_mux) {
        is_mux_node[g] = 1u;
      }
    }

    // 2. Map forced outer-mux (selector/hold) merges inside `in_B`.
    (void)pass1_merges;
    std::vector<uint32_t> force_map(orig_len, kCecNone);
    for (const auto& fm : force_merges) {
      if (fm.orig_gate > n_pi && fm.orig_gate < orig_len && in_B[fm.orig_gate] &&
          (fm.orig_other_lit >> 1) < fm.orig_gate &&
          force_map[fm.orig_gate] == kCecNone) {
        force_map[fm.orig_gate] = fm.orig_other_lit;
      }
    }

    // 3. Build `pre_waig` and sweep narrow-support / mux-select upstream cones.
    constexpr uint32_t kBaseWords = 6u;
    std::vector<uint64_t> new_sim((n_pi + 1u) * kBaseWords, 0ULL);
    if (orig_sim != nullptr && sim_words >= kBaseWords &&
        orig_sim->size() >= static_cast<size_t>(n_pi + 1u) * sim_words) {
      for (uint32_t i = 1u; i <= n_pi; ++i) {
        for (uint32_t w = 0u; w < kBaseWords; ++w) {
          new_sim[static_cast<size_t>(i) * kBaseWords + w] =
              (*orig_sim)[static_cast<size_t>(i) * sim_words + w];
        }
      }
    } else {
      uint64_t rng = 0x5EED2026ULL;
      for (uint32_t i = 1u; i <= n_pi; ++i) {
        uint64_t* row = &new_sim[static_cast<size_t>(i) * kBaseWords];
        for (uint32_t w = 0u; w < kBaseWords; ++w) {
          uint64_t v = splitmix64_art(rng);
          if (w == 0u) {
            v &= ~1ULL;
            v |= 2ULL;
          }
          row[w] = v;
        }
      }
      const uint32_t walk0 = std::min(n_pi, 62u);
      for (uint32_t k = 0u; k < walk0; ++k) {
        const uint32_t p = 2u + k;
        for (uint32_t j = 0u; j < walk0; ++j) {
          uint64_t* rj = &new_sim[static_cast<size_t>(j + 1u) * kBaseWords];
          if (j == k) rj[0] |= (1ULL << p);
          else rj[0] &= ~(1ULL << p);
        }
      }
      if (n_pi > 62u) {
        const uint32_t walk1 = std::min(n_pi, 126u);
        for (uint32_t k = 62u; k < walk1; ++k) {
          const uint32_t p = k - 62u;
          for (uint32_t j = 62u; j < walk1; ++j) {
            uint64_t* rj = &new_sim[static_cast<size_t>(j + 1u) * kBaseWords];
            if (j == k) rj[1] |= (1ULL << p);
            else rj[1] &= ~(1ULL << p);
          }
        }
      }
    }

    std::vector<uint32_t> waig_origin(n_pi + 1u, 0u);
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      waig_origin[i] = 2u * i;
    }
    std::vector<uint64_t> cex_sim(n_pi + 1u, 0ULL);
    uint64_t cex_mask = 0ULL;
    uint32_t cex_slot = 0u;

    auto append_new_sim = [&](uint32_t nid, uint32_t l, uint32_t r) {
      if (new_sim.size() < static_cast<size_t>(nid + 1u) * kBaseWords) {
        new_sim.resize(static_cast<size_t>(nid + 1u) * kBaseWords, 0ULL);
      }
      const uint64_t ml = (l & 1u) ? ~0ULL : 0ULL;
      const uint64_t mr = (r & 1u) ? ~0ULL : 0ULL;
      const uint64_t* sl = &new_sim[static_cast<size_t>(l >> 1) * kBaseWords];
      const uint64_t* sr = &new_sim[static_cast<size_t>(r >> 1) * kBaseWords];
      uint64_t* dst = &new_sim[static_cast<size_t>(nid) * kBaseWords];
      for (uint32_t w = 0u; w < kBaseWords; ++w) {
        dst[w] = (sl[w] ^ ml) & (sr[w] ^ mr);
      }
      if (cex_sim.size() < nid + 1u) cex_sim.resize(nid + 1u, 0ULL);
      if (cex_mask != 0ULL) {
        cex_sim[nid] = (cex_sim[l >> 1] ^ ((l & 1u) ? cex_mask : 0ULL)) &
                       (cex_sim[r >> 1] ^ ((r & 1u) ? cex_mask : 0ULL));
      }
    };

    auto record_pi_cex = [&](const std::vector<uint8_t>& pi_bits) {
      const uint32_t b = cex_slot & 63u;
      ++cex_slot;
      const uint64_t bit = 1ULL << b;
      cex_mask |= bit;
      cex_sim[0] &= ~bit;
      for (uint32_t i = 0u; i < n_pi; ++i) {
        if (pi_bits[i]) cex_sim[i + 1u] |= bit;
        else cex_sim[i + 1u] &= ~bit;
      }
      for (uint32_t nid = n_pi + 1u; nid < pre_waig.new_len(); ++nid) {
        const auto [l0, l1] = pre_waig.gate(nid);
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
      for (uint32_t w = 0u; w < kBaseWords; ++w) {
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
    sig_map.reserve(prob.n_gates / 2u + n_pi + 16u);
    {
      uint32_t p = 0u;
      sig_map[norm_key(0u, p)].push_back(0u);
      for (uint32_t i = 1u; i <= n_pi; ++i) {
        const uint32_t lit = 2u * i;
        SigKey k = norm_key(lit, p);
        sig_map[k].push_back(lit ^ p);
      }
    }

    std::vector<uint32_t> cone_stamp(do_normal_sweep ? orig_len : 0u, 0u);
    std::vector<uint32_t> cone_stk;
    uint32_t cur_cone_stamp = 0u;
    auto is_small_orig_cone = [&](uint32_t root, uint32_t max_gates) -> bool {
      if (root <= n_pi) return true;
      if (++cur_cone_stamp == 0u) {
        std::fill(cone_stamp.begin(), cone_stamp.end(), 0u);
        cur_cone_stamp = 1u;
      }
      const uint32_t sv = cur_cone_stamp;
      cone_stk.clear();
      cone_stamp[root] = sv;
      cone_stk.push_back(root);
      uint32_t cnt = 0u;
      while (!cone_stk.empty()) {
        const uint32_t nd = cone_stk.back();
        cone_stk.pop_back();
        ++cnt;
        if (cnt > max_gates) return false;
        const auto [c0, c1] = prob.gates[nd - (n_pi + 1u)];
        const uint32_t n0 = c0 >> 1;
        const uint32_t n1 = c1 >> 1;
        if (n0 > n_pi && cone_stamp[n0] != sv) {
          cone_stamp[n0] = sv;
          cone_stk.push_back(n0);
        }
        if (n1 > n_pi && cone_stamp[n1] != sv) {
          cone_stamp[n1] = sv;
          cone_stk.push_back(n1);
        }
      }
      return true;
    };

    ConeScratch scratch;
    uint32_t pre_unknown_sat = 0u;
    uint32_t high_fo_unknown_sat = 0u;
    for (uint32_t g = n_pi + 1u; g < orig_len; ++g) {
      if (!in_B[g]) continue;
      const auto [l0, l1] = prob.gates[g - (n_pi + 1u)];
      const uint32_t s0 = pre_subst[l0 >> 1] ^ (l0 & 1u);
      const uint32_t s1 = pre_subst[l1 >> 1] ^ (l1 & 1u);
      bool created = false;
      const uint32_t t_w = pre_waig.mk_and(s0, s1, &created);
      pre_subst[g] = t_w;
      if (created) {
        const uint32_t nid = t_w >> 1;
        if (waig_origin.size() <= nid) waig_origin.resize(nid + 1u, 0u);
        waig_origin[nid] = g << 1;
        append_new_sim(nid, s0, s1);
      }

      const bool has_forced = (force_map[g] != kCecNone);
      const bool hfo_budget_ok = (high_fo_unknown_sat < 16u);
      const bool small_cone =
          (do_normal_sweep && hfo_budget_ok && fanout_B[g] >= 2u &&
           is_small_orig_cone(g, 768u));
      const bool high_fo_small = (small_cone && fanout_B[g] >= 4u);
      const bool can_sweep_std =
          do_normal_sweep && !is_core_arith[g] &&
          (supp_sz[g] <= cfg.pre_art_max_supp || is_mux_node[g]);
      const bool can_sweep_base = can_sweep_std || high_fo_small;
      const bool probe_existing_small = (!can_sweep_base && small_cone);
      if (!has_forced && !can_sweep_base && !probe_existing_small) continue;

      bool merged = false;
      auto try_direct_target = [&](uint32_t target_orig_lit) {
        if (merged || target_orig_lit == kCecNone || (target_orig_lit >> 1) >= g) return;
        const uint32_t r_w = pre_subst[target_orig_lit >> 1] ^ (target_orig_lit & 1u);
        if (r_w == t_w) {
          merged = true;
        } else if (cex_mask == 0ULL || cex_val(t_w) == cex_val(r_w)) {
          auto res = verify_equiv_sat(pre_waig, scratch, t_w, r_w,
                                      cfg.pre_art_cut_limit, cfg.pre_art_merge_budget, true);
          if (res.status == SatStatus::Unsat) {
            pre_subst[g] = r_w;
            pre_merges.push_back({g, lit_to_orig(r_w)});
            merged = true;
          } else if (res.status == SatStatus::Sat && res.has_cex) {
            record_pi_cex(res.pi_bits);
          }
        }
      };

      if (has_forced) try_direct_target(force_map[g]);

      if (!merged && (can_sweep_base || probe_existing_small)) {
        uint32_t t_pol = 0u;
        const SigKey key = norm_key(t_w, t_pol);
        auto it_b = sig_map.find(key);
        if (!can_sweep_base && it_b == sig_map.end()) continue;
        auto& bucket = can_sweep_base ? sig_map[key] : it_b->second;
        const uint64_t t_cex = cex_val(t_w);
        const bool is_hfo_only = !can_sweep_std;
        for (uint32_t cand_norm : bucket) {
          const uint32_t r_w = cand_norm ^ t_pol;
          if (r_w == t_w) {
            merged = true;
            break;
          }
          if (cex_mask != 0ULL && t_cex != cex_val(r_w)) continue;
          const bool fast_pre = is_hfo_only
                                    ? (high_fo_unknown_sat >= 4u)
                                    : (pre_unknown_sat >= 4u);
          const uint64_t eff_budget =
              is_hfo_only
                  ? std::min<uint64_t>(cfg.pre_art_merge_budget, fast_pre ? 250ULL : 800ULL)
                  : (fast_pre ? std::min<uint64_t>(cfg.pre_art_merge_budget, 250ULL)
                              : cfg.pre_art_merge_budget);
          auto res = verify_equiv_sat(pre_waig, scratch, t_w, r_w,
                                      cfg.pre_art_cut_limit, eff_budget, !fast_pre);
          if (res.status == SatStatus::Unsat) {
            pre_subst[g] = r_w;
            pre_merges.push_back({g, lit_to_orig(r_w)});
            merged = true;
            break;
          }
          if (res.status == SatStatus::Sat && res.has_cex) {
            record_pi_cex(res.pi_bits);
          } else if (res.status == SatStatus::Unknown) {
            if (is_hfo_only) ++high_fo_unknown_sat;
            else ++pre_unknown_sat;
          }
        }
        if (can_sweep_base && !merged && bucket.size() < 16u) {
          bucket.push_back(t_w ^ t_pol);
        }
      }
    }
  }

  uint32_t map_orig_lit(uint32_t orig_lit) const {
    return pre_subst[orig_lit >> 1] ^ (orig_lit & 1u);
  }
};

}  // namespace detail

}  // namespace cec_tools
