#pragma once
// General-purpose arithmetic word-bundle detector and 2-pass freeze-before-art
// support for hybrid CEC2/CEH2 hint generation (`OP_EQUIV_ART_CUT`, tag = 3).
//
// Detects arithmetic word output bundles (multipliers, MACs, and mid-circuit
// arithmetic blocks) purely from structural AIG topology without relying on
// signal names, sweeps upstream narrow-cut / mux-select operand cones prior to
// freezing the arithmetic core, recovers lane-permuted / nibble-reversed output
// orderings, splits multi-lane output sets into disjoint word bundles, and
// validates every candidate in-process (under a strict wall-clock budget)
// against ARiSCA (`arisca::solve_aig` with `SpecKind::Miter`).

#include "cec_cdcl.hpp"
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
  std::vector<UnknownOrigPair> pre_art_merges;
  std::vector<uint32_t> covered_out_indices;
  std::string tag;
};

struct ArtDetectConfig {
  uint64_t arisca_deadline_ms = 2000ULL;
  bool deadline_explicit = false;
  size_t arisca_max_terms = 500'000ULL;
  size_t arisca_max_steps = 2'000'000ULL;
  uint32_t min_bundle_width = 3u;
  uint32_t max_bundle_width = kCecMaxArtWidth;
  bool pre_art_sweep = true;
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

  for (uint32_t nd = 1u; nd < aig.len; ++nd) {
    if (in_F[nd]) {
      out_cut_nodes.push_back(nd);
    } else if (in_C[nd]) {
      out_cone.push_back(nd);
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

inline bool verify_with_arisca(const AigView& aig,
                               const std::vector<uint32_t>& lhs,
                               const std::vector<uint32_t>& rhs,
                               const std::vector<uint32_t>& cut_nodes,
                               const std::vector<uint32_t>& cone,
                               const ArtDetectConfig& cfg,
                               uint64_t deadline_override_ms = 0ULL) {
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

  const uint64_t wall_ms = (deadline_override_ms > 0ULL)
                               ? deadline_override_ms
                               : effective_arisca_deadline_ms(cfg);
  arisca::SolveConfig sc;
  sc.spec = arisca::SpecKind::Miter;
  sc.deadline_ms = wall_ms;
  sc.max_terms = cfg.arisca_max_terms;
  sc.max_steps = cfg.arisca_max_steps;
  sc.threads = 1u;
  return run_arisca_bounded(raw, sc, wall_ms);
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
              const std::vector<UnknownOrigPair>& force_merges = {})
      : n_pi(prob.n_pi),
        orig_len(prob.orig_len()),
        pre_waig(prob.n_pi, std::max<uint32_t>(1024u, prob.n_gates)),
        pre_subst(prob.orig_len(), 0u) {
    for (uint32_t i = 1u; i <= n_pi; ++i) {
      pre_subst[i] = 2u * i;
    }

    std::vector<uint8_t> in_B;
    mark_reachable(AigView::from_prob(prob), roots, in_B);

    if (!cfg.pre_art_sweep || roots.empty()) {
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

    // 2. Map Pass 1 merges and forced outer-mux (selector/hold) merges inside `in_B`.
    std::vector<uint32_t> p1_map(orig_len, kCecNone);
    for (const auto& mp : pass1_merges) {
      if (mp.orig_gate > n_pi && mp.orig_gate < orig_len && in_B[mp.orig_gate] &&
          p1_map[mp.orig_gate] == kCecNone) {
        p1_map[mp.orig_gate] = mp.orig_other_lit;
      }
    }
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

    ConeScratch scratch;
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
      const bool has_p1 = (p1_map[g] != kCecNone && (p1_map[g] >> 1) < g);
      const bool can_sweep_normal =
          (!is_core_arith[g] &&
           (supp_sz[g] <= cfg.pre_art_max_supp || is_mux_node[g] || has_p1)) ||
          (is_mux_node[g] && has_p1);
      if (!has_forced && !can_sweep_normal) continue;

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
      if (!merged && has_p1) try_direct_target(p1_map[g]);

      if (!merged && can_sweep_normal) {
        uint32_t t_pol = 0u;
        const SigKey key = norm_key(t_w, t_pol);
        auto& bucket = sig_map[key];
        const uint64_t t_cex = cex_val(t_w);
        for (uint32_t cand_norm : bucket) {
          const uint32_t r_w = cand_norm ^ t_pol;
          if (r_w == t_w) {
            merged = true;
            break;
          }
          if (cex_mask != 0ULL && t_cex != cex_val(r_w)) continue;
          auto res = verify_equiv_sat(pre_waig, scratch, t_w, r_w,
                                      cfg.pre_art_cut_limit, cfg.pre_art_merge_budget, true);
          if (res.status == SatStatus::Unsat) {
            pre_subst[g] = r_w;
            pre_merges.push_back({g, lit_to_orig(r_w)});
            merged = true;
            break;
          }
          if (res.status == SatStatus::Sat && res.has_cex) {
            record_pi_cex(res.pi_bits);
          }
        }
        if (!merged && bucket.size() < 16u) {
          bucket.push_back(t_w ^ t_pol);
        }
      }
    }
  }

  uint32_t map_orig_lit(uint32_t orig_lit) const {
    return pre_subst[orig_lit >> 1] ^ (orig_lit & 1u);
  }
};

// Compute exact functional cut-input sensitivity (using 64 random cut assignments)
// for every output bit in `items` against the set-invariant `cut_nodes` of `items`.
inline void compute_func_cut_supports(
    const PreArtSwept& swept,
    const std::vector<PairFeature>& items,
    std::vector<std::vector<uint32_t>>& out_func_supp) {
  out_func_supp.assign(items.size(), {});
  if (items.empty()) return;

  std::vector<uint32_t> all_l(items.size());
  std::vector<uint32_t> all_r(items.size());
  for (size_t j = 0u; j < items.size(); ++j) {
    all_l[j] = swept.map_orig_lit(items[j].ol);
    all_r[j] = swept.map_orig_lit(items[j].or_);
  }

  const AigView wview = AigView::from_waig(swept.pre_waig);
  std::vector<uint32_t> cut_nodes;
  std::vector<uint32_t> cone;
  extract_aig_cut_and_cone(wview, all_l, all_r, cut_nodes, cone);
  if (cut_nodes.empty() || cut_nodes.size() > 512u || cone.size() > 250'000u) {
    return;
  }

  std::vector<uint64_t> base_val(wview.len, 0ULL);
  uint64_t rng = 0xD1B54A32D192ED03ULL;
  for (uint32_t c : cut_nodes) {
    base_val[c] = splitmix64_art(rng);
  }
  for (uint32_t nd : cone) {
    const auto [l0, l1] = wview.gate(nd);
    const uint64_t v0 = base_val[l0 >> 1] ^ ((l0 & 1u) ? ~0ULL : 0ULL);
    const uint64_t v1 = base_val[l1 >> 1] ^ ((l1 & 1u) ? ~0ULL : 0ULL);
    base_val[nd] = v0 & v1;
  }

  // Also compute structural cut reachability so we only flip cut nodes that can reach `cone`.
  std::vector<uint64_t> val = base_val;
  for (size_t ci = 0u; ci < cut_nodes.size(); ++ci) {
    const uint32_t c = cut_nodes[ci];
    val[c] = ~base_val[c];
    for (uint32_t nd : cone) {
      const auto [l0, l1] = wview.gate(nd);
      const uint64_t v0 = val[l0 >> 1] ^ ((l0 & 1u) ? ~0ULL : 0ULL);
      const uint64_t v1 = val[l1 >> 1] ^ ((l1 & 1u) ? ~0ULL : 0ULL);
      val[nd] = v0 & v1;
    }
    for (size_t j = 0u; j < items.size(); ++j) {
      const uint32_t nl = all_l[j] >> 1;
      const uint32_t nr = all_r[j] >> 1;
      const uint64_t dl = (val[nl] ^ base_val[nl]);
      const uint64_t dr = (val[nr] ^ base_val[nr]);
      if ((dl | dr) != 0ULL) {
        out_func_supp[j].push_back(c);
      }
    }
    val[c] = base_val[c];
  }
}

inline bool try_orient_and_verify(
    const CecProb& prob,
    const PreArtSwept& swept,
    const std::vector<std::pair<uint32_t, uint32_t>>& pairs_in,
    const std::vector<uint32_t>& covered_out_indices,
    const ArtDetectConfig& cfg,
    const std::string& tag,
    ArtBundleCandidate& out_cand,
    const std::vector<std::pair<uint32_t, uint32_t>>& outer_pairs = {},
    const std::vector<UnknownOrigPair>& extra_merges = {}) {
  if (pairs_in.size() < cfg.min_bundle_width) return false;
  if (tag != "spec" && pairs_in.size() <= 2u) return false;

  // Trim leading trivially-equal constant/PI LSBs (`ol == or` and `<= n_pi`).
  size_t lsb_trim = 0u;
  while (lsb_trim < pairs_in.size() &&
         pairs_in[lsb_trim].first == pairs_in[lsb_trim].second &&
         (pairs_in[lsb_trim].first >> 1) <= prob.n_pi) {
    ++lsb_trim;
  }
  const size_t w = pairs_in.size() - lsb_trim;
  if (w < cfg.min_bundle_width || w > cfg.max_bundle_width) {
    return false;
  }
  if (tag != "spec" && w <= 2u) return false;

  const AigView wview = AigView::from_waig(swept.pre_waig);

  auto eval_pol_score = [&](const std::vector<std::pair<uint32_t, uint32_t>>& sp,
                            int orient) -> size_t {
    size_t odd = 0u;
    for (size_t j = 0u; j < w; ++j) {
      const uint32_t lit = (orient == 0) ? sp[lsb_trim + j].first : sp[lsb_trim + j].second;
      if ((lit & 1u) != 0u) ++odd;
    }
    if (odd == 0u) return 0u;
    if (odd == w) return 1u;
    return 2u + std::min(odd, w - odd);
  };
  bool has_distinct_outer = (outer_pairs.size() == pairs_in.size());
  if (has_distinct_outer) {
    has_distinct_outer = false;
    for (size_t j = 0u; j < w; ++j) {
      if (outer_pairs[lsb_trim + j] != pairs_in[lsb_trim + j]) {
        has_distinct_outer = true;
        break;
      }
    }
  }
  auto count_bad_outer = [&](int orient, uint32_t max_gate) -> size_t {
    if (!has_distinct_outer) return 0u;
    size_t bad = 0u;
    for (size_t j = 0u; j < w; ++j) {
      const auto [oa, ob] = outer_pairs[lsb_trim + j];
      const uint32_t nd = ((orient == 0) ? oa : ob) >> 1;
      if (nd > prob.n_pi && nd <= max_gate) ++bad;
    }
    return bad;
  };
  uint32_t max_gate_est = 0u;
  for (size_t j = 0u; j < w; ++j) {
    const auto [pa, pb] = pairs_in[lsb_trim + j];
    max_gate_est = std::max(max_gate_est, std::max(pa >> 1, pb >> 1));
  }
  const size_t ps0 = eval_pol_score(pairs_in, 0), ps1 = eval_pol_score(pairs_in, 1);
  const bool low_mix0 = (ps0 <= 3u), low_mix1 = (ps1 <= 3u);
  const size_t bad0 = count_bad_outer(0, max_gate_est), bad1 = count_bad_outer(1, max_gate_est);
  int first_orient = 0;
  if (low_mix0 != low_mix1) first_orient = low_mix0 ? 0 : 1;
  else if (bad0 != bad1) first_orient = (bad0 < bad1) ? 0 : 1;
  else first_orient = (ps0 <= ps1) ? 0 : 1;
  const int orient_order[2] = {first_orient, 1 - first_orient};

  struct OrientPack {
    std::vector<uint32_t> targets, others, lhs_w, rhs_w, cut_w, cone_w;
    std::vector<uint8_t> pols;
    uint32_t max_gate = 0u;
  };
  auto try_pack = [&](const std::vector<std::pair<uint32_t, uint32_t>>& sp, int orient,
                      uint64_t deadline_ov, const char* phase, OrientPack& pk,
                      bool& out_trivial) -> bool {
    out_trivial = false;
    pk.targets.assign(w, 0u);
    pk.others.assign(w, 0u);
    pk.pols.assign(w, 0u);
    pk.lhs_w.assign(w, 0u);
    pk.rhs_w.assign(w, 0u);
    pk.max_gate = 0u;
    std::unordered_set<uint32_t> seen;
    seen.reserve(w * 2u);
    for (size_t j = 0u; j < w; ++j) {
      const auto [pa, pb] = sp[lsb_trim + j];
      const uint32_t tgt_lit = (orient == 0) ? pa : pb;
      const uint32_t oth_lit = (orient == 0) ? pb : pa;
      const uint32_t tgt_nd = tgt_lit >> 1;
      if (tgt_nd <= prob.n_pi || !seen.insert(tgt_nd).second) return false;
      const uint8_t p = static_cast<uint8_t>(tgt_lit & 1u);
      pk.targets[j] = tgt_nd;
      pk.pols[j] = p;
      pk.others[j] = oth_lit ^ p;
      pk.lhs_w[j] = swept.map_orig_lit(tgt_nd << 1);
      pk.rhs_w[j] = swept.map_orig_lit(pk.others[j]);
      pk.max_gate = std::max(pk.max_gate, std::max(tgt_nd, pk.others[j] >> 1));
    }
    extract_aig_cut_and_cone(wview, pk.lhs_w, pk.rhs_w, pk.cut_w, pk.cone_w);
    if (pk.cone_w.empty() || pk.cut_w.size() <= 2u) {
      out_trivial = true;
      if (cfg.verbose) {
        std::fprintf(stderr, "[art] skip trivial tag=%s orient=%d w=%zu cut=%zu cone=%zu\n",
                     tag.c_str(), orient, w, pk.cut_w.size(), pk.cone_w.size());
      }
      return false;
    }
    const bool ok = verify_with_arisca(wview, pk.lhs_w, pk.rhs_w, pk.cut_w, pk.cone_w, cfg, deadline_ov);
    if (cfg.verbose) {
      std::fprintf(stderr, "[art] %s tag=%s orient=%d w=%zu cut=%zu cone=%zu -> %s\n",
                   phase, tag.c_str(), orient, w, pk.cut_w.size(), pk.cone_w.size(),
                   ok ? "OK" : "FAIL");
    }
    return ok;
  };

  for (int oi = 0; oi < 2; ++oi) {
    const int orient = orient_order[oi];
    OrientPack pk;
    bool trivial = false;
    if (!try_pack(pairs_in, orient, 0ULL, "verify", pk, trivial)) {
      if (trivial) return false;
      continue;
    }
    if (count_bad_outer(orient, pk.max_gate) > 0u) {
      const size_t ops0 = eval_pol_score(outer_pairs, 0), ops1 = eval_pol_score(outer_pairs, 1);
      const int o_first = ((ops0 <= 3u) != (ops1 <= 3u)) ? ((ops0 <= 3u) ? 0 : 1) : orient;
      const uint64_t promo_ms =
          cfg.deadline_explicit ? 0ULL
                                : std::max<uint64_t>(effective_arisca_deadline_ms(cfg), 10000ULL);
      bool promoted = false;
      for (int ooi = 0; ooi < 2; ++ooi) {
        OrientPack opk;
        bool o_triv = false;
        if (try_pack(outer_pairs, (ooi == 0) ? o_first : (1 - o_first), promo_ms, "promote", opk, o_triv)) {
          pk = std::move(opk);
          promoted = true;
          break;
        }
      }
      if (!promoted) continue;
    }
    auto& targets = pk.targets;
    auto& others = pk.others;
    auto& pols = pk.pols;
    auto& cut_nodes_w = pk.cut_w;
    auto& cone_w = pk.cone_w;
    const uint32_t max_gate = pk.max_gate;

    // Recover original core gates strictly downstream of `cut_nodes_w` for Pass 2 freezing.
    std::vector<uint8_t> in_cut_w(wview.len, 0u);
    for (uint32_t nd_w : cut_nodes_w) {
      if (nd_w < wview.len) in_cut_w[nd_w] = 1u;
    }

    std::vector<uint8_t> vis_orig(prob.orig_len(), 0u);
    std::vector<uint32_t> stk;
    auto push_root = [&](uint32_t orig_nd) {
      if (orig_nd > prob.n_pi && orig_nd < prob.orig_len() && !vis_orig[orig_nd]) {
        vis_orig[orig_nd] = 1u;
        stk.push_back(orig_nd);
      }
    };
    for (uint32_t t : targets) push_root(t);
    for (uint32_t ol : others) push_root(ol >> 1);

    std::vector<uint32_t> frozen;
    frozen.reserve(cone_w.size() + 2u * w);
    while (!stk.empty()) {
      const uint32_t g = stk.back();
      stk.pop_back();
      const uint32_t nd_w = swept.pre_subst[g] >> 1;
      if (nd_w <= prob.n_pi || (nd_w < in_cut_w.size() && in_cut_w[nd_w])) {
        continue;
      }
      frozen.push_back(g);
      const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > prob.n_pi && !vis_orig[ch]) {
          vis_orig[ch] = 1u;
          stk.push_back(ch);
        }
      }
    }
    for (uint32_t t : targets) {
      const uint32_t nd_w = swept.pre_subst[t] >> 1;
      if (t > prob.n_pi && (nd_w >= in_cut_w.size() || !in_cut_w[nd_w])) {
        frozen.push_back(t);
      }
    }
    for (uint32_t ol : others) {
      const uint32_t g = ol >> 1;
      if (g > prob.n_pi) {
        const uint32_t nd_w = swept.pre_subst[g] >> 1;
        if (nd_w >= in_cut_w.size() || !in_cut_w[nd_w]) {
          frozen.push_back(g);
        }
      }
    }
    std::sort(frozen.begin(), frozen.end());
    frozen.erase(std::unique(frozen.begin(), frozen.end()), frozen.end());

    std::vector<uint8_t> is_frozen_gate(prob.orig_len(), 0u);
    for (uint32_t fg : frozen) is_frozen_gate[fg] = 1u;

    out_cand.pre_art_merges.clear();
    std::unordered_set<uint32_t> seen_pm;
    auto push_pm = [&](const UnknownOrigPair& pm) {
      if (pm.orig_gate > prob.n_pi && pm.orig_gate < prob.orig_len() &&
          (pm.orig_other_lit >> 1) < pm.orig_gate &&
          !is_frozen_gate[pm.orig_gate] && seen_pm.insert(pm.orig_gate).second) {
        out_cand.pre_art_merges.push_back(pm);
      }
    };
    for (const auto& pm : extra_merges) push_pm(pm);
    for (const auto& pm : swept.pre_merges) push_pm(pm);

    out_cand.orig_targets = std::move(targets);
    out_cand.orig_other_lits = std::move(others);
    out_cand.target_pol = std::move(pols);
    out_cand.max_orig_gate = max_gate;
    out_cand.frozen_orig_gates = std::move(frozen);
    out_cand.covered_out_indices = covered_out_indices;
    out_cand.tag = tag;
    return true;
  }
  return false;
}

inline std::vector<ArtBundleCandidate> load_spec_bundles(
    const CecProb& prob,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg,
    const std::vector<uint64_t>* orig_sim,
    uint32_t sim_words) {
  std::ifstream ifs(cfg.spec_path);
  if (!ifs) {
    throw std::runtime_error("cannot open --art-cut-spec file: " + cfg.spec_path);
  }
  struct SpecEntry {
    std::vector<uint32_t> idxs;
    std::vector<std::pair<uint32_t, uint32_t>> pairs;
  };
  std::vector<SpecEntry> entries;
  std::vector<uint32_t> all_roots;
  std::string line;
  while (std::getline(ifs, line)) {
    const size_t hash = line.find('#');
    if (hash != std::string::npos) line.resize(hash);
    const size_t colon = line.find(':');
    std::string rest = (colon != std::string::npos) ? line.substr(colon + 1u) : line;
    std::istringstream iss(rest);
    SpecEntry e;
    uint32_t v = 0u;
    while (iss >> v) {
      if (v >= prob.n_out) {
        throw std::runtime_error("--art-cut-spec output index out of range");
      }
      e.idxs.push_back(v);
      e.pairs.push_back(prob.outs[v]);
      all_roots.push_back(prob.outs[v].first);
      all_roots.push_back(prob.outs[v].second);
    }
    if (!e.idxs.empty()) entries.push_back(std::move(e));
  }
  if (entries.empty()) return {};

  const PreArtSwept swept(prob, all_roots, pass1_merges, cfg, orig_sim, sim_words);
  std::vector<ArtBundleCandidate> out;
  for (const auto& e : entries) {
    ArtBundleCandidate cand;
    if (try_orient_and_verify(prob, swept, e.pairs, e.idxs, cfg, "spec", cand)) {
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

inline std::vector<PairFeature> reverse_lane_chunks(
    const std::vector<PairFeature>& base, size_t lane_w) {
  std::vector<PairFeature> res = base;
  for (size_t off = 0u; off + lane_w <= res.size(); off += lane_w) {
    std::reverse(res.begin() + off, res.begin() + off + lane_w);
  }
  return res;
}

inline bool verify_ordered_bundle(
    const CecProb& prob,
    const PreArtSwept& swept,
    const std::vector<PairFeature>& items,
    const ArtDetectConfig& cfg,
    const std::string& tag,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    std::vector<uint8_t>* po_covered,
    bool record_po_indices,
    const std::vector<UnknownOrigPair>& extra_merges = {}) {
  if (items.size() < cfg.min_bundle_width || items.size() > cfg.max_bundle_width) {
    return false;
  }
  if (tag != "spec" && items.size() <= 2u) return false;
  std::vector<std::pair<uint32_t, uint32_t>> pairs;
  std::vector<std::pair<uint32_t, uint32_t>> outer_pairs;
  std::vector<uint32_t> idxs;
  pairs.reserve(items.size());
  outer_pairs.reserve(items.size());
  idxs.reserve(items.size());
  for (const auto& pf : items) {
    pairs.emplace_back(pf.ol, pf.or_);
    outer_pairs.emplace_back(pf.outer_ol ? pf.outer_ol : pf.ol,
                             pf.outer_or ? pf.outer_or : pf.or_);
    if (record_po_indices) idxs.push_back(pf.index);
  }
  ArtBundleCandidate cand;
  if (!try_orient_and_verify(prob, swept, pairs, idxs, cfg, tag, cand,
                             outer_pairs, extra_merges)) {
    return false;
  }
  const size_t before = accepted.size();
  add_if_disjoint(cand, used_target, accepted);
  if (accepted.size() > before) {
    if (po_covered != nullptr && record_po_indices) {
      for (uint32_t idx : idxs) (*po_covered)[idx] = 1u;
    }
    return true;
  }
  return false;
}

inline bool run_scored_orders(
    const CecProb& prob,
    const PreArtSwept& swept,
    const std::vector<PairFeature>& items,
    const ArtDetectConfig& cfg,
    const std::string& pfx,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    std::vector<uint8_t>* po_covered,
    bool record_po_indices,
    bool& out_multi_lsb,
    const std::vector<UnknownOrigPair>& extra_merges = {}) {
  out_multi_lsb = false;
  if (items.size() < cfg.min_bundle_width || items.size() > cfg.max_bundle_width) {
    return false;
  }
  if (pfx != "spec" && items.size() <= 2u) return false;

  std::vector<PairFeature> asc = items;
  std::sort(asc.begin(), asc.end(), [](const PairFeature& a, const PairFeature& b) {
    return a.index < b.index;
  });

  // Compute functional cut supports on `asc` (once for this item set!).
  std::vector<std::vector<uint32_t>> func_supp;
  compute_func_cut_supports(swept, asc, func_supp);

  std::unordered_map<uint32_t, size_t> pos_in_asc;
  pos_in_asc.reserve(asc.size() * 2u);
  for (size_t k = 0u; k < asc.size(); ++k) {
    pos_in_asc[asc[k].index] = k;
  }

  // Detect multiple distinct minimal-support LSBs (e.g. 2+ independent 32-bit lanes),
  // gating by structural support/COI so simplified high-COI MSBs are not counted as LSBs.
  size_t min_struct_supp = SIZE_MAX;
  uint32_t min_struct_coi = UINT32_MAX;
  for (size_t k = 0u; k < asc.size(); ++k) {
    if (!func_supp[k].empty() && !asc[k].supp.empty()) {
      min_struct_supp = std::min(min_struct_supp, asc[k].supp.size());
      min_struct_coi = std::min(min_struct_coi, asc[k].coi_gates);
    }
  }
  auto is_structural_lsb = [&](size_t k) -> bool {
    if (func_supp[k].empty() || asc[k].supp.empty()) return false;
    if (asc[k].supp.size() >= 16u || asc[k].supp.size() > min_struct_supp * 2u + 4u) {
      return false;
    }
    return asc[k].coi_gates <= std::max<uint32_t>(min_struct_coi * 4u + 64u, 256u);
  };
  size_t min_nz_func = SIZE_MAX;
  for (size_t k = 0u; k < asc.size(); ++k) {
    if (is_structural_lsb(k)) min_nz_func = std::min(min_nz_func, func_supp[k].size());
  }
  if (asc.size() >= 32u && min_nz_func <= 4u) {
    size_t lsb_cnt = 0u;
    for (size_t k = 0u; k < asc.size(); ++k) {
      if (is_structural_lsb(k) && func_supp[k].size() == min_nz_func) ++lsb_cnt;
    }
    if (lsb_cnt >= 2u) {
      out_multi_lsb = true;
      return false;
    }
  }

  struct OrderCand {
    std::vector<PairFeature> seq;
    std::string tag;
    uint32_t supp_invs = 0u;
    uint32_t coi_invs = 0u;
    uint32_t depth_invs = 0u;
    uint32_t low_invs = 0u;
    bool lsb_subset = true;
    uint32_t pref = 0u;
  };
  std::vector<OrderCand> cands;
  std::vector<std::vector<uint32_t>> seen_seqs;

  auto add_cand = [&](std::vector<PairFeature> seq, const std::string& tag, uint32_t pref) {
    std::vector<uint32_t> idxs;
    idxs.reserve(seq.size());
    for (const auto& pf : seq) idxs.push_back(pf.index);
    for (const auto& s : seen_seqs) {
      if (s == idxs) return;
    }
    seen_seqs.push_back(std::move(idxs));

    // Score monotonicity on non-constant bits (trim leading equal constants).
    size_t trim = 0u;
    while (trim < seq.size() && seq[trim].ol == seq[trim].or_ &&
           (seq[trim].ol >> 1) <= prob.n_pi) {
      ++trim;
    }
    const size_t w = seq.size() - trim;
    if (w < cfg.min_bundle_width) return;

    OrderCand oc;
    oc.seq = std::move(seq);
    oc.tag = tag;
    oc.pref = pref;

    // Monotonic structural tuple scoring `(pi_supp_sz, coi_gate_count, max_depth)`.
    for (size_t i = 0u; i < w; ++i) {
      const auto& a = oc.seq[trim + i];
      for (size_t j = i + 1u; j < w; ++j) {
        const auto& b = oc.seq[trim + j];
        if (a.supp.size() > b.supp.size()) ++oc.supp_invs;
        if (a.coi_gates > b.coi_gates + 4u) ++oc.coi_invs;
        if (a.depth > b.depth + 1u) ++oc.depth_invs;
      }
    }

    const size_t low_k = std::min<size_t>(w, 6u);
    for (size_t i = 0u; i < low_k; ++i) {
      const size_t pi = pos_in_asc[oc.seq[trim + i].index];
      const size_t si = func_supp[pi].size();
      if (si == 0u) continue;
      for (size_t j = i + 1u; j < low_k; ++j) {
        const size_t pj = pos_in_asc[oc.seq[trim + j].index];
        const size_t sj = func_supp[pj].size();
        if (sj > 0u && si > sj) ++oc.low_invs;
      }
    }
    if (w >= 2u) {
      const size_t p0 = pos_in_asc[oc.seq[trim].index];
      const size_t p1 = pos_in_asc[oc.seq[trim + 1u].index];
      if (!func_supp[p0].empty() && !func_supp[p1].empty()) {
        oc.lsb_subset = sorted_is_subset(func_supp[p0], func_supp[p1]);
      }
    }
    cands.push_back(std::move(oc));
  };

  add_cand(asc, pfx + "_asc", 0u);
  std::vector<PairFeature> desc = asc;
  std::reverse(desc.begin(), desc.end());
  add_cand(desc, pfx + "_desc", 1u);

  const size_t n = asc.size();
  if (n >= 8u && (n % 4u) == 0u) {
    add_cand(reverse_lane_chunks(asc, 4u), pfx + "_nib4", 2u);
    add_cand(reverse_lane_chunks(desc, 4u), pfx + "_dnib4", 3u);
  }
  if (n >= 16u && (n % 8u) == 0u) {
    add_cand(reverse_lane_chunks(asc, 8u), pfx + "_byte8", 4u);
    add_cand(reverse_lane_chunks(desc, 8u), pfx + "_dbyte8", 5u);
  }
  if (n >= 32u && (n % 16u) == 0u) {
    add_cand(reverse_lane_chunks(asc, 16u), pfx + "_half16", 6u);
  }

  // Monotonic structural `(pi_supp_sz, coi_gates, depth)` ordering (handles high-half
  // / Booth / truncated products where functional support drops at MSBs).
  std::vector<PairFeature> struc_mono = asc;
  std::sort(struc_mono.begin(), struc_mono.end(), [](const PairFeature& a, const PairFeature& b) {
    if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
    if (a.coi_gates != b.coi_gates) return a.coi_gates < b.coi_gates;
    if (a.depth != b.depth) return a.depth < b.depth;
    return a.index < b.index;
  });
  add_cand(std::move(struc_mono), pfx + "_struct", 7u);

  std::vector<PairFeature> struc_depth = asc;
  std::sort(struc_depth.begin(), struc_depth.end(), [](const PairFeature& a, const PairFeature& b) {
    if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
    if (a.depth != b.depth) return a.depth < b.depth;
    if (a.coi_gates != b.coi_gates) return a.coi_gates < b.coi_gates;
    return a.index < b.index;
  });
  add_cand(std::move(struc_depth), pfx + "_struct_d", 8u);

  std::vector<PairFeature> struc_func = asc;
  std::sort(struc_func.begin(), struc_func.end(), [&](const PairFeature& a, const PairFeature& b) {
    const size_t fa = func_supp[pos_in_asc[a.index]].size();
    const size_t fb = func_supp[pos_in_asc[b.index]].size();
    if (fa != fb) return fa < fb;
    if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
    if (a.depth != b.depth) return a.depth < b.depth;
    if (a.coi_gates != b.coi_gates) return a.coi_gates < b.coi_gates;
    return a.index < b.index;
  });
  add_cand(std::move(struc_func), pfx + "_func", 9u);

  std::stable_sort(cands.begin(), cands.end(), [](const OrderCand& a, const OrderCand& b) {
    if (a.supp_invs != b.supp_invs) return a.supp_invs < b.supp_invs;
    const uint32_t ma = a.coi_invs + a.depth_invs;
    const uint32_t mb = b.coi_invs + b.depth_invs;
    if (ma != mb) return ma < mb;
    if (a.low_invs != b.low_invs) return a.low_invs < b.low_invs;
    if (a.lsb_subset != b.lsb_subset) return a.lsb_subset > b.lsb_subset;
    return a.pref < b.pref;
  });

  const bool have_monotone =
      !cands.empty() && cands[0].supp_invs == 0u && cands[0].coi_invs == 0u &&
      cands[0].depth_invs == 0u;
  for (const auto& oc : cands) {
    // Never waste 2s ARiSCA budget on non-monotone permutations when width >= 8.
    const bool non_mono = (oc.supp_invs > 0u || oc.coi_invs > 0u || oc.depth_invs > 0u);
    if (have_monotone && non_mono) break;
    if (!have_monotone && n >= 8u && non_mono) break;
    if (verify_ordered_bundle(prob, swept, oc.seq, cfg, oc.tag,
                              used_target, accepted, po_covered, record_po_indices,
                              extra_merges)) {
      return true;
    }
  }
  return false;
}

inline bool try_multi_lane_splits(
    const CecProb& prob,
    const PreArtSwept& swept,
    std::vector<PairFeature> items,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    std::vector<uint8_t>& po_covered,
    const std::vector<UnknownOrigPair>& extra_merges = {}) {
  std::sort(items.begin(), items.end(), [](const PairFeature& a, const PairFeature& b) {
    return a.index < b.index;
  });
  const size_t n = items.size();
  auto all_uncovered = [&](const std::vector<PairFeature>& sl) -> bool {
    for (const auto& pf : sl) {
      if (po_covered[pf.index]) return false;
    }
    return true;
  };

  // Strategy A: Equal-width contiguous lanes (32, 64, 16).
  for (uint32_t lane_w : {32u, 64u, 16u}) {
    if (lane_w < cfg.min_bundle_width || lane_w > cfg.max_bundle_width) continue;
    if (n < 2u * lane_w || (n % lane_w) != 0u) continue;
    bool any_ok = false;
    for (size_t off = 0u; off < n; off += lane_w) {
      std::vector<PairFeature> slice(items.begin() + off, items.begin() + off + lane_w);
      if (!all_uncovered(slice)) continue;
      bool dummy_multi = false;
      if (run_scored_orders(prob, swept, slice, cfg, "po_lane_c",
                            used_target, accepted, &po_covered, true, dummy_multi,
                            extra_merges)) {
        any_ok = true;
      }
    }
    if (any_ok) return true;
  }

  // Strategy B: Support-drop boundary splitting (handles concatenated lanes even when
  // low bits of lane 0 were resolved in Pass 1).
  std::vector<std::vector<PairFeature>> drop_slices;
  {
    std::vector<PairFeature> cur;
    for (size_t i = 0u; i < n; ++i) {
      if (!cur.empty() && cur.size() >= 16u &&
          cur.back().supp.size() >= 12u &&
          items[i].supp.size() * 2u <= cur.back().supp.size()) {
        drop_slices.push_back(std::move(cur));
        cur.clear();
      }
      cur.push_back(items[i]);
    }
    if (!cur.empty()) drop_slices.push_back(std::move(cur));
  }
  if (drop_slices.size() >= 2u) {
    bool any_ok = false;
    for (auto& sl : drop_slices) {
      if (!all_uncovered(sl)) continue;
      bool dummy_multi = false;
      if (run_scored_orders(prob, swept, sl, cfg, "po_drop",
                            used_target, accepted, &po_covered, true, dummy_multi,
                            extra_merges)) {
        any_ok = true;
      }
    }
    if (any_ok) return true;
  }

  // Strategy C: Stride-interleaved lanes (`stride = 2, 4`).
  for (size_t stride : {2u, 4u}) {
    if ((n % stride) != 0u) continue;
    const size_t lane_w = n / stride;
    if (lane_w < 16u || lane_w < cfg.min_bundle_width || lane_w > cfg.max_bundle_width) continue;
    bool any_ok = false;
    for (size_t r = 0u; r < stride; ++r) {
      std::vector<PairFeature> slice;
      slice.reserve(lane_w);
      for (size_t i = r; i < n; i += stride) slice.push_back(items[i]);
      if (!all_uncovered(slice)) continue;
      // Skip slices that still have an internal support drop (concatenated, not interleaved).
      bool has_drop = false;
      for (size_t k = 1u; k < slice.size(); ++k) {
        if (slice[k - 1u].supp.size() >= 12u &&
            slice[k].supp.size() * 2u <= slice[k - 1u].supp.size()) {
          has_drop = true;
          break;
        }
      }
      if (has_drop) continue;
      bool dummy_multi = false;
      if (run_scored_orders(prob, swept, slice, cfg, "po_lane_s",
                            used_target, accepted, &po_covered, true, dummy_multi,
                            extra_merges)) {
        any_ok = true;
      }
    }
    if (any_ok) return true;
  }

  // Strategy D: Strict high-support core splitting (handles arbitrarily shuffled
  // multi-lane bundles that share a subset of operand PIs).
  size_t max_supp_sz = 0u;
  for (const auto& pf : items) max_supp_sz = std::max(max_supp_sz, pf.supp.size());
  if (max_supp_sz >= 8u) {
    struct CoreGroup {
      std::vector<uint32_t> union_supp;
      std::vector<PairFeature> members;
    };
    std::vector<CoreGroup> cores;
    std::vector<uint8_t> used_item(n, 0u);
    const size_t hi_thresh = (max_supp_sz * 3u) / 4u;
    for (size_t i = 0u; i < n; ++i) {
      if (items[i].supp.size() < hi_thresh) continue;
      size_t best_c = SIZE_MAX;
      for (size_t ci = 0u; ci < cores.size(); ++ci) {
        const size_t inter = sorted_intersection_count(cores[ci].union_supp, items[i].supp);
        const size_t mx = std::max(cores[ci].union_supp.size(), items[i].supp.size());
        if (inter * 8u >= mx * 7u) {
          best_c = ci;
          break;
        }
      }
      if (best_c == SIZE_MAX) {
        CoreGroup cg;
        cg.union_supp = items[i].supp;
        cg.members.push_back(items[i]);
        cores.push_back(std::move(cg));
      } else {
        auto& cg = cores[best_c];
        cg.union_supp.insert(cg.union_supp.end(), items[i].supp.begin(), items[i].supp.end());
        std::sort(cg.union_supp.begin(), cg.union_supp.end());
        cg.union_supp.erase(std::unique(cg.union_supp.begin(), cg.union_supp.end()),
                            cg.union_supp.end());
        cg.members.push_back(items[i]);
      }
      used_item[i] = 1u;
    }
    if (cores.size() >= 2u) {
      for (size_t i = 0u; i < n; ++i) {
        if (used_item[i] || items[i].supp.empty()) continue;
        size_t fit_c = SIZE_MAX;
        size_t fit_cnt = 0u;
        for (size_t ci = 0u; ci < cores.size(); ++ci) {
          if (sorted_is_subset(items[i].supp, cores[ci].union_supp)) {
            fit_c = ci;
            ++fit_cnt;
          }
        }
        if (fit_cnt == 1u) {
          cores[fit_c].members.push_back(items[i]);
          used_item[i] = 1u;
        }
      }
      bool any_ok = false;
      for (auto& cg : cores) {
        if (cg.members.size() < cfg.min_bundle_width ||
            cg.members.size() > cfg.max_bundle_width ||
            !all_uncovered(cg.members)) {
          continue;
        }
        bool dummy_multi = false;
        if (run_scored_orders(prob, swept, cg.members, cfg, "po_lane_core",
                              used_target, accepted, &po_covered, true, dummy_multi,
                              extra_merges)) {
          any_ok = true;
        }
      }
      if (any_ok) return true;
    }
  }
  return false;
}

inline bool try_po_bundle_variants(
    const CecProb& prob,
    const OrigStats& stats,
    const PreArtSwept& swept,
    const std::vector<PairFeature>& cluster,
    const std::vector<std::pair<uint32_t, uint32_t>>& eff_pairs,
    const std::vector<uint8_t>& peeled,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    std::vector<uint8_t>& po_covered,
    const std::vector<UnknownOrigPair>& extra_merges = {}) {
  std::vector<uint32_t> union_supp;
  uint64_t union_bloom = 0ULL;
  uint32_t min_idx = prob.n_out;
  uint32_t max_idx = 0u;
  size_t min_unres_supp = SIZE_MAX;
  size_t min_idx_supp = SIZE_MAX;
  size_t max_idx_supp = SIZE_MAX;
  uint32_t max_coi = 0u;
  bool cluster_all_peeled = !cluster.empty();
  for (const auto& pf : cluster) {
    if (!pf.peeled) cluster_all_peeled = false;
    union_supp.insert(union_supp.end(), pf.supp.begin(), pf.supp.end());
    union_bloom |= stats.bloom64[pf.ol >> 1] | stats.bloom64[pf.or_ >> 1];
    if (pf.index <= min_idx) {
      if (pf.index < min_idx) min_idx_supp = pf.supp.size();
      min_idx = pf.index;
    }
    if (pf.index >= max_idx) {
      if (pf.index > max_idx) max_idx_supp = pf.supp.size();
      max_idx = pf.index;
    }
    min_unres_supp = std::min(min_unres_supp, pf.supp.size());
    max_coi = std::max(max_coi, pf.coi_gates);
  }
  std::sort(union_supp.begin(), union_supp.end());
  union_supp.erase(std::unique(union_supp.begin(), union_supp.end()), union_supp.end());

  auto po_fits_union = [&](uint32_t idx, PairFeature& out_pf) -> bool {
    if (po_covered[idx]) return false;
    if (cluster_all_peeled && !peeled[idx]) return false;
    const auto [ol, or_] = eff_pairs[idx];
    const uint64_t bm = stats.bloom64[ol >> 1] | stats.bloom64[or_ >> 1];
    if ((bm & ~union_bloom) != 0ULL) return false;
    out_pf.index = idx;
    out_pf.ol = ol;
    out_pf.or_ = or_;
    out_pf.outer_ol = prob.outs[idx].first;
    out_pf.outer_or = prob.outs[idx].second;
    out_pf.peeled = (peeled[idx] != 0u);
    stats.compute_pi_support(prob, ol, or_, out_pf.supp, out_pf.coi_gates);
    if (out_pf.supp.empty()) return true;
    if (out_pf.coi_gates > max_coi * 2u + 16u) return false;
    return sorted_is_subset(out_pf.supp, union_supp);
  };

  std::unordered_set<uint32_t> unres_set;
  for (const auto& pf : cluster) unres_set.insert(pf.index);

  // Variant 1: Contiguous span [min_idx..max_idx] + adjacent low-bit completion
  // (allowing small interleaved gaps so interleaved multi-lane bundles still complete bit 0).
  std::vector<PairFeature> contig = cluster;
  for (uint32_t idx = min_idx; idx <= max_idx; ++idx) {
    if (unres_set.count(idx)) continue;
    PairFeature pf;
    if (po_fits_union(idx, pf)) contig.push_back(std::move(pf));
  }
  uint32_t miss_down = 0u;
  for (uint32_t step = 1u; step <= 64u && min_idx >= step; ++step) {
    const uint32_t idx = min_idx - step;
    if (unres_set.count(idx)) continue;
    PairFeature pf;
    if (po_fits_union(idx, pf) && pf.supp.size() <= min_idx_supp + 2u) {
      contig.push_back(std::move(pf));
      miss_down = 0u;
    } else if (++miss_down >= 16u) {
      break;
    }
  }
  uint32_t miss_up = 0u;
  for (uint32_t step = 1u; step <= 64u && max_idx + step < prob.n_out; ++step) {
    const uint32_t idx = max_idx + step;
    if (unres_set.count(idx)) continue;
    PairFeature pf;
    if (po_fits_union(idx, pf) && pf.supp.size() <= max_idx_supp + 2u) {
      contig.push_back(std::move(pf));
      miss_up = 0u;
    } else if (++miss_up >= 16u) {
      break;
    }
  }

  for (auto& pf : contig) {
    pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
  }

  bool is_multi_lsb = false;
  if (contig.size() <= cfg.max_bundle_width &&
      run_scored_orders(prob, swept, contig, cfg, "po_contig",
                        used_target, accepted, &po_covered, true, is_multi_lsb,
                        extra_merges)) {
    return true;
  }

  // Variant 2: Multi-lane split (`>= 64` outputs or `> max_bundle_width` or multiple LSBs).
  if (contig.size() >= 64u || contig.size() > cfg.max_bundle_width || is_multi_lsb) {
    if (try_multi_lane_splits(prob, swept, contig, cfg, used_target, accepted, po_covered,
                              extra_merges)) {
      return true;
    }
    if (contig.size() > cfg.max_bundle_width) {
      std::sort(contig.begin(), contig.end(), [](const PairFeature& a, const PairFeature& b) {
        return a.index < b.index;
      });
      for (size_t off = 0u; off < contig.size(); off += cfg.max_bundle_width) {
        const size_t end = std::min(contig.size(), off + cfg.max_bundle_width);
        std::vector<PairFeature> slice(contig.begin() + off, contig.begin() + end);
        bool dm = false;
        run_scored_orders(prob, swept, slice, cfg, "po_split",
                          used_target, accepted, &po_covered, true, dm, extra_merges);
      }
      bool any_cov = false;
      for (const auto& pf : cluster) {
        if (po_covered[pf.index]) any_cov = true;
      }
      if (any_cov) return true;
    }
  }

  // Variant 3: Non-contiguous / shuffled low-bit completion over all resolved POs.
  {
    std::unordered_set<uint32_t> contig_set;
    for (const auto& pf : contig) contig_set.insert(pf.index);
    std::vector<PairFeature> completed = contig;
    for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
      if (contig_set.count(idx) || po_covered[idx]) continue;
      PairFeature pf;
      if (po_fits_union(idx, pf) && !pf.supp.empty() && pf.supp.size() < min_unres_supp) {
        pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
        completed.push_back(std::move(pf));
      }
    }
    bool dm = false;
    if (completed.size() > contig.size() &&
        run_scored_orders(prob, swept, completed, cfg, "po_alllow",
                          used_target, accepted, &po_covered, true, dm, extra_merges)) {
      return true;
    }
  }

  // Variant 4: Uncompleted raw cluster (only if different from `contig`).
  if (contig.size() == cluster.size()) return false;
  bool dm = false;
  return run_scored_orders(prob, swept, cluster, cfg, "po_raw",
                           used_target, accepted, &po_covered, true, dm, extra_merges);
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
    const PreArtSwept& swept,
    const std::vector<uint32_t>& remaining_pos,
    const std::vector<UnknownOrigPair>& unknown_pairs,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted) {
  if (remaining_pos.empty() || unknown_pairs.empty()) return;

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

  auto clusters = cluster_by_support(unk_feats);
  for (auto& cl : clusters) {
    if (cl.empty()) continue;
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

    bool dm = false;
    run_scored_orders(prob, swept, completed, cfg, "internal",
                      used_target, accepted, nullptr, false, dm);
  }
}

inline bool extract_xor_pair(const AigView& aig, uint32_t lit,
                             uint32_t& out_x, uint32_t& out_y, uint32_t& out_neg) {
  const uint32_t nd = lit >> 1;
  if (nd <= aig.n_pi || nd >= aig.len) return false;
  const auto [l0, l1] = aig.gate(nd);
  if ((l0 & 1u) != 1u || (l1 & 1u) != 1u) return false;
  const uint32_t n0 = l0 >> 1;
  const uint32_t n1 = l1 >> 1;
  if (n0 <= aig.n_pi || n1 <= aig.n_pi) return false;
  const auto [a0, a1] = aig.gate(n0);
  const auto [b0, b1] = aig.gate(n1);
  if ((a0 == (b0 ^ 1u) && a1 == (b1 ^ 1u)) ||
      (a0 == (b1 ^ 1u) && a1 == (b0 ^ 1u))) {
    out_x = a0;
    out_y = a1;
    out_neg = lit & 1u;
    return true;
  }
  return false;
}

// Recognize 2:1 mux `ite(sel, d1, d0)` in AIG representation, handling AND-OR
// muxes (both root polarities), XOR muxes, and commuted/inverted selectors.
// Canonicalizes `out_sel` to positive node literal `(sel_nd << 1)`.
inline bool extract_ite(const AigView& aig, uint32_t lit,
                        uint32_t& out_sel, uint32_t& out_d1, uint32_t& out_d0) {
  const uint32_t nd = lit >> 1;
  if (nd <= aig.n_pi || nd >= aig.len) return false;
  const uint32_t pol = lit & 1u;
  const auto [l0, l1] = aig.gate(nd);
  if ((l0 & 1u) != 1u || (l1 & 1u) != 1u) return false;
  const uint32_t n0 = l0 >> 1;
  const uint32_t n1 = l1 >> 1;
  if (n0 <= aig.n_pi || n1 <= aig.n_pi) return false;

  const auto [a0, a1] = aig.gate(n0);
  const auto [b0, b1] = aig.gate(n1);
  const bool is_xor =
      (a0 == (b0 ^ 1u) && a1 == (b1 ^ 1u)) ||
      (a0 == (b1 ^ 1u) && a1 == (b0 ^ 1u));
  if (is_xor) {
    for (int sw = 0; sw < 2; ++sw) {
      const uint32_t cx = (sw == 0) ? a0 : a1;
      const uint32_t cm = (sw == 0) ? a1 : a0;
      if ((cm & 1u) != 0u || (cm >> 1) <= aig.n_pi) continue;
      const auto [m0, m1] = aig.gate(cm >> 1);
      for (int msw = 0; msw < 2; ++msw) {
        uint32_t s = (msw == 0) ? m0 : m1;
        const uint32_t xtf = (msw == 0) ? m1 : m0;
        uint32_t u = 0u, v = 0u, xneg = 0u;
        if (!extract_xor_pair(aig, xtf, u, v, xneg)) continue;
        uint32_t d1 = 0u;
        if ((u >> 1) == (cx >> 1)) {
          d1 = v ^ (u ^ cx) ^ xneg;
        } else if ((v >> 1) == (cx >> 1)) {
          d1 = u ^ (v ^ cx) ^ xneg;
        } else {
          continue;
        }
        uint32_t d0 = cx;
        if (pol != 0u) {
          d1 ^= 1u;
          d0 ^= 1u;
        }
        if ((s & 1u) != 0u) {
          s ^= 1u;
          std::swap(d1, d0);
        }
        out_sel = s;
        out_d1 = d1;
        out_d0 = d0;
        return true;
      }
    }
    return false;
  }

  uint32_t sel = 0u, d1 = 0u, d0 = 0u;
  if (a0 == (b0 ^ 1u)) {
    sel = a0; d1 = a1; d0 = b1;
  } else if (a0 == (b1 ^ 1u)) {
    sel = a0; d1 = a1; d0 = b0;
  } else if (a1 == (b0 ^ 1u)) {
    sel = a1; d1 = a0; d0 = b1;
  } else if (a1 == (b1 ^ 1u)) {
    sel = a1; d1 = a0; d0 = b0;
  } else {
    return false;
  }
  if (pol == 0u) {
    d1 ^= 1u;
    d0 ^= 1u;
  }
  if ((sel & 1u) != 0u) {
    sel ^= 1u;
    std::swap(d1, d0);
  }
  out_sel = sel;
  out_d1 = d1;
  out_d0 = d0;
  return true;
}

inline bool extract_degenerate_and_mux(const AigView& aig, uint32_t lit,
                                       uint32_t target_sel_nd,
                                       uint32_t& out_d1, uint32_t& out_d0) {
  const uint32_t nd = lit >> 1;
  if (nd <= aig.n_pi || nd >= aig.len) return false;
  const uint32_t pol = lit & 1u;
  const auto [l0, l1] = aig.gate(nd);
  for (int sw = 0; sw < 2; ++sw) {
    const uint32_t s = (sw == 0) ? l0 : l1;
    const uint32_t x = (sw == 0) ? l1 : l0;
    if ((s >> 1) != target_sel_nd) continue;
    uint32_t d1 = ((s & 1u) == 0u) ? x : 0u;
    uint32_t d0 = ((s & 1u) == 0u) ? 0u : x;
    if (pol != 0u) {
      d1 ^= 1u;
      d0 ^= 1u;
    }
    out_d1 = d1;
    out_d0 = d0;
    return true;
  }
  return false;
}

inline bool sim_match_pol(const CecProb& prob,
                          const std::vector<uint64_t>* orig_sim,
                          uint32_t sim_words,
                          uint32_t lit_a, uint32_t lit_b,
                          uint8_t& out_pol, bool allow_inv) {
  if (orig_sim == nullptr || sim_words == 0u ||
      orig_sim->size() < static_cast<size_t>(prob.orig_len()) * sim_words) {
    out_pol = 0u;
    return true;
  }
  const uint64_t* sa = &(*orig_sim)[static_cast<size_t>(lit_a >> 1) * sim_words];
  const uint64_t* sb = &(*orig_sim)[static_cast<size_t>(lit_b >> 1) * sim_words];
  const uint64_t ma = (lit_a & 1u) ? ~0ULL : 0ULL;
  const uint64_t mb = (lit_b & 1u) ? ~0ULL : 0ULL;
  const uint64_t last_mask =
      (prob.n_pi < 6u) ? ((1ULL << (1u << prob.n_pi)) - 1ULL) : ~0ULL;
  bool eq0 = true;
  bool eq1 = allow_inv;
  for (uint32_t w = 0u; w < sim_words; ++w) {
    const uint64_t va = sa[w] ^ ma;
    const uint64_t vb = sb[w] ^ mb;
    uint64_t diff = va ^ vb;
    uint64_t sum = ~(va ^ vb);
    if (w + 1u == sim_words && prob.n_pi < 6u) {
      diff &= last_mask;
      sum &= last_mask;
    }
    if (diff != 0ULL) eq0 = false;
    if (sum != 0ULL) eq1 = false;
    if (!eq0 && !eq1) return false;
  }
  if (eq0) {
    out_pol = 0u;
    return true;
  }
  if (eq1) {
    out_pol = 1u;
    return true;
  }
  return false;
}

inline bool verify_orig_pair_sat(const CecProb& prob,
                                 uint32_t lit_a, uint32_t lit_b,
                                 uint32_t max_coi_gates, uint32_t cut_limit,
                                 uint64_t conflict_budget) {
  if (lit_a == lit_b) return true;
  if (lit_a == (lit_b ^ 1u)) return false;

  std::vector<uint8_t> in_coi(prob.orig_len(), 0u);
  std::vector<uint32_t> stk;
  auto push = [&](uint32_t nd) {
    if (nd > prob.n_pi && nd < prob.orig_len() && !in_coi[nd]) {
      in_coi[nd] = 1u;
      stk.push_back(nd);
    }
  };
  push(lit_a >> 1);
  push(lit_b >> 1);
  uint32_t coi_cnt = 0u;
  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    ++coi_cnt;
    if (max_coi_gates > 0u && coi_cnt > max_coi_gates) return false;
    const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
    push(l0 >> 1);
    push(l1 >> 1);
  }

  WorkingAig waig(prob.n_pi, std::max<uint32_t>(256u, coi_cnt + 16u));
  std::vector<uint32_t> sub(prob.orig_len(), 0u);
  for (uint32_t i = 1u; i <= prob.n_pi; ++i) sub[i] = 2u * i;
  for (uint32_t g = prob.n_pi + 1u; g < prob.orig_len(); ++g) {
    if (!in_coi[g]) continue;
    const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
    const uint32_t s0 = sub[l0 >> 1] ^ (l0 & 1u);
    const uint32_t s1 = sub[l1 >> 1] ^ (l1 & 1u);
    sub[g] = waig.mk_and(s0, s1);
  }
  const uint32_t wa = sub[lit_a >> 1] ^ (lit_a & 1u);
  const uint32_t wb = sub[lit_b >> 1] ^ (lit_b & 1u);
  ConeScratch scratch;
  auto res = verify_equiv_sat(waig, scratch, wa, wb, cut_limit, conflict_budget, true);
  return res.status == SatStatus::Unsat;
}

inline void peel_outer_muxes(
    const CecProb& prob,
    const std::vector<uint32_t>& unresolved_pos,
    const ArtDetectConfig& cfg,
    const std::vector<uint64_t>* orig_sim,
    uint32_t sim_words,
    std::vector<std::pair<uint32_t, uint32_t>>& eff_pairs,
    std::vector<uint8_t>& peeled,
    std::vector<uint8_t>& fast_resolved,
    std::vector<UnknownOrigPair>& out_force_merges) {
  eff_pairs = prob.outs;
  peeled.assign(prob.n_out, 0u);
  fast_resolved.assign(prob.n_out, 0u);
  out_force_merges.clear();

  const AigView pview = AigView::from_prob(prob);
  std::unordered_map<uint64_t, int> sel_cache;  // -1 = fail, 0 = eq pol0, 1 = eq pol1
  std::unordered_map<uint64_t, bool> branch_cache;
  std::unordered_set<uint32_t> seen_force;

  auto record_force = [&](uint32_t lit_a, uint32_t lit_b, uint8_t pol) {
    const uint32_t na = lit_a >> 1;
    const uint32_t nb = lit_b >> 1;
    if (na == nb) return;
    const uint32_t tgt = std::max(na, nb);
    const uint32_t oth_nd = std::min(na, nb);
    const uint32_t oth_pol = ((lit_a & 1u) ^ (lit_b & 1u) ^ pol);
    if (tgt > prob.n_pi && seen_force.insert(tgt).second) {
      out_force_merges.push_back({tgt, (oth_nd << 1) | oth_pol});
    }
  };

  auto check_sel_equiv = [&](uint32_t sel_l, uint32_t sel_r, uint8_t& out_pol) -> bool {
    if (sel_l == sel_r) {
      out_pol = 0u;
      return true;
    }
    if (sel_l == (sel_r ^ 1u)) {
      out_pol = 1u;
      return true;
    }
    const uint64_t key = (static_cast<uint64_t>(sel_l >> 1) << 32) | (sel_r >> 1);
    auto it = sel_cache.find(key);
    if (it != sel_cache.end()) {
      if (it->second < 0) return false;
      out_pol = static_cast<uint8_t>(it->second);
      return true;
    }
    uint8_t sim_pol = 0u;
    const bool have_sim = (orig_sim != nullptr && sim_words > 0u);
    if (have_sim && !sim_match_pol(prob, orig_sim, sim_words, sel_l, sel_r, sim_pol, true)) {
      sel_cache[key] = -1;
      return false;
    }
    const uint64_t budget = std::max<uint64_t>(cfg.pre_art_merge_budget, 4000ULL);
    if ((!have_sim || sim_pol == 0u) &&
        verify_orig_pair_sat(prob, sel_l, sel_r, 8192u, cfg.pre_art_cut_limit, budget)) {
      sel_cache[key] = 0;
      out_pol = 0u;
      return true;
    }
    if ((!have_sim || sim_pol == 1u) &&
        verify_orig_pair_sat(prob, sel_l, sel_r ^ 1u, 8192u, cfg.pre_art_cut_limit, budget)) {
      sel_cache[key] = 1;
      out_pol = 1u;
      return true;
    }
    sel_cache[key] = -1;
    return false;
  };

  auto check_hold_equiv = [&](uint32_t la, uint32_t lb) -> bool {
    if (la == lb) return true;
    if (la == (lb ^ 1u)) return false;
    uint32_t ka = la, kb = lb;
    if (ka > kb) std::swap(ka, kb);
    const uint64_t key = (static_cast<uint64_t>(ka) << 32) | kb;
    auto it = branch_cache.find(key);
    if (it != branch_cache.end()) return it->second;
    uint8_t dummy_pol = 0u;
    if (orig_sim != nullptr && sim_words > 0u &&
        !sim_match_pol(prob, orig_sim, sim_words, la, lb, dummy_pol, false)) {
      branch_cache[key] = false;
      return false;
    }
    const bool ok = verify_orig_pair_sat(prob, la, lb, 2048u, cfg.pre_art_cut_limit, 1000ULL);
    branch_cache[key] = ok;
    return ok;
  };

  std::vector<uint8_t> resolved_after_peel(prob.n_out, 0u);
  for (int round = 0; round < 3; ++round) {
    std::vector<std::pair<uint32_t, uint32_t>> verified_sels;
    std::unordered_set<uint64_t> seen_vsel;
    for (uint32_t idx : unresolved_pos) {
      if (fast_resolved[idx]) continue;
      uint32_t sl = 0u, d1l = 0u, d0l = 0u;
      uint32_t sr = 0u, d1r = 0u, d0r = 0u;
      if (!extract_ite(pview, eff_pairs[idx].first, sl, d1l, d0l) ||
          !extract_ite(pview, eff_pairs[idx].second, sr, d1r, d0r)) {
        continue;
      }
      uint8_t spol = 0u;
      if (check_sel_equiv(sl, sr, spol)) {
        const uint64_t sk = (static_cast<uint64_t>(sl >> 1) << 32) | (sr >> 1);
        if (seen_vsel.insert(sk).second) {
          verified_sels.emplace_back(sl >> 1, sr >> 1);
        }
      }
    }
    if (verified_sels.empty()) break;

    struct MatchedMux {
      uint32_t idx, sl, sr, b0_l, b0_r, b1_l, b1_r;
      uint8_t spol;
      bool eq0, eq1;
    };
    struct SelVotes {
      uint32_t b1_arith = 0u;
      uint32_t b0_arith = 0u;
    };
    std::vector<MatchedMux> matches;
    std::unordered_map<uint64_t, SelVotes> sel_votes;

    for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
      if (fast_resolved[idx]) continue;
      const auto [cur_l, cur_r] = eff_pairs[idx];
      uint32_t sl = 0u, d1l = 0u, d0l = 0u;
      uint32_t sr = 0u, d1r = 0u, d0r = 0u;
      bool got_l = extract_ite(pview, cur_l, sl, d1l, d0l);
      bool got_r = extract_ite(pview, cur_r, sr, d1r, d0r);
      uint8_t spol = 0u;
      bool matched = false;
      if (got_l && got_r && check_sel_equiv(sl, sr, spol)) {
        matched = true;
      } else {
        for (const auto [vsl_nd, vsr_nd] : verified_sels) {
          uint32_t td1l = 0u, td0l = 0u, td1r = 0u, td0r = 0u;
          bool ok_l = got_l && ((sl >> 1) == vsl_nd);
          if (ok_l) {
            td1l = d1l; td0l = d0l;
          } else {
            ok_l = extract_degenerate_and_mux(pview, cur_l, vsl_nd, td1l, td0l);
          }
          bool ok_r = got_r && ((sr >> 1) == vsr_nd);
          if (ok_r) {
            td1r = d1r; td0r = d0r;
          } else {
            ok_r = extract_degenerate_and_mux(pview, cur_r, vsr_nd, td1r, td0r);
          }
          if (ok_l && ok_r && check_sel_equiv(vsl_nd << 1, vsr_nd << 1, spol)) {
            sl = vsl_nd << 1;
            sr = vsr_nd << 1;
            d1l = td1l; d0l = td0l;
            d1r = td1r; d0r = td0r;
            matched = true;
            break;
          }
        }
      }
      if (!matched) continue;

      const uint32_t b1_l = d1l;
      const uint32_t b1_r = (spol == 0u) ? d1r : d0r;
      const uint32_t b0_l = d0l;
      const uint32_t b0_r = (spol == 0u) ? d0r : d1r;
      const bool eq0 = check_hold_equiv(b0_l, b0_r);
      const bool eq1 = check_hold_equiv(b1_l, b1_r);
      if (!eq0 && !eq1) continue;
      const uint64_t sk = (static_cast<uint64_t>(sl >> 1) << 32) | (sr >> 1);
      if (eq0 && !eq1) ++sel_votes[sk].b1_arith;
      else if (eq1 && !eq0) ++sel_votes[sk].b0_arith;
      matches.push_back({idx, sl, sr, b0_l, b0_r, b1_l, b1_r, spol, eq0, eq1});
    }

    bool any_peeled = false;
    auto apply_peel = [&](const MatchedMux& m, uint32_t hl, uint32_t hr,
                          uint32_t al, uint32_t ar, bool res) {
      record_force(m.sl, m.sr, m.spol);
      record_force(hl, hr, 0u);
      eff_pairs[m.idx] = {al, ar};
      peeled[m.idx] = 1u;
      if (res) resolved_after_peel[m.idx] = 1u;
      any_peeled = true;
    };
    for (const auto& m : matches) {
      resolved_after_peel[m.idx] = 0u;
      if (m.eq0 && m.eq1) {
        const auto vt = sel_votes[(static_cast<uint64_t>(m.sl >> 1) << 32) | (m.sr >> 1)];
        int br = (vt.b1_arith > 0u && vt.b0_arith == 0u) ? 1
               : (vt.b0_arith > 0u && vt.b1_arith == 0u) ? 0 : -1;
        if (br < 0 && (vt.b1_arith > 0u || vt.b0_arith > 0u)) {
          const bool l0 = ((m.b0_l >> 1) <= prob.n_pi) && ((m.b0_r >> 1) <= prob.n_pi);
          const bool l1 = ((m.b1_l >> 1) <= prob.n_pi) && ((m.b1_r >> 1) <= prob.n_pi);
          br = (l0 != l1) ? (l0 ? 1 : 0) : ((vt.b1_arith >= vt.b0_arith) ? 1 : 0);
        }
        if (br == 1) apply_peel(m, m.b0_l, m.b0_r, m.b1_l, m.b1_r, true);
        else if (br == 0) apply_peel(m, m.b1_l, m.b1_r, m.b0_l, m.b0_r, true);
        else {
          record_force(m.sl, m.sr, m.spol);
          record_force(m.b0_l, m.b0_r, 0u);
          record_force(m.b1_l, m.b1_r, 0u);
          fast_resolved[m.idx] = 1u;
          any_peeled = true;
        }
      } else if (m.eq0) apply_peel(m, m.b0_l, m.b0_r, m.b1_l, m.b1_r, false);
      else if (m.eq1) apply_peel(m, m.b1_l, m.b1_r, m.b0_l, m.b0_r, false);
    }
    if (!any_peeled) break;
  }
  for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
    if (resolved_after_peel[idx]) fast_resolved[idx] = 1u;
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
    const ArtDetectConfig& cfg,
    const std::vector<uint64_t>* orig_sim = nullptr,
    uint32_t sim_words = 0u) {
  if (!cfg.spec_path.empty()) {
    return detail::load_spec_bundles(prob, pass1_merges, cfg, orig_sim, sim_words);
  }
  if (unresolved_pos.empty()) return {};

  const detail::OrigStats stats(prob);

  // 1. Peel outer identical-branch hold/enable muxes and collect wide-selector
  //    SAT merge targets BEFORE constructing `PreArtSwept` and clustering.
  std::vector<std::pair<uint32_t, uint32_t>> eff_pairs;
  std::vector<uint8_t> peeled;
  std::vector<uint8_t> fast_resolved;
  std::vector<UnknownOrigPair> force_merges;
  detail::peel_outer_muxes(prob, unresolved_pos, cfg, orig_sim, sim_words,
                           eff_pairs, peeled, fast_resolved, force_merges);

  uint64_t unres_bloom = 0ULL;
  for (uint32_t idx : unresolved_pos) {
    if (fast_resolved[idx]) continue;
    unres_bloom |= stats.bloom64[prob.outs[idx].first >> 1] |
                   stats.bloom64[prob.outs[idx].second >> 1];
  }
  for (const auto& fm : force_merges) {
    unres_bloom |= stats.bloom64[fm.orig_gate] | stats.bloom64[fm.orig_other_lit >> 1];
  }

  std::vector<uint32_t> swept_roots;
  swept_roots.reserve(prob.n_out * 2u + force_merges.size() * 2u);
  for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
    const auto [el, er] = eff_pairs[idx];
    const uint64_t bm = stats.bloom64[el >> 1] | stats.bloom64[er >> 1];
    if ((bm & ~unres_bloom) == 0ULL) {
      swept_roots.push_back(prob.outs[idx].first);
      swept_roots.push_back(prob.outs[idx].second);
    }
  }
  for (const auto& fm : force_merges) {
    swept_roots.push_back(fm.orig_gate << 1);
    swept_roots.push_back(fm.orig_other_lit);
  }
  const detail::PreArtSwept swept(prob, swept_roots, pass1_merges, cfg,
                                  orig_sim, sim_words, force_merges);

  // 2. Fast pre-clustering resolution of easy non-arithmetic sibling POs
  //    (on peeled inner cones in `swept.pre_waig`), then build `unres_feats`
  //    using ONLY the peeled inner cones `(el, er)` for clean clustering hygiene.
  std::vector<detail::PairFeature> unres_feats;
  unres_feats.reserve(unresolved_pos.size());
  ConeScratch fast_scratch;
  for (uint32_t idx : unresolved_pos) {
    if (fast_resolved[idx]) continue;
    const auto [el, er] = eff_pairs[idx];
    const uint32_t wl = swept.map_orig_lit(el);
    const uint32_t wr = swept.map_orig_lit(er);
    if (wl == wr) {
      fast_resolved[idx] = 1u;
      continue;
    }
    if (wl != (wr ^ 1u)) {
      auto r_fast = verify_equiv_sat(swept.pre_waig, fast_scratch, wl, wr,
                                     cfg.pre_art_cut_limit, 1000ULL, false);
      if (r_fast.status == SatStatus::Unknown) {
        std::vector<uint32_t> full_cone;
        bool hit_lim = false;
        fast_scratch.extract(swept.pre_waig, wl, wr, false, 4096u, full_cone, hit_lim);
        if (!hit_lim) {
          r_fast = solve_cone_with_core(swept.pre_waig, fast_scratch, full_cone,
                                        wl, wr, false, 1000ULL);
        }
      }
      if (r_fast.status == SatStatus::Unsat) {
        fast_resolved[idx] = 1u;
        continue;
      }
    }

    detail::PairFeature pf;
    pf.index = idx;
    pf.ol = el;
    pf.or_ = er;
    pf.outer_ol = prob.outs[idx].first;
    pf.outer_or = prob.outs[idx].second;
    pf.peeled = (peeled[idx] != 0u);
    stats.compute_pi_support(prob, el, er, pf.supp, pf.coi_gates);
    pf.depth = std::max(stats.topo_depth[el >> 1], stats.topo_depth[er >> 1]);
    if (!pf.supp.empty()) unres_feats.push_back(std::move(pf));
  }

  std::vector<uint8_t> used_target(prob.orig_len(), 0u);
  std::vector<uint8_t> po_covered(prob.n_out, 0u);
  std::vector<ArtBundleCandidate> accepted;

  auto clusters = detail::cluster_by_support(unres_feats);
  for (const auto& cl : clusters) {
    detail::try_po_bundle_variants(prob, stats, swept, cl, eff_pairs, peeled, cfg,
                                   used_target, accepted, po_covered, force_merges);
  }

  std::vector<uint32_t> remaining_pos;
  for (uint32_t idx : unresolved_pos) {
    if (!po_covered[idx] && !fast_resolved[idx]) remaining_pos.push_back(idx);
  }
  if (!remaining_pos.empty()) {
    detail::detect_internal_bundles(
        prob, stats, swept, remaining_pos, unknown_pairs, pass1_merges, cfg, used_target, accepted);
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
  // Bundle was already verified by ARiSCA on `PreArtSwept` under `arisca_deadline_ms`;
  // give Pass 2 slightly more headroom against OS jitter unless explicit small timeout.
  const uint64_t p2_ms = cfg.deadline_explicit
                             ? cfg.arisca_deadline_ms
                             : std::max<uint64_t>(detail::effective_arisca_deadline_ms(cfg), 10000ULL);
  return detail::verify_with_arisca(
      waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone, cfg, p2_ms);
}

}  // namespace cec_tools
