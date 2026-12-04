#pragma once
// Lower-half LCU/CSA carry reconstruction for upper-half multiplier CEC
// (`OP_EQUIV_ART_CUT_AUX`, tag = 8 in `Cec/Src/ArtBridge.lean`).
//
// When standard `detect_art_word_bundles` fails because lower-half sum bits of
// a shifted product `(x * z) >> W` were DCE'd, `reconstruct_upper_lower_half`
// parses each side's `$lcu` prefix tree rooted at `Y[0] = P_W ^ CO[W-1]`,
// synthesizes the down-sweep carries `CO[k]` and lower sums `R[k] = P_k ^ CO[k-1]`
// using purely auxiliary AND gates appended strictly after `n_cut + n_cone`,
// aligns suffixes via 256-pattern simulation + COI-isolated `live ∪ xor` recovery
// for any remaining low prefix bits, and verifies the resulting `2 * (w_lo + w_hi)`
// miter in-process via `arisca::solve_aig(..., SpecKind::Miter)`.

#include "cec_art_detect.hpp"

#include <array>
#include <limits>
#include <memory>

namespace cec_tools {

struct UpperArtBundle {
  ArtBundleCandidate base;
  uint32_t w_lo = 0u;
  std::vector<uint32_t> aux_gates;  // `2 * n_aux` local `(r0, r1)` literals
  std::vector<uint32_t> aux_olits;  // `2 * w_lo` local literals: `R_L ++ R_R`
};

namespace upper_detail {

struct Sim256 {
  std::array<uint64_t, 4> w{};
  bool operator==(const Sim256& o) const { return w == o.w; }
  bool operator!=(const Sim256& o) const { return w != o.w; }
  Sim256 operator^(const Sim256& o) const {
    return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
  }
  Sim256 operator&(const Sim256& o) const {
    return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
  }
  Sim256 inverted() const {
    return {{~w[0], ~w[1], ~w[2], ~w[3]}};
  }
};

struct Sim256Hash {
  size_t operator()(const Sim256& s) const {
    uint64_t h = 0x517cc1b727220a95ULL;
    for (uint64_t v : s.w) {
      h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return static_cast<size_t>(h);
  }
};

struct AuxAigBuilder {
  uint32_t n_in = 0u;
  uint32_t nv0 = 0u;
  uint32_t nv = 0u;
  std::vector<arisca::AndGate> ands;  // indexed by `nd - (n_in + 1)`
  std::unordered_map<uint64_t, uint32_t> ht;
  mutable std::vector<uint32_t> supp_stamp;
  mutable uint32_t cur_supp_stamp = 0u;

  explicit AuxAigBuilder(const arisca::RawAig& base)
      : n_in(base.n_in),
        nv0(1u + base.n_in + static_cast<uint32_t>(base.ands.size())),
        nv(nv0),
        ands(base.ands) {
    ht.reserve(base.ands.size() * 2u + 128u);
    for (size_t k = 0u; k < base.ands.size(); ++k) {
      uint32_t r0 = base.ands[k].rhs0;
      uint32_t r1 = base.ands[k].rhs1;
      if (r0 > r1) std::swap(r0, r1);
      const uint64_t key = (static_cast<uint64_t>(r0) << 32) | r1;
      const uint32_t lhs = 2u * (1u + n_in + static_cast<uint32_t>(k));
      ht.emplace(key, lhs);
    }
  }

  bool is_and(uint32_t lit) const {
    const uint32_t nd = lit >> 1;
    return (lit & 1u) == 0u && nd > n_in && nd < nv;
  }

  std::pair<uint32_t, uint32_t> gate(uint32_t lit_or_nd_shifted) const {
    const uint32_t nd = lit_or_nd_shifted >> 1;
    const auto& g = ands[nd - (n_in + 1u)];
    return {g.rhs0, g.rhs1};
  }

  uint32_t mk_and(uint32_t a, uint32_t b) {
    if (a == 0u || b == 0u || a == (b ^ 1u)) return 0u;
    if (a == 1u) return b;
    if (b == 1u || a == b) return a;
    if (a > b) std::swap(a, b);
    const uint64_t key = (static_cast<uint64_t>(a) << 32) | b;
    auto it = ht.find(key);
    if (it != ht.end()) return it->second;
    const uint32_t lhs = 2u * nv;
    ++nv;
    ands.push_back(arisca::AndGate{a, b});
    ht.emplace(key, lhs);
    return lhs;
  }

  uint32_t mk_or(uint32_t a, uint32_t b) {
    return mk_and(a ^ 1u, b ^ 1u) ^ 1u;
  }

  uint32_t mk_xor(uint32_t a, uint32_t b) {
    return mk_and(mk_and(a, b) ^ 1u, mk_and(a ^ 1u, b ^ 1u) ^ 1u);
  }

  bool match_xor(uint32_t lit, uint32_t& out_a, uint32_t& out_b) const {
    const uint32_t nd = lit >> 1;
    if (nd <= n_in || nd >= nv) return false;
    const auto [r0, r1] = ands[nd - (n_in + 1u)];
    if ((r0 & 1u) == 0u || (r1 & 1u) == 0u) return false;
    const uint32_t n0 = r0 >> 1;
    const uint32_t n1 = r1 >> 1;
    if (n0 <= n_in || n0 >= nv || n1 <= n_in || n1 >= nv) return false;
    const auto [a0, a1] = ands[n0 - (n_in + 1u)];
    const auto [b0, b1] = ands[n1 - (n_in + 1u)];
    if ((a0 == (b0 ^ 1u) && a1 == (b1 ^ 1u)) ||
        (a0 == (b1 ^ 1u) && a1 == (b0 ^ 1u))) {
      out_a = a0;
      out_b = a1;
      return true;
    }
    return false;
  }

  bool match_or(uint32_t lit, uint32_t& out_a, uint32_t& out_b) const {
    const uint32_t nd = lit >> 1;
    if ((lit & 1u) != 1u || nd <= n_in || nd >= nv) return false;
    const auto [r0, r1] = ands[nd - (n_in + 1u)];
    out_a = r0 ^ 1u;
    out_b = r1 ^ 1u;
    return true;
  }

  bool is_ha_pair(uint32_t g_lit, uint32_t p_lit) const {
    if (!is_and(g_lit)) return false;
    uint32_t x = 0u, y = 0u;
    if (!match_xor(p_lit, x, y)) return false;
    const auto [g0, g1] = gate(g_lit);
    return ((g0 >> 1) == (x >> 1) && (g1 >> 1) == (y >> 1)) ||
           ((g0 >> 1) == (y >> 1) && (g1 >> 1) == (x >> 1));
  }

  bool is_all_xor_and(uint32_t lit) const {
    uint32_t a0 = 0u, a1 = 0u;
    if (match_xor(lit, a0, a1)) {
      return !((a0 >> 1) <= n_in && (a1 >> 1) <= n_in);
    }
    if (!is_and(lit)) return false;
    const auto [r0, r1] = gate(lit);
    return is_all_xor_and(r0) && is_all_xor_and(r1);
  }

  void collect_raw_and_factors(uint32_t lit, std::vector<uint32_t>& out) const {
    uint32_t a0 = 0u, a1 = 0u;
    if (match_xor(lit, a0, a1)) {
      out.push_back(lit);
      return;
    }
    if (is_and(lit)) {
      const auto [r0, r1] = gate(lit);
      collect_raw_and_factors(r0, out);
      collect_raw_and_factors(r1, out);
    } else {
      out.push_back(lit);
    }
  }

  uint32_t pi_supp_sz(uint32_t lit) const {
    const uint32_t root = lit >> 1;
    if (root == 0u || root >= nv) return 0u;
    if (supp_stamp.size() < nv) supp_stamp.resize(nv, 0u);
    if (++cur_supp_stamp == 0u) {
      std::fill(supp_stamp.begin(), supp_stamp.end(), 0u);
      cur_supp_stamp = 1u;
    }
    const uint32_t st = cur_supp_stamp;
    std::vector<uint32_t> stk;
    stk.push_back(root);
    uint32_t cnt = 0u;
    while (!stk.empty()) {
      const uint32_t nd = stk.back();
      stk.pop_back();
      if (nd == 0u || supp_stamp[nd] == st) continue;
      supp_stamp[nd] = st;
      if (nd <= n_in) {
        ++cnt;
      } else {
        const auto [r0, r1] = ands[nd - (n_in + 1u)];
        stk.push_back(r0 >> 1);
        stk.push_back(r1 >> 1);
      }
    }
    return cnt;
  }
};

struct LcuNode {
  bool is_leaf = true;
  uint32_t g_lit = 0u;
  uint32_t node_lit = 0u;
  std::vector<uint32_t> p_facs;
  std::unique_ptr<LcuNode> g_hi;
  std::unique_ptr<LcuNode> g_lo;
};

inline bool has_or_stop_ha(const AuxAigBuilder& b, uint32_t x,
                           const std::vector<uint32_t>& anc_ps) {
  uint32_t u = 0u, v = 0u;
  if (b.match_or(x, u, v)) return true;
  if (b.match_xor(x, u, v) || !b.is_and(x)) return false;
  for (uint32_t p : anc_ps) {
    if (b.is_ha_pair(x, p)) return true;
  }
  const auto [r0, r1] = b.gate(x);
  return has_or_stop_ha(b, r0, anc_ps) || has_or_stop_ha(b, r1, anc_ps);
}

inline std::vector<uint32_t> split_tc(const AuxAigBuilder& b, uint32_t t_c,
                                      const std::vector<uint32_t>& anc_ps) {
  std::vector<uint32_t> res;
  auto rec = [&](auto& self, uint32_t x) -> void {
    uint32_t u = 0u, v = 0u;
    if (b.match_xor(x, u, v)) {
      res.push_back(x);
      return;
    }
    if (b.is_and(x)) {
      bool is_ha = false;
      for (uint32_t p : anc_ps) {
        if (b.is_ha_pair(x, p)) {
          is_ha = true;
          break;
        }
      }
      if (!is_ha) {
        const auto [r0, r1] = b.gate(x);
        if (has_or_stop_ha(b, x, anc_ps) || b.is_all_xor_and(x) ||
            b.is_all_xor_and(r0) || b.is_all_xor_and(r1)) {
          self(self, r0);
          self(self, r1);
          return;
        }
      }
    }
    res.push_back(x);
  };
  rec(rec, t_c);
  return res;
}

inline void collect_tree_p_map(const LcuNode* t,
                               std::unordered_map<uint32_t, uint32_t>& out) {
  if (t == nullptr) return;
  for (uint32_t p : t->p_facs) {
    out[p >> 1] = p;
  }
  if (!t->is_leaf) {
    collect_tree_p_map(t->g_hi.get(), out);
    collect_tree_p_map(t->g_lo.get(), out);
  }
}

inline void collect_tree_g_leaves(const LcuNode* t, std::vector<uint32_t>& out) {
  if (t == nullptr) return;
  if (t->is_leaf) {
    if (t->g_lit >= 2u) out.push_back(t->g_lit);
    return;
  }
  collect_tree_g_leaves(t->g_hi.get(), out);
  collect_tree_g_leaves(t->g_lo.get(), out);
}

inline uint32_t min_leaf_supp(const AuxAigBuilder& b, const LcuNode* t) {
  if (t == nullptr) return std::numeric_limits<uint32_t>::max();
  if (t->is_leaf) {
    if (!t->p_facs.empty()) {
      uint32_t m = std::numeric_limits<uint32_t>::max();
      for (uint32_t p : t->p_facs) m = std::min(m, b.pi_supp_sz(p));
      return m;
    }
    return (t->g_lit >= 2u) ? b.pi_supp_sz(t->g_lit)
                            : std::numeric_limits<uint32_t>::max();
  }
  return std::min(min_leaf_supp(b, t->g_hi.get()), min_leaf_supp(b, t->g_lo.get()));
}

inline std::unique_ptr<LcuNode> make_leaf(uint32_t g_lit,
                                          std::vector<uint32_t> ps = {}) {
  auto n = std::make_unique<LcuNode>();
  n->is_leaf = true;
  n->g_lit = g_lit;
  n->p_facs = std::move(ps);
  return n;
}

inline std::unique_ptr<LcuNode> parse_lcu(AuxAigBuilder& b, uint32_t lit,
                                          const std::vector<uint32_t>& anc_ps,
                                          int depth = 0) {
  if (depth > 128) return make_leaf(lit);
  for (uint32_t p : anc_ps) {
    if (b.is_ha_pair(lit, p)) return make_leaf(lit);
  }
  uint32_t u = 0u, v = 0u;
  if (!b.match_or(lit, u, v)) return make_leaf(lit);

  struct Cand {
    std::array<uint32_t, 5> score{};
    uint32_t g_c = 0u;
    uint32_t t_c = 0u;
    std::vector<uint32_t> facs;
    std::vector<uint32_t> non_xor;
  };
  std::vector<Cand> cands;
  const std::pair<uint32_t, uint32_t> or_sides[2] = {{u, v}, {v, u}};
  for (const auto [g_c, t_c] : or_sides) {
    if (!b.is_and(t_c)) continue;
    std::vector<uint32_t> facs = split_tc(b, t_c, anc_ps);
    bool any_xor = false;
    uint32_t dummy0 = 0u, dummy1 = 0u;
    for (uint32_t f : facs) {
      if (b.match_xor(f, dummy0, dummy1)) {
        any_xor = true;
        break;
      }
    }
    if (!any_xor) continue;
    uint32_t has_ha = 0u;
    std::vector<uint32_t> non_xor;
    uint32_t glo_or_score = 0u;
    for (uint32_t f : facs) {
      if (b.is_ha_pair(g_c, f)) has_ha = 1u;
      if (!b.match_xor(f, dummy0, dummy1)) {
        non_xor.push_back(f);
        if (b.match_or(f, dummy0, dummy1)) ++glo_or_score;
      }
    }
    const uint32_t g_or = b.match_or(g_c, dummy0, dummy1) ? 1u : 0u;
    Cand c;
    c.score = {has_ha, g_or, glo_or_score, static_cast<uint32_t>(facs.size()), g_c};
    c.g_c = g_c;
    c.t_c = t_c;
    c.facs = std::move(facs);
    c.non_xor = std::move(non_xor);
    cands.push_back(std::move(c));
  }
  if (cands.empty()) return make_leaf(lit);

  const size_t best_idx = (cands.size() == 2u && cands[1].score > cands[0].score) ? 1u : 0u;
  const Cand& best = cands[best_idx];
  const uint32_t g_c = best.g_c;
  const uint32_t t_c = best.t_c;
  const auto& facs = best.facs;
  const auto& non_xor = best.non_xor;

  std::vector<uint32_t> p_facs;
  uint32_t d0 = 0u, d1 = 0u;
  for (uint32_t f : facs) {
    if (b.match_xor(f, d0, d1)) p_facs.push_back(f);
  }
  std::vector<uint32_t> new_anc = anc_ps;
  new_anc.insert(new_anc.end(), p_facs.begin(), p_facs.end());

  auto mk_ao = [&](std::unique_ptr<LcuNode> hi, std::vector<uint32_t> ps,
                   std::unique_ptr<LcuNode> lo) -> std::unique_ptr<LcuNode> {
    auto n = std::make_unique<LcuNode>();
    n->is_leaf = false;
    n->node_lit = lit;
    n->g_hi = std::move(hi);
    n->p_facs = std::move(ps);
    n->g_lo = std::move(lo);
    return n;
  };

  if (non_xor.size() == 1u) {
    return mk_ao(parse_lcu(b, g_c, new_anc, depth + 1), std::move(p_facs),
                 parse_lcu(b, non_xor[0], anc_ps, depth + 1));
  }

  if (non_xor.size() > 1u) {
    const auto [a0, a1] = b.gate(t_c);
    const std::pair<uint32_t, uint32_t> splits[2] = {{a0, a1}, {a1, a0}};
    for (const auto [px, rem] : splits) {
      if (b.match_xor(px, d0, d1) || (b.is_and(px) && b.is_all_xor_and(px))) {
        std::vector<uint32_t> ps;
        b.collect_raw_and_factors(px, ps);
        std::vector<uint32_t> hi_anc = anc_ps;
        hi_anc.insert(hi_anc.end(), ps.begin(), ps.end());
        return mk_ao(parse_lcu(b, g_c, hi_anc, depth + 1), std::move(ps),
                     parse_lcu(b, rem, anc_ps, depth + 1));
      }
    }
    uint32_t gl = non_xor[0];
    for (size_t i = 1u; i < non_xor.size(); ++i) {
      gl = b.mk_and(gl, non_xor[i]);
    }
    return mk_ao(parse_lcu(b, g_c, new_anc, depth + 1), std::move(p_facs),
                 make_leaf(gl));
  }

  // All factors in `t_c` are XORs.
  if (facs.size() == 1u && b.is_ha_pair(g_c, facs[0])) {
    return make_leaf(g_c, {facs[0]});
  }
  if (!b.match_or(g_c, d0, d1)) {
    std::vector<uint32_t> ha_p;
    for (uint32_t f : facs) {
      if (b.is_ha_pair(g_c, f)) ha_p.push_back(f);
    }
    if (!ha_p.empty() && facs.size() >= 2u) {
      std::vector<uint32_t> lo_p;
      for (uint32_t f : facs) {
        if (f != ha_p[0]) lo_p.push_back(f);
      }
      return mk_ao(make_leaf(g_c), {ha_p[0]}, make_leaf(0u, std::move(lo_p)));
    }
    return make_leaf(lit, facs);
  }

  auto g_hi = parse_lcu(b, g_c, new_anc, depth + 1);
  std::unordered_map<uint32_t, uint32_t> p_hi_map;
  collect_tree_p_map(g_hi.get(), p_hi_map);
  std::vector<uint32_t> g_hi_lvs;
  collect_tree_g_leaves(g_hi.get(), g_hi_lvs);

  std::vector<uint32_t> hi_p, lo_p;
  for (uint32_t f : facs) {
    bool in_hi = p_hi_map.count(f >> 1) != 0u;
    if (!in_hi) {
      for (uint32_t gl : g_hi_lvs) {
        if (b.is_ha_pair(gl, f)) {
          in_hi = true;
          break;
        }
      }
    }
    if (in_hi) hi_p.push_back(f);
    else lo_p.push_back(f);
  }
  if (lo_p.empty()) {
    auto it = std::min_element(facs.begin(), facs.end(), [&](uint32_t a, uint32_t c) {
      return b.pi_supp_sz(a) < b.pi_supp_sz(c);
    });
    const uint32_t min_f = *it;
    lo_p.push_back(min_f);
    hi_p.clear();
    for (uint32_t f : facs) {
      if (f != min_f) hi_p.push_back(f);
    }
  }
  const uint32_t min_hi = min_leaf_supp(b, g_hi.get());
  std::vector<uint32_t> lo_filtered;
  for (uint32_t f : lo_p) {
    if (b.pi_supp_sz(f) < min_hi) lo_filtered.push_back(f);
  }
  if (lo_filtered.empty()) lo_filtered = std::move(lo_p);
  return mk_ao(std::move(g_hi), std::move(hi_p), make_leaf(0u, std::move(lo_filtered)));
}

inline uint32_t eval_p(AuxAigBuilder& b, const LcuNode* t) {
  std::unordered_map<uint32_t, uint32_t> pm;
  collect_tree_p_map(t, pm);
  std::vector<uint32_t> keys;
  keys.reserve(pm.size());
  for (const auto& [k, _] : pm) keys.push_back(k);
  std::sort(keys.begin(), keys.end());
  uint32_t acc = 1u;
  for (uint32_t k : keys) acc = b.mk_and(acc, pm[k]);
  return acc;
}

inline uint32_t eval_g(AuxAigBuilder& b, const LcuNode* t) {
  if (t->is_leaf) {
    if (t->g_lit == 0u && !t->p_facs.empty()) {
      uint32_t acc = 1u;
      for (uint32_t p : t->p_facs) acc = b.mk_and(acc, p);
      return acc;
    }
    return t->g_lit;
  }
  return t->node_lit;
}

inline std::vector<uint32_t> synth_downsweep(AuxAigBuilder& b, const LcuNode* tree,
                                             uint32_t cin) {
  auto walk = [&](auto& self, const LcuNode* t, uint32_t c_in) -> std::vector<uint32_t> {
    if (t->is_leaf) {
      if (t->p_facs.empty()) return {};
      std::vector<uint32_t> ordered = t->p_facs;
      std::sort(ordered.begin(), ordered.end(), [&](uint32_t a, uint32_t c) {
        const uint32_t sa = b.pi_supp_sz(a);
        const uint32_t sc = b.pi_supp_sz(c);
        return (sa != sc) ? (sa < sc) : (a < c);
      });
      std::vector<uint32_t> bits;
      size_t start_idx = 0u;
      uint32_t c = c_in;
      if (t->g_lit == 0u && ordered.size() >= 2u) {
        uint32_t x0 = 0u, x1 = 0u;
        if (b.match_xor(ordered[1], x0, x1) &&
            ((ordered[0] >> 1) == (x0 >> 1) || (ordered[0] >> 1) == (x1 >> 1))) {
          c = (c_in == 0u) ? ordered[0] : b.mk_and(ordered[0], c_in);
          start_idx = 1u;
        }
      }
      for (size_t idx = start_idx; idx < ordered.size(); ++idx) {
        const uint32_t p = ordered[idx];
        bits.push_back(b.mk_xor(p, c));
        if (idx + 1u < ordered.size()) c = b.mk_and(p, c);
      }
      return bits;
    }

    std::vector<uint32_t> bits = self(self, t->g_lo.get(), c_in);
    const uint32_t glo_g = eval_g(b, t->g_lo.get());
    const uint32_t plo = eval_p(b, t->g_lo.get());
    uint32_t c_mid = b.mk_or(glo_g, b.mk_and(plo, c_in));

    std::unordered_map<uint32_t, uint32_t> ghi_ps;
    collect_tree_p_map(t->g_hi.get(), ghi_ps);
    std::vector<uint32_t> extra_ps;
    for (uint32_t p : t->p_facs) {
      if (ghi_ps.count(p >> 1) == 0u) extra_ps.push_back(p);
    }
    if (!extra_ps.empty()) {
      std::sort(extra_ps.begin(), extra_ps.end(), [&](uint32_t a, uint32_t c) {
        const uint32_t sa = b.pi_supp_sz(a);
        const uint32_t sc = b.pi_supp_sz(c);
        return (sa != sc) ? (sa < sc) : (a < c);
      });
      if (t->g_hi->is_leaf && t->g_hi->p_facs.empty()) {
        for (size_t idx = 0u; idx < extra_ps.size(); ++idx) {
          bits.push_back(b.mk_xor(extra_ps[idx], c_mid));
          if (idx + 1u < extra_ps.size()) c_mid = b.mk_and(extra_ps[idx], c_mid);
        }
        return bits;
      }
      for (uint32_t p : extra_ps) {
        bits.push_back(b.mk_xor(p, c_mid));
        c_mid = b.mk_and(p, c_mid);
      }
    }
    std::vector<uint32_t> hi_bits = self(self, t->g_hi.get(), c_mid);
    bits.insert(bits.end(), hi_bits.begin(), hi_bits.end());
    return bits;
  };
  return walk(walk, tree, cin);
}

inline void run_sim256(const AuxAigBuilder& b, std::vector<Sim256>& out_vals) {
  out_vals.assign(b.nv, Sim256{});
  uint64_t rng = 0x123456789ABCDEF0ULL;
  for (uint32_t i = 1u; i <= b.n_in; ++i) {
    for (int w = 0; w < 4; ++w) {
      uint64_t r = detail::splitmix64_art(rng);
      if (w == 0) r = (r & ~3ULL) | 2ULL;  // pat 0 = 0, pat 1 = 1
      out_vals[i].w[w] = r;
    }
  }
  for (uint32_t nd = b.n_in + 1u; nd < b.nv; ++nd) {
    const auto [l0, l1] = b.ands[nd - (b.n_in + 1u)];
    const Sim256 v0 = (l0 & 1u) ? out_vals[l0 >> 1].inverted() : out_vals[l0 >> 1];
    const Sim256 v1 = (l1 & 1u) ? out_vals[l1 >> 1].inverted() : out_vals[l1 >> 1];
    out_vals[nd] = v0 & v1;
  }
}

inline Sim256 eval_sim256(const std::vector<Sim256>& vals, uint32_t lit) {
  const Sim256& v = vals[lit >> 1];
  return (lit & 1u) ? v.inverted() : v;
}

inline std::vector<uint32_t> collect_side_coi(const AuxAigBuilder& b,
                                              const uint32_t* outs_begin,
                                              uint32_t count) {
  std::vector<uint8_t> vis(b.nv0, 0u);
  std::vector<uint32_t> stk;
  for (uint32_t j = 0u; j < count; ++j) {
    const uint32_t nd = outs_begin[j] >> 1;
    if (nd > 0u && nd < b.nv0 && !vis[nd]) {
      vis[nd] = 1u;
      stk.push_back(nd);
    }
  }
  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    if (nd > b.n_in) {
      const auto [l0, l1] = b.ands[nd - (b.n_in + 1u)];
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > 0u && ch < b.nv0 && !vis[ch]) {
          vis[ch] = 1u;
          stk.push_back(ch);
        }
      }
    }
  }
  std::vector<uint32_t> nodes;
  for (uint32_t nd = 1u; nd < b.nv0; ++nd) {
    if (vis[nd]) nodes.push_back(nd);
  }
  return nodes;
}

inline uint32_t synth_missing_prefix_bit(AuxAigBuilder& b,
                                         const std::vector<Sim256>& vals,
                                         const std::vector<uint32_t>& side_coi,
                                         const Sim256& tgt) {
  std::unordered_map<Sim256, uint32_t, Sim256Hash> lmap;
  struct XorRec { uint32_t a, b; uint8_t pol; };
  std::unordered_map<Sim256, XorRec, Sim256Hash> xmap;
  lmap.reserve(side_coi.size() * 2u + 8u);
  xmap.reserve(side_coi.size() * 2u + 8u);
  for (uint32_t nd : side_coi) {
    const uint32_t lit = 2u * nd;
    const Sim256& v = vals[nd];
    lmap.emplace(v, lit);
    lmap.emplace(v.inverted(), lit ^ 1u);
    if (nd > b.n_in) {
      const auto [a0, a1] = b.ands[nd - (b.n_in + 1u)];
      const Sim256 xv = eval_sim256(vals, a0) ^ eval_sim256(vals, a1);
      xmap.emplace(xv, XorRec{a0, a1, 0u});
      xmap.emplace(xv.inverted(), XorRec{a0, a1, 1u});
    }
  }
  if (auto it = lmap.find(tgt); it != lmap.end()) return it->second;
  if (auto it = xmap.find(tgt); it != xmap.end()) {
    return b.mk_xor(it->second.a, it->second.b) ^ it->second.pol;
  }

  // Recover pruned LSB partial products (`x_0 & z_0` etc.) from low-support nodes in COI.
  std::vector<uint32_t> low_nodes;
  for (uint32_t nd : side_coi) {
    if (b.pi_supp_sz(2u * nd) <= 4u) low_nodes.push_back(nd);
  }
  const Sim256 inv_tgt = tgt.inverted();
  for (size_t i = 0u; i < low_nodes.size(); ++i) {
    for (uint32_t l1 : {2u * low_nodes[i], 2u * low_nodes[i] + 1u}) {
      const Sim256 v1 = eval_sim256(vals, l1);
      for (size_t j = i; j < low_nodes.size(); ++j) {
        for (uint32_t l2 : {2u * low_nodes[j], 2u * low_nodes[j] + 1u}) {
          const Sim256 v2 = eval_sim256(vals, l2);
          const Sim256 av = v1 & v2;
          if (av == tgt) return b.mk_and(l1, l2);
          if (av == inv_tgt) return b.mk_and(l1, l2) ^ 1u;
          const Sim256 xv = v1 ^ v2;
          if (xv == tgt) return b.mk_xor(l1, l2);
          if (xv == inv_tgt) return b.mk_xor(l1, l2) ^ 1u;
        }
      }
    }
  }
  return kCecNone;
}

inline bool extract_side_lcu_bits(const arisca::RawAig& base_raw,
                                  uint32_t root_y0,
                                  AuxAigBuilder& out_builder,
                                  std::vector<uint32_t>& out_bits) {
  AuxAigBuilder probe(base_raw);
  uint32_t c0 = 0u, c1 = 0u;
  if (!probe.match_xor(root_y0, c0, c1)) return false;
  uint32_t best_cand = kCecNone;
  size_t best_len = 0u;
  const uint32_t cands[4] = {c0, c0 ^ 1u, c1, c1 ^ 1u};
  for (uint32_t cand : cands) {
    uint32_t d0 = 0u, d1 = 0u;
    if (!probe.match_or(cand, d0, d1)) continue;
    AuxAigBuilder try_b(base_raw);
    auto tree = parse_lcu(try_b, cand, {});
    std::vector<uint32_t> bits = synth_downsweep(try_b, tree.get(), 0u);
    if (best_cand == kCecNone || bits.size() > best_len) {
      best_cand = cand;
      best_len = bits.size();
    }
  }
  if (best_cand == kCecNone || best_len == 0u) return false;
  auto tree = parse_lcu(out_builder, best_cand, {});
  out_bits = synth_downsweep(out_builder, tree.get(), 0u);
  return !out_bits.empty();
}

}  // namespace upper_detail

// Reconstruct the DCE'd lower-half carries/sums `[R_L, R_R]` from a `base_raw`
// miter AIG (`base_raw.outs` = `Y_L[0..w_hi-1] ++ Y_R[0..w_hi-1]`) cleanly,
// returning `false` if the `$lcu` structure cannot be reconstructed or `w_lo + w_hi`
// exceeds `kCecMaxArtWidth`.
inline bool reconstruct_upper_lower_half(const arisca::RawAig& base_raw,
                                         uint32_t w_hi,
                                         arisca::RawAig& out_aug_raw,
                                         uint32_t& out_w_lo,
                                         std::vector<uint32_t>& out_aux_gates,
                                         std::vector<uint32_t>& out_aux_olits) {
  if (w_hi == 0u || w_hi > kCecMaxArtWidth || base_raw.outs.size() != 2u * w_hi) {
    return false;
  }
  upper_detail::AuxAigBuilder builder(base_raw);
  std::vector<uint32_t> r_l, r_r;
  if (!upper_detail::extract_side_lcu_bits(base_raw, base_raw.outs[0], builder, r_l) ||
      !upper_detail::extract_side_lcu_bits(base_raw, base_raw.outs[w_hi], builder, r_r)) {
    return false;
  }

  std::vector<upper_detail::Sim256> vals;
  upper_detail::run_sim256(builder, vals);

  size_t k_agree = 0u;
  while (k_agree < r_l.size() && k_agree < r_r.size()) {
    const uint32_t la = r_l[r_l.size() - 1u - k_agree];
    const uint32_t lb = r_r[r_r.size() - 1u - k_agree];
    if (upper_detail::eval_sim256(vals, la) != upper_detail::eval_sim256(vals, lb)) {
      break;
    }
    ++k_agree;
  }
  if (k_agree == 0u || k_agree > w_hi) return false;

  std::vector<uint32_t> full_l, full_r;
  const size_t rem = w_hi - k_agree;
  if (rem == 0u) {
    full_l.assign(r_l.end() - static_cast<ptrdiff_t>(w_hi), r_l.end());
    full_r.assign(r_r.end() - static_cast<ptrdiff_t>(w_hi), r_r.end());
  } else if (r_l.size() < w_hi && r_r.size() >= w_hi) {
    const size_t off_r = r_r.size() - w_hi;
    const auto coi_l = upper_detail::collect_side_coi(builder, &base_raw.outs[0], w_hi);
    for (size_t j = 0u; j < rem; ++j) {
      const upper_detail::Sim256 tgt = upper_detail::eval_sim256(vals, r_r[off_r + j]);
      const uint32_t lit = upper_detail::synth_missing_prefix_bit(builder, vals, coi_l, tgt);
      if (lit == kCecNone) return false;
      full_l.push_back(lit);
    }
    full_l.insert(full_l.end(), r_l.end() - static_cast<ptrdiff_t>(k_agree), r_l.end());
    full_r.assign(r_r.begin() + static_cast<ptrdiff_t>(off_r), r_r.end());
  } else if (r_r.size() < w_hi && r_l.size() >= w_hi) {
    const size_t off_l = r_l.size() - w_hi;
    const auto coi_r = upper_detail::collect_side_coi(builder, &base_raw.outs[w_hi], w_hi);
    for (size_t j = 0u; j < rem; ++j) {
      const upper_detail::Sim256 tgt = upper_detail::eval_sim256(vals, r_l[off_l + j]);
      const uint32_t lit = upper_detail::synth_missing_prefix_bit(builder, vals, coi_r, tgt);
      if (lit == kCecNone) return false;
      full_r.push_back(lit);
    }
    full_l.assign(r_l.begin() + static_cast<ptrdiff_t>(off_l), r_l.end());
    full_r.insert(full_r.end(), r_r.end() - static_cast<ptrdiff_t>(k_agree), r_r.end());
  } else {
    // Symmetric shorter-suffix case (`rem > 0`, e.g., constant-free 1..rem LSB cut).
    out_w_lo = static_cast<uint32_t>(k_agree);
    full_l.assign(r_l.end() - static_cast<ptrdiff_t>(k_agree), r_l.end());
    full_r.assign(r_r.end() - static_cast<ptrdiff_t>(k_agree), r_r.end());
  }

  out_w_lo = static_cast<uint32_t>(full_l.size());
  if (out_w_lo == 0u || out_w_lo > kCecMaxArtWidth ||
      out_w_lo + w_hi > kCecMaxArtWidth || full_r.size() != out_w_lo) {
    return false;
  }

  out_aux_gates.clear();
  const size_t base_ands = base_raw.ands.size();
  out_aux_gates.reserve((builder.ands.size() - base_ands) * 2u);
  for (size_t k = base_ands; k < builder.ands.size(); ++k) {
    out_aux_gates.push_back(builder.ands[k].rhs0);
    out_aux_gates.push_back(builder.ands[k].rhs1);
  }

  out_aux_olits.clear();
  out_aux_olits.reserve(2u * out_w_lo);
  out_aux_olits.insert(out_aux_olits.end(), full_l.begin(), full_l.end());
  out_aux_olits.insert(out_aux_olits.end(), full_r.begin(), full_r.end());

  out_aug_raw = arisca::RawAig{};
  out_aug_raw.n_in = base_raw.n_in;
  out_aug_raw.ands = builder.ands;
  out_aug_raw.outs.reserve(2u * (out_w_lo + w_hi));
  out_aug_raw.outs.insert(out_aug_raw.outs.end(), full_l.begin(), full_l.end());
  out_aug_raw.outs.insert(out_aug_raw.outs.end(), base_raw.outs.begin(),
                          base_raw.outs.begin() + static_cast<ptrdiff_t>(w_hi));
  out_aug_raw.outs.insert(out_aug_raw.outs.end(), full_r.begin(), full_r.end());
  out_aug_raw.outs.insert(out_aug_raw.outs.end(),
                          base_raw.outs.begin() + static_cast<ptrdiff_t>(w_hi),
                          base_raw.outs.end());
  return true;
}

namespace upper_detail {

inline void collect_frozen_and_pre_merges(
    const CecProb& prob,
    const detail::PreArtSwept& swept,
    const detail::AigView& wview,
    const std::vector<uint32_t>& targets,
    const std::vector<uint32_t>& others,
    const std::vector<uint32_t>& cut_nodes_w,
    const std::vector<uint32_t>& cone_w,
    const std::vector<UnknownOrigPair>& extra_merges,
    std::vector<uint32_t>& out_frozen,
    std::vector<UnknownOrigPair>& out_pre_merges) {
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

  out_frozen.clear();
  out_frozen.reserve(cone_w.size() + 2u * targets.size());
  while (!stk.empty()) {
    const uint32_t g = stk.back();
    stk.pop_back();
    const uint32_t nd_w = swept.pre_subst[g] >> 1;
    if (nd_w <= prob.n_pi || (nd_w < in_cut_w.size() && in_cut_w[nd_w])) continue;
    out_frozen.push_back(g);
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
      out_frozen.push_back(t);
    }
  }
  for (uint32_t ol : others) {
    const uint32_t g = ol >> 1;
    const uint32_t nd_w = swept.pre_subst[g] >> 1;
    if (g > prob.n_pi && (nd_w >= in_cut_w.size() || !in_cut_w[nd_w])) {
      out_frozen.push_back(g);
    }
  }
  std::sort(out_frozen.begin(), out_frozen.end());
  out_frozen.erase(std::unique(out_frozen.begin(), out_frozen.end()), out_frozen.end());

  std::vector<uint8_t> is_frozen(prob.orig_len(), 0u);
  for (uint32_t fg : out_frozen) is_frozen[fg] = 1u;
  out_pre_merges.clear();
  std::unordered_set<uint32_t> seen_pm;
  auto push_pm = [&](const UnknownOrigPair& pm) {
    if (pm.orig_gate > prob.n_pi && pm.orig_gate < prob.orig_len() &&
        (pm.orig_other_lit >> 1) < pm.orig_gate &&
        !is_frozen[pm.orig_gate] && seen_pm.insert(pm.orig_gate).second) {
      out_pre_merges.push_back(pm);
    }
  };
  for (const auto& pm : extra_merges) push_pm(pm);
  for (const auto& pm : swept.pre_merges) push_pm(pm);
}

inline bool try_upper_orient_and_verify(
    const CecProb& prob,
    const detail::PreArtSwept& swept,
    const std::vector<detail::PairFeature>& ordered_items,
    const ArtDetectConfig& cfg,
    const std::string& tag,
    std::vector<uint8_t>& used_target,
    std::vector<uint8_t>& po_covered,
    std::vector<UpperArtBundle>& accepted,
    const std::vector<UnknownOrigPair>& extra_merges) {
  const size_t w = ordered_items.size();
  if (w < cfg.min_bundle_width || w > kCecMaxArtWidth / 2u || w > cfg.max_bundle_width) {
    return false;
  }
  for (const auto& pf : ordered_items) {
    if (po_covered[pf.index]) return false;
  }

  const detail::AigView wview = detail::AigView::from_waig(swept.pre_waig);
  std::vector<std::pair<uint32_t, uint32_t>> pairs_in;
  std::vector<std::pair<uint32_t, uint32_t>> outer_pairs;
  std::vector<uint32_t> cov_idxs;
  pairs_in.reserve(w);
  outer_pairs.reserve(w);
  cov_idxs.reserve(w);
  for (const auto& pf : ordered_items) {
    pairs_in.emplace_back(pf.ol, pf.or_);
    outer_pairs.emplace_back(pf.outer_ol, pf.outer_or);
    cov_idxs.push_back(pf.index);
  }

  auto eval_pol_score = [&](int orient) -> size_t {
    size_t odd = 0u;
    for (size_t j = 0u; j < w; ++j) {
      const uint32_t lit = (orient == 0) ? pairs_in[j].first : pairs_in[j].second;
      if ((lit & 1u) != 0u) ++odd;
    }
    return (odd == 0u) ? 0u : (odd == w) ? 1u : (2u + std::min(odd, w - odd));
  };
  const int first_orient = (eval_pol_score(0) <= eval_pol_score(1)) ? 0 : 1;

  for (int oi = 0; oi < 2; ++oi) {
    const int orient = (oi == 0) ? first_orient : (1 - first_orient);
    std::vector<uint32_t> targets(w, 0u), others(w, 0u), lhs_w(w, 0u), rhs_w(w, 0u);
    std::vector<uint8_t> pols(w, 0u);
    uint32_t max_gate = 0u;
    bool dup = false;
    std::unordered_set<uint32_t> seen;
    for (size_t j = 0u; j < w; ++j) {
      const uint32_t tgt_lit = (orient == 0) ? pairs_in[j].first : pairs_in[j].second;
      const uint32_t oth_lit = (orient == 0) ? pairs_in[j].second : pairs_in[j].first;
      const uint32_t tgt_nd = tgt_lit >> 1;
      if (tgt_nd <= prob.n_pi || used_target[tgt_nd] || !seen.insert(tgt_nd).second) {
        dup = true;
        break;
      }
      const uint8_t p = static_cast<uint8_t>(tgt_lit & 1u);
      targets[j] = tgt_nd;
      pols[j] = p;
      others[j] = oth_lit ^ p;
      lhs_w[j] = swept.map_orig_lit(tgt_nd << 1);
      rhs_w[j] = swept.map_orig_lit(others[j]);
      max_gate = std::max(max_gate, std::max(tgt_nd, others[j] >> 1));
    }
    if (dup) continue;

    std::vector<uint32_t> cut_w, cone_w;
    detail::extract_aig_cut_and_cone(wview, lhs_w, rhs_w, cut_w, cone_w);
    if (cone_w.empty() || cut_w.size() <= 2u) return false;

    arisca::RawAig base_raw;
    if (!detail::build_arisca_raw_aig(wview, lhs_w, rhs_w, cut_w, cone_w, base_raw)) {
      continue;
    }
    arisca::RawAig aug_raw;
    uint32_t w_lo = 0u;
    std::vector<uint32_t> aux_gates, aux_olits;
    if (!reconstruct_upper_lower_half(base_raw, static_cast<uint32_t>(w),
                                      aug_raw, w_lo, aux_gates, aux_olits)) {
      continue;
    }

    const uint64_t wall_ms = cfg.deadline_explicit
                                 ? cfg.arisca_deadline_ms
                                 : std::max<uint64_t>(detail::effective_arisca_deadline_ms(cfg),
                                                      5000ULL);
    if (!detail::verify_raw_with_arisca(aug_raw, wall_ms, cfg.arisca_max_terms,
                                        cfg.arisca_max_steps)) {
      if (cfg.verbose) {
        std::fprintf(stderr,
                     "[art-aux] FAIL tag=%s orient=%d w_lo=%u w_hi=%zu cut=%zu cone=%zu aux=%zu\n",
                     tag.c_str(), orient, w_lo, w, cut_w.size(), cone_w.size(),
                     aux_gates.size() / 2u);
      }
      continue;
    }

    UpperArtBundle ub;
    ub.w_lo = w_lo;
    ub.aux_gates = std::move(aux_gates);
    ub.aux_olits = std::move(aux_olits);
    collect_frozen_and_pre_merges(prob, swept, wview, targets, others, cut_w, cone_w,
                                  extra_merges, ub.base.frozen_orig_gates,
                                  ub.base.pre_art_merges);
    if (cfg.enable_re_strash) {
      ub.base.re_strash_gates = detail::collect_re_strash_gates(
          prob, targets, outer_pairs, 0u, orient, max_gate);
    }
    for (uint32_t t : targets) used_target[t] = 1u;
    for (uint32_t idx : cov_idxs) po_covered[idx] = 1u;
    ub.base.orig_targets = std::move(targets);
    ub.base.orig_other_lits = std::move(others);
    ub.base.target_pol = std::move(pols);
    ub.base.max_orig_gate = max_gate;
    ub.base.covered_out_indices = std::move(cov_idxs);
    ub.base.tag = tag;
    ub.base.verified_raw = std::move(base_raw);
    ub.base.has_verified_raw = true;
    if (cfg.verbose) {
      std::fprintf(stderr,
                   "[art-aux] OK tag=%s orient=%d w_lo=%u w_hi=%zu cut=%zu cone=%zu aux=%zu\n",
                   tag.c_str(), orient, ub.w_lo, w, cut_w.size(), cone_w.size(),
                   ub.aux_gates.size() / 2u);
    }
    accepted.push_back(std::move(ub));
    return true;
  }
  return false;
}

}  // namespace upper_detail

// Detect and ARiSCA-verify upper-half multiplier bundles requiring auxiliary
// lower-half LCU/CSA reconstruction (`OP_EQUIV_ART_CUT_AUX`, tag = 8).
inline std::vector<UpperArtBundle> detect_upper_art_bundles(
    const CecProb& prob,
    const std::vector<uint32_t>& unresolved_pos,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg,
    const std::vector<uint64_t>* orig_sim = nullptr,
    uint32_t sim_words = 0u) {
  if (unresolved_pos.empty() || !cfg.spec_path.empty()) return {};

  const detail::OrigStats stats(prob);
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

  std::vector<detail::PairFeature> unres_feats;
  unres_feats.reserve(unresolved_pos.size());
  for (uint32_t idx : unresolved_pos) {
    if (fast_resolved[idx]) continue;
    const auto [el, er] = eff_pairs[idx];
    const uint32_t wl = swept.map_orig_lit(el);
    const uint32_t wr = swept.map_orig_lit(er);
    if (wl == wr) continue;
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
  std::vector<UpperArtBundle> accepted;

  auto clusters = detail::cluster_by_support(unres_feats);
  for (auto& cl : clusters) {
    if (cl.size() < cfg.min_bundle_width || cl.size() > kCecMaxArtWidth / 2u) continue;
    std::sort(cl.begin(), cl.end(), [](const detail::PairFeature& a,
                                       const detail::PairFeature& b) {
      return a.index < b.index;
    });
    if (upper_detail::try_upper_orient_and_verify(prob, swept, cl, cfg, "upper_asc",
                                                  used_target, po_covered, accepted,
                                                  force_merges)) {
      continue;
    }
    std::vector<detail::PairFeature> rev = cl;
    std::reverse(rev.begin(), rev.end());
    upper_detail::try_upper_orient_and_verify(prob, swept, rev, cfg, "upper_desc",
                                              used_target, po_covered, accepted,
                                              force_merges);
  }
  return accepted;
}

// Extract and verify `ArtCutAuxHint` in Pass 2's working AIG (`waig`) right after
// `OP_STRASH` reaches `max_orig_gate + 1`.
inline bool build_pass2_art_cut_aux_hint(
    const WorkingAig& waig,
    const std::vector<uint32_t>& subst,
    const UpperArtBundle& bundle,
    const ArtDetectConfig& cfg,
    ArtCutAuxHint& out_hint) {
  const size_t w_hi = bundle.base.orig_targets.size();
  if (w_hi == 0u || w_hi > kCecMaxArtWidth) return false;
  out_hint.lhs.resize(w_hi);
  out_hint.rhs.resize(w_hi);
  out_hint.orig_targets = bundle.base.orig_targets;
  for (size_t j = 0u; j < w_hi; ++j) {
    const uint32_t tgt = bundle.base.orig_targets[j];
    const uint32_t oth = bundle.base.orig_other_lits[j];
    out_hint.lhs[j] = subst[tgt];
    out_hint.rhs[j] = subst[oth >> 1] ^ (oth & 1u);
  }
  const detail::AigView waig_view = detail::AigView::from_waig(waig);
  detail::extract_aig_cut_and_cone(
      waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone);
  arisca::RawAig p2_base_raw;
  if (!detail::build_arisca_raw_aig(
          waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone,
          p2_base_raw)) {
    return false;
  }
  if (bundle.base.has_verified_raw &&
      detail::raw_aig_equal(p2_base_raw, bundle.base.verified_raw)) {
    out_hint.w_lo = bundle.w_lo;
    out_hint.aux_gates = bundle.aux_gates;
    out_hint.aux_olits = bundle.aux_olits;
    if (cfg.verbose) {
      std::fprintf(stderr,
                   "[art-aux] pass2 reuse tag=%s w_lo=%u w_hi=%zu cut=%zu cone=%zu aux=%zu\n",
                   bundle.base.tag.c_str(), out_hint.w_lo, w_hi, out_hint.cut_nodes.size(),
                   out_hint.cone.size(), out_hint.aux_gates.size() / 2u);
    }
    return true;
  }
  arisca::RawAig aug_raw;
  if (!reconstruct_upper_lower_half(p2_base_raw, static_cast<uint32_t>(w_hi), aug_raw,
                                    out_hint.w_lo, out_hint.aux_gates, out_hint.aux_olits)) {
    return false;
  }
  const uint64_t p2_ms =
      cfg.deadline_explicit
          ? cfg.arisca_deadline_ms
          : std::max<uint64_t>(detail::effective_arisca_deadline_ms(cfg), 10000ULL);
  return detail::verify_raw_with_arisca(aug_raw, p2_ms, cfg.arisca_max_terms,
                                        cfg.arisca_max_steps);
}

}  // namespace cec_tools
