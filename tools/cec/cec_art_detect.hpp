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


#include "cec_art_pre.hpp"

#include <memory>

namespace cec_tools {
namespace detail {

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

inline std::vector<uint32_t> collect_re_strash_gates(
    const CecProb& prob,
    const std::vector<uint32_t>& targets,
    const std::vector<std::pair<uint32_t, uint32_t>>& outer_pairs,
    size_t lsb_trim,
    int orient,
    uint32_t max_orig_gate) {
  const uint32_t orig_len = prob.orig_len();
  if (orig_len <= prob.n_pi + 1u || max_orig_gate <= prob.n_pi) return {};
  const uint32_t limit = std::min(max_orig_gate, orig_len - 1u);
  std::vector<uint8_t> is_target(orig_len, 0u);
  for (uint32_t t : targets) {
    if (t > prob.n_pi && t < orig_len) is_target[t] = 1u;
  }
  std::vector<uint8_t> in_outer(orig_len, 0u);
  std::vector<uint32_t> stk;
  for (size_t j = 0u; j < targets.size(); ++j) {
    const auto [oa, ob] = outer_pairs[lsb_trim + j];
    const uint32_t out_nd = ((orient == 0) ? oa : ob) >> 1;
    if (out_nd > prob.n_pi && out_nd < orig_len &&
        !is_target[out_nd] && !in_outer[out_nd]) {
      in_outer[out_nd] = 1u;
      stk.push_back(out_nd);
    }
  }
  while (!stk.empty()) {
    const uint32_t nd = stk.back();
    stk.pop_back();
    const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
    for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
      if (ch > prob.n_pi && ch < orig_len && !is_target[ch] && !in_outer[ch]) {
        in_outer[ch] = 1u;
        stk.push_back(ch);
      }
    }
  }
  std::vector<uint8_t> dep(limit + 1u, 0u);
  for (uint32_t t : targets) {
    if (t > prob.n_pi && t <= limit) dep[t] = 1u;
  }
  std::vector<uint32_t> gates;
  for (uint32_t g = prob.n_pi + 1u; g <= limit; ++g) {
    if (!in_outer[g]) continue;
    const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
    if (dep[l0 >> 1] || dep[l1 >> 1]) {
      dep[g] = 1u;
      gates.push_back(g);
    }
  }
  return gates;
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
    const std::vector<UnknownOrigPair>& extra_merges = {},
    bool* out_promo_failed = nullptr) {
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
    std::vector<uint32_t> targets, others, lhs_w, rhs_w, cut_w, cone_w, re_strash_gates;
    std::vector<uint8_t> pols;
    uint32_t max_gate = 0u;
    arisca::RawAig raw;
    bool has_raw = false;
    bool promoted = false;
  };

  size_t orig_pi_coi_cnt = 0u;
  bool has_coi_merge = false;
  size_t pi_coi_merge_cnt = 0u;
  std::vector<uint8_t> in_b_coi;
  if (!swept.pre_merges.empty()) {
    std::vector<uint32_t> b_roots;
    b_roots.reserve(2u * w);
    for (size_t j = 0u; j < w; ++j) {
      b_roots.push_back(pairs_in[lsb_trim + j].first);
      b_roots.push_back(pairs_in[lsb_trim + j].second);
    }
    mark_reachable(AigView::from_prob(prob), b_roots, in_b_coi);
    for (uint32_t pi = 1u; pi <= prob.n_pi && pi < in_b_coi.size(); ++pi) {
      if (in_b_coi[pi]) ++orig_pi_coi_cnt;
    }
    for (const auto& pm : swept.pre_merges) {
      if (pm.orig_gate < in_b_coi.size() && in_b_coi[pm.orig_gate]) {
        has_coi_merge = true;
        const uint32_t oth_nd = pm.orig_other_lit >> 1;
        if (oth_nd >= 1u && oth_nd <= prob.n_pi) {
          ++pi_coi_merge_cnt;
        }
      }
    }
  }
  const bool has_pi_coi_merge = (pi_coi_merge_cnt >= 4u);

  std::unique_ptr<PreArtSwept> clean_swept_ptr;
  auto get_clean_swept = [&]() -> const PreArtSwept& {
    if (!clean_swept_ptr) {
      std::vector<uint32_t> c_roots;
      c_roots.reserve((has_distinct_outer ? 4u : 2u) * w + extra_merges.size() * 2u);
      for (size_t j = 0u; j < w; ++j) {
        c_roots.push_back(pairs_in[lsb_trim + j].first);
        c_roots.push_back(pairs_in[lsb_trim + j].second);
      }
      if (has_distinct_outer) {
        for (size_t j = 0u; j < w; ++j) {
          c_roots.push_back(outer_pairs[lsb_trim + j].first);
          c_roots.push_back(outer_pairs[lsb_trim + j].second);
        }
      }
      for (const auto& fm : extra_merges) {
        c_roots.push_back(fm.orig_gate << 1);
        c_roots.push_back(fm.orig_other_lit);
      }
      clean_swept_ptr = std::make_unique<PreArtSwept>(
          prob, c_roots, std::vector<UnknownOrigPair>{}, cfg, nullptr, 0u, extra_merges, false);
    }
    return *clean_swept_ptr;
  };

  auto pack_only = [&](const PreArtSwept& cur_swept,
                       const std::vector<std::pair<uint32_t, uint32_t>>& sp,
                       int orient, OrientPack& pk, bool& out_trivial) -> bool {
    out_trivial = false;
    pk.targets.assign(w, 0u);
    pk.others.assign(w, 0u);
    pk.pols.assign(w, 0u);
    pk.lhs_w.assign(w, 0u);
    pk.rhs_w.assign(w, 0u);
    pk.max_gate = 0u;
    pk.has_raw = false;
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
      pk.lhs_w[j] = cur_swept.map_orig_lit(tgt_nd << 1);
      pk.rhs_w[j] = cur_swept.map_orig_lit(pk.others[j]);
      pk.max_gate = std::max(pk.max_gate, std::max(tgt_nd, pk.others[j] >> 1));
    }
    const AigView cur_wview = AigView::from_waig(cur_swept.pre_waig);
    extract_aig_cut_and_cone(cur_wview, pk.lhs_w, pk.rhs_w, pk.cut_w, pk.cone_w);
    if (pk.cone_w.empty() || pk.cut_w.size() <= 2u) {
      out_trivial = true;
      if (cfg.verbose) {
        std::fprintf(stderr, "[art] skip trivial tag=%s orient=%d w=%zu cut=%zu cone=%zu\n",
                     tag.c_str(), orient, w, pk.cut_w.size(), pk.cone_w.size());
      }
      return false;
    }
    return true;
  };

  auto verify_packed = [&](const PreArtSwept& cur_swept, int orient, uint64_t wall_ms,
                           size_t max_terms, const char* phase, OrientPack& pk) -> bool {
    const AigView cur_wview = AigView::from_waig(cur_swept.pre_waig);
    const bool ok = verify_with_arisca(
        cur_wview, pk.lhs_w, pk.rhs_w, pk.cut_w, pk.cone_w, cfg, wall_ms, max_terms, &pk.raw);
    pk.has_raw = ok;
    if (cfg.verbose) {
      std::fprintf(stderr, "[art] %s tag=%s orient=%d w=%zu cut=%zu cone=%zu -> %s\n",
                   phase, tag.c_str(), orient, w, pk.cut_w.size(), pk.cone_w.size(),
                   ok ? "OK" : "FAIL");
    }
    return ok;
  };

  auto is_sym_swapped = [](const OrientPack& a, const OrientPack& b) -> bool {
    if (a.cut_w != b.cut_w || a.cone_w != b.cone_w ||
        a.lhs_w.size() != b.rhs_w.size() || a.rhs_w.size() != b.lhs_w.size()) {
      return false;
    }
    for (size_t j = 0u; j < a.lhs_w.size(); ++j) {
      const bool eq0 = (a.lhs_w[j] == b.rhs_w[j] && a.rhs_w[j] == b.lhs_w[j]);
      const bool eq1 =
          (a.lhs_w[j] == (b.rhs_w[j] ^ 1u) && a.rhs_w[j] == (b.lhs_w[j] ^ 1u));
      if (!eq0 && !eq1) return false;
    }
    return true;
  };

  OrientPack prev_swept_pk;
  bool prev_swept_ran = false;
  bool prev_swept_ok = false;
  OrientPack prev_clean_pk;
  bool prev_clean_ran = false;
  bool prev_clean_ok = false;

  for (int oi = 0; oi < 2; ++oi) {
    const int orient = orient_order[oi];
    OrientPack pk;
    bool trivial = false;
    if (!pack_only(swept, pairs_in, orient, pk, trivial)) {
      if (trivial) return false;
      continue;
    }
    const size_t max_po_cut = (w <= 24u) ? (4u * w + 8u) : (3u * w + 4u);
    auto po_cut_skip = [&](const OrientPack& p) -> bool {
      if (tag.rfind("po_", 0) == 0 && p.cut_w.size() > max_po_cut) {
        return true;
      }
      if (tag.rfind("po_raw", 0) == 0 && p.cut_w.size() > 2u * w + w / 2u + 8u) {
        return true;
      }
      if (tag.rfind("internal", 0) == 0 && p.cut_w.size() > 4u * w) {
        return true;
      }
      return false;
    };
    uint64_t verify_ms = effective_arisca_deadline_ms(cfg);
    if (!cfg.deadline_explicit &&
        (tag.rfind("internal", 0) == 0 || (w >= 64u && pk.cut_w.size() <= 64u))) {
      verify_ms = std::max<uint64_t>(verify_ms,
                                     (tag.rfind("internal", 0) == 0) ? 8500ULL : 6500ULL);
    }
    const PreArtSwept* active_swept = &swept;
    bool ok = false;
    auto try_verify_swept = [&]() -> bool {
      if (po_cut_skip(pk) ||
          (oi == 1 && prev_swept_ran && !prev_swept_ok && is_sym_swapped(pk, prev_swept_pk))) {
        return false;
      }
      const bool res = verify_packed(swept, orient, verify_ms,
                                     cfg.arisca_max_terms, "verify", pk);
      if (oi == 0) {
        prev_swept_pk = pk;
        prev_swept_ran = true;
        prev_swept_ok = res;
      }
      return res;
    };
    auto try_verify_clean = [&](bool& out_c_triv) -> bool {
      out_c_triv = false;
      const PreArtSwept& cswept = get_clean_swept();
      OrientPack cpk;
      if (!pack_only(cswept, pairs_in, orient, cpk, out_c_triv)) {
        return false;
      }
      if (po_cut_skip(cpk) ||
          (oi == 1 && prev_clean_ran && !prev_clean_ok && is_sym_swapped(cpk, prev_clean_pk))) {
        return false;
      }
      uint64_t clean_ms = verify_ms;
      if (!cfg.deadline_explicit && w >= 64u && cpk.cut_w.size() <= 64u) {
        clean_ms = std::max<uint64_t>(clean_ms, 6500ULL);
      }
      const bool res = verify_packed(cswept, orient, clean_ms,
                                     cfg.arisca_max_terms, "verify_clean", cpk);
      if (oi == 0) {
        prev_clean_pk = cpk;
        prev_clean_ran = true;
        prev_clean_ok = res;
      }
      if (res) {
        pk = std::move(cpk);
        active_swept = &cswept;
      }
      return res;
    };

    const bool strict_no_shrink = (has_coi_merge && pk.cut_w.size() >= orig_pi_coi_cnt);
    bool has_cone_merge = false;
    if (has_coi_merge && !strict_no_shrink &&
        pk.cut_w.size() + 4u >= orig_pi_coi_cnt &&
        orig_pi_coi_cnt <= std::max<size_t>(2u * w + 8u, max_po_cut)) {
      std::unordered_set<uint32_t> cone_set(pk.cone_w.begin(), pk.cone_w.end());
      for (const auto& pm : swept.pre_merges) {
        if (pm.orig_gate < in_b_coi.size() && in_b_coi[pm.orig_gate]) {
          const uint32_t mapped_nd = swept.pre_subst[pm.orig_gate] >> 1;
          if (cone_set.count(mapped_nd)) {
            has_cone_merge = true;
            break;
          }
        }
      }
    }
    const bool prefer_clean_slight_shrink =
        (has_coi_merge && !strict_no_shrink && !has_pi_coi_merge && has_cone_merge &&
         pk.cut_w.size() + 4u >= orig_pi_coi_cnt &&
         orig_pi_coi_cnt <= 2u * w + 8u);
    if (strict_no_shrink || prefer_clean_slight_shrink) {
      bool c_triv = false;
      ok = try_verify_clean(c_triv);
      if (c_triv) return false;
      if (!ok && (has_pi_coi_merge || !strict_no_shrink)) {
        ok = try_verify_swept();
      }
    } else {
      ok = try_verify_swept();
      if (!ok && has_coi_merge &&
          orig_pi_coi_cnt <= std::max<size_t>(2u * w + 8u, pk.cut_w.size() + 8u) &&
          orig_pi_coi_cnt <= ((tag.rfind("internal", 0) == 0) ? (4u * w) : max_po_cut)) {
        bool c_triv = false;
        ok = try_verify_clean(c_triv);
        if (c_triv) return false;
      }
    }
    if (!ok) continue;

    if (count_bad_outer(orient, pk.max_gate) > 0u) {
      if (cfg.enable_re_strash) {
        pk.re_strash_gates = collect_re_strash_gates(
            prob, pk.targets, outer_pairs, lsb_trim, orient, pk.max_gate);
        if (cfg.verbose) {
          std::fprintf(stderr, "[art] re_strash tag=%s orient=%d w=%zu gates=%zu\n",
                       tag.c_str(), orient, w, pk.re_strash_gates.size());
        }
      } else {
        const size_t ops0 = eval_pol_score(outer_pairs, 0), ops1 = eval_pol_score(outer_pairs, 1);
        int o_first = orient;
        if ((ops0 <= 3u) != (ops1 <= 3u)) o_first = (ops0 <= 3u) ? 0 : 1;
        else if (ops0 > 1u || ops1 > 1u) o_first = (ops0 < ops1) ? 0 : (ops1 < ops0) ? 1 : orient;
        const uint64_t promo_ms = effective_arisca_promo_ms(cfg);
        const size_t promo_terms = effective_arisca_promo_max_terms(cfg);
        bool promoted = false;
        OrientPack prev_opk;
        bool prev_o_ran = false;
        for (int ooi = 0; ooi < 2; ++ooi) {
          const int p_orient = (ooi == 0) ? o_first : (1 - o_first);
          OrientPack opk;
          bool o_triv = false;
          if (!pack_only(*active_swept, outer_pairs, p_orient, opk, o_triv)) {
            if (o_triv) break;
            continue;
          }
          if (ooi == 1 && prev_o_ran && is_sym_swapped(opk, prev_opk)) {
            break;
          }
          const bool o_ok = verify_packed(*active_swept, p_orient, promo_ms, promo_terms, "promote", opk);
          if (o_ok) {
            pk = std::move(opk);
            pk.promoted = true;
            promoted = true;
            break;
          }
          prev_opk = opk;
          prev_o_ran = true;
          const size_t p_first = (o_first == 0) ? ops0 : ops1;
          const size_t p_other = (o_first == 0) ? ops1 : ops0;
          if (p_other > 3u || (p_first <= 1u && p_other <= 1u)) break;
        }
        if (!promoted) {
          if (out_promo_failed != nullptr) *out_promo_failed = true;
          continue;
        }
      }
    }
    auto& targets = pk.targets;
    auto& others = pk.others;
    auto& pols = pk.pols;
    auto& cut_nodes_w = pk.cut_w;
    auto& cone_w = pk.cone_w;
    const uint32_t max_gate = pk.max_gate;
    const AigView act_wview = AigView::from_waig(active_swept->pre_waig);

    // Recover original core gates strictly downstream of `cut_nodes_w` for Pass 2 freezing.
    std::vector<uint8_t> in_cut_w(act_wview.len, 0u);
    for (uint32_t nd_w : cut_nodes_w) {
      if (nd_w < act_wview.len) in_cut_w[nd_w] = 1u;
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
      const uint32_t nd_w = active_swept->pre_subst[g] >> 1;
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
      const uint32_t nd_w = active_swept->pre_subst[t] >> 1;
      if (t > prob.n_pi && (nd_w >= in_cut_w.size() || !in_cut_w[nd_w])) {
        frozen.push_back(t);
      }
    }
    for (uint32_t ol : others) {
      const uint32_t g = ol >> 1;
      if (g > prob.n_pi) {
        const uint32_t nd_w = active_swept->pre_subst[g] >> 1;
        if (nd_w >= in_cut_w.size() || !in_cut_w[nd_w]) {
          frozen.push_back(g);
        }
      }
    }
    std::sort(frozen.begin(), frozen.end());
    frozen.erase(std::unique(frozen.begin(), frozen.end()), frozen.end());

    // Filter `active_swept->pre_merges` to gates inside this bundle's own COI
    // so one bundle's global swept merges never leak into another bundle.
    std::vector<uint8_t> in_bundle_coi;
    if (!active_swept->pre_merges.empty()) {
      std::vector<uint32_t> coi_roots;
      coi_roots.reserve(targets.size() + others.size());
      for (uint32_t t : targets) coi_roots.push_back(t << 1);
      for (uint32_t ol : others) coi_roots.push_back(ol);
      mark_reachable(AigView::from_prob(prob), coi_roots, in_bundle_coi);
    }

    out_cand.pre_art_merges.clear();
    std::unordered_set<uint32_t> seen_pm;
    auto push_pm = [&](const UnknownOrigPair& pm) {
      if (pm.orig_gate > prob.n_pi && pm.orig_gate < prob.orig_len() &&
          (pm.orig_other_lit >> 1) < pm.orig_gate &&
          seen_pm.insert(pm.orig_gate).second) {
        out_cand.pre_art_merges.push_back(pm);
      }
    };
    for (const auto& pm : extra_merges) push_pm(pm);
    for (const auto& pm : active_swept->pre_merges) {
      if (pm.orig_gate < in_bundle_coi.size() && in_bundle_coi[pm.orig_gate]) {
        push_pm(pm);
      }
    }

    out_cand.orig_targets = std::move(targets);
    out_cand.orig_other_lits = std::move(others);
    out_cand.target_pol = std::move(pols);
    out_cand.max_orig_gate = max_gate;
    out_cand.frozen_orig_gates = std::move(frozen);
    out_cand.re_strash_gates = std::move(pk.re_strash_gates);
    out_cand.covered_out_indices = covered_out_indices;
    out_cand.tag = tag;
    out_cand.verified_raw = std::move(pk.raw);
    out_cand.has_verified_raw = pk.has_raw;
    out_cand.was_promoted = pk.promoted;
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
    const std::vector<UnknownOrigPair>& extra_merges = {},
    bool* out_promo_failed = nullptr) {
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
                             outer_pairs, extra_merges, out_promo_failed)) {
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
    const std::vector<UnknownOrigPair>& extra_merges = {},
    bool* out_promo_failed = nullptr) {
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
    if (a.coi_invs != b.coi_invs) return a.coi_invs < b.coi_invs;
    if (a.depth_invs != b.depth_invs) return a.depth_invs < b.depth_invs;
    if (a.low_invs != b.low_invs) return a.low_invs < b.low_invs;
    if (a.lsb_subset != b.lsb_subset) return a.lsb_subset > b.lsb_subset;
    return a.pref < b.pref;
  });

  // Note: allow `depth_invs > 0` when `supp_invs == 0 && coi_invs == 0` because
  // parallel-prefix adders (`$lcu`) and `abc` balancing reduce depth on MSBs.
  const bool have_monotone =
      !cands.empty() && cands[0].supp_invs == 0u && cands[0].coi_invs == 0u;
  bool tried_non_mono = false;
  for (const auto& oc : cands) {
    // Never waste 2s ARiSCA budget on non-monotone permutations when width >= 8.
    const bool non_mono = (oc.supp_invs > 0u || oc.coi_invs > 0u);
    if (have_monotone && non_mono) break;
    if (!have_monotone && n >= 8u &&
        (oc.supp_invs > 0u || oc.coi_invs > cands[0].coi_invs + 4u)) {
      break;
    }
    if (!have_monotone && n >= 16u && tried_non_mono) {
      break;
    }
    tried_non_mono = non_mono;
    if (verify_ordered_bundle(prob, swept, oc.seq, cfg, oc.tag,
                              used_target, accepted, po_covered, record_po_indices,
                              extra_merges, out_promo_failed)) {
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
  bool promo_failed = false;
  if (contig.size() <= cfg.max_bundle_width &&
      run_scored_orders(prob, swept, contig, cfg, "po_contig",
                        used_target, accepted, &po_covered, true, is_multi_lsb,
                        extra_merges, &promo_failed)) {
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
                          used_target, accepted, &po_covered, true, dm, extra_merges,
                          &promo_failed)) {
      return true;
    }
  }

  // Variant 4: Uncompleted raw cluster (only if different from `contig`).
  bool raw_ok = false;
  if (contig.size() != cluster.size()) {
    bool dm = false;
    raw_ok = run_scored_orders(prob, swept, cluster, cfg, "po_raw",
                               used_target, accepted, &po_covered, true, dm, extra_merges,
                               &promo_failed);
  }
  if (!raw_ok && !cfg.enable_re_strash && promo_failed) {
    for (const auto& pf : contig) po_covered[pf.index] = 1u;
  }
  return raw_ok;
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

inline bool sim_match_pol(const CecProb& prob,
                          const std::vector<uint64_t>* orig_sim,
                          uint32_t sim_words,
                          uint32_t lit_a, uint32_t lit_b,
                          uint8_t& out_pol, bool allow_inv);

inline void detect_internal_bundles(
    const CecProb& prob,
    const OrigStats& stats,
    const PreArtSwept& swept,
    const std::vector<uint32_t>& remaining_pos,
    const std::vector<UnknownOrigPair>& unknown_pairs,
    const std::vector<UnknownOrigPair>& pass1_merges,
    const ArtDetectConfig& cfg,
    std::vector<uint8_t>& used_target,
    std::vector<ArtBundleCandidate>& accepted,
    const std::vector<std::pair<uint32_t, uint32_t>>& eff_pairs = {},
    const std::vector<UnknownOrigPair>& pass1_strashes = {},
    const std::vector<uint64_t>* orig_sim = nullptr,
    uint32_t sim_words = 0u) {
  if (remaining_pos.empty() || unknown_pairs.empty()) return;

  const uint32_t orig_len = prob.orig_len();
  const AigView pview = AigView::from_prob(prob);
  std::vector<uint32_t> rem_roots;
  std::vector<uint32_t> rem_a_roots;
  std::vector<uint32_t> rem_b_roots;
  std::vector<uint8_t> in_eff_root(orig_len, 0u);
  rem_roots.reserve(remaining_pos.size() * 2u);
  rem_a_roots.reserve(remaining_pos.size());
  rem_b_roots.reserve(remaining_pos.size());
  for (uint32_t idx : remaining_pos) {
    const auto [pl, pr] =
        (idx < eff_pairs.size()) ? eff_pairs[idx] : prob.outs[idx];
    rem_roots.push_back(prob.outs[idx].first);
    rem_roots.push_back(prob.outs[idx].second);
    rem_a_roots.push_back(pl);
    rem_b_roots.push_back(pr);
    if ((pl >> 1) > prob.n_pi && (pl >> 1) < orig_len) in_eff_root[pl >> 1] = 1u;
    if ((pr >> 1) > prob.n_pi && (pr >> 1) < orig_len) in_eff_root[pr >> 1] = 1u;
  }
  std::vector<uint8_t> in_rem_coi;
  std::vector<uint8_t> in_rem_a;
  std::vector<uint8_t> in_rem_b;
  mark_reachable(pview, rem_roots, in_rem_coi);
  mark_reachable(pview, rem_a_roots, in_rem_a);
  mark_reachable(pview, rem_b_roots, in_rem_b);

  std::vector<uint32_t> rem_fo(orig_len, 0u);
  std::vector<uint32_t> rem_sole_p(orig_len, 0u);
  for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
    if (!in_rem_coi[g]) continue;
    const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
    const uint32_t n0 = l0 >> 1;
    const uint32_t n1 = l1 >> 1;
    if (n0 > prob.n_pi) {
      ++rem_fo[n0];
      rem_sole_p[n0] = g;
    }
    if (n1 > prob.n_pi && n1 != n0) {
      ++rem_fo[n1];
      rem_sole_p[n1] = g;
    }
  }
  std::vector<uint8_t> is_pass1(orig_len, 0u);
  for (const auto& mp : pass1_merges) {
    if (mp.orig_gate > prob.n_pi && mp.orig_gate < orig_len) {
      is_pass1[mp.orig_gate] = 1u;
    }
  }
  auto is_xor_half_gate = [&](uint32_t g) -> bool {
    if (g <= prob.n_pi || g >= orig_len || rem_fo[g] != 1u) return false;
    uint32_t x = 0u, y = 0u, neg = 0u;
    return extract_xor_pair(pview, rem_sole_p[g] << 1, x, y, neg);
  };

  // (i) Group valid cross-side candidates per `orig_gate` (unwrapping XOR half-gates on `rhs`),
  //     and prefer an unused `rhs` node when multiple `sig_map` collisions exist (e.g. signed p[w-2]/p[w-1]).
  std::vector<uint32_t> cand_gates;
  std::unordered_map<uint32_t, std::vector<uint32_t>> cands_by_g;
  for (const auto& up : unknown_pairs) {
    if (up.orig_gate <= prob.n_pi || up.orig_gate >= orig_len) continue;
    if ((up.orig_other_lit >> 1) <= prob.n_pi) continue;
    uint32_t g_nd = up.orig_gate;
    uint32_t or_lit = up.orig_other_lit;
    if (is_xor_half_gate(g_nd)) {
      const uint32_t p_xor = rem_sole_p[g_nd];
      uint8_t ppol = 0u;
      if (p_xor > prob.n_pi && p_xor < orig_len && !is_xor_half_gate(p_xor) &&
          sim_match_pol(prob, orig_sim, sim_words, p_xor << 1, or_lit, ppol, true)) {
        g_nd = p_xor;
        or_lit ^= ppol;
      } else {
        continue;
      }
    }
    if (!in_rem_coi[g_nd] || used_target[g_nd]) continue;
    const uint32_t oth_nd = or_lit >> 1;
    if (is_xor_half_gate(oth_nd)) {
      const uint32_t p_xor = rem_sole_p[oth_nd];
      uint8_t upol = 0u;
      if (p_xor > prob.n_pi && p_xor < orig_len &&
          sim_match_pol(prob, orig_sim, sim_words, g_nd << 1, p_xor << 1, upol, true)) {
        or_lit = (p_xor << 1) | upol;
      } else {
        continue;
      }
    }
    const uint32_t r_nd = or_lit >> 1;
    const bool same_a =
        (in_rem_a[g_nd] && !in_rem_b[g_nd] && in_rem_a[r_nd] && !in_rem_b[r_nd]);
    const bool same_b =
        (in_rem_b[g_nd] && !in_rem_a[g_nd] && in_rem_b[r_nd] && !in_rem_a[r_nd]);
    if (same_a || same_b) continue;
    auto& vec = cands_by_g[g_nd];
    if (vec.empty()) cand_gates.push_back(g_nd);
    if (std::find(vec.begin(), vec.end(), or_lit) == vec.end()) vec.push_back(or_lit);
  }
  std::vector<uint8_t> seen_rhs_raw(orig_len, 0u);
  std::vector<PairFeature> raw_feats;
  raw_feats.reserve(cand_gates.size());
  for (uint32_t g_nd : cand_gates) {
    const auto& vec = cands_by_g[g_nd];
    uint32_t or_lit = vec.front();
    bool picked = false;
    for (uint32_t clit : vec) {
      if ((clit & 1u) == 0u && !seen_rhs_raw[clit >> 1]) {
        or_lit = clit;
        picked = true;
        break;
      }
    }
    if (!picked) {
      for (uint32_t clit : vec) {
        if (!seen_rhs_raw[clit >> 1]) {
          or_lit = clit;
          break;
        }
      }
    }
    seen_rhs_raw[or_lit >> 1] = 1u;
    PairFeature pf;
    pf.index = g_nd;
    pf.ol = g_nd << 1;
    pf.or_ = or_lit;
    stats.compute_pi_support(prob, pf.ol, pf.or_, pf.supp, pf.coi_gates);
    pf.depth = std::max(stats.topo_depth[pf.ol >> 1], stats.topo_depth[pf.or_ >> 1]);
    if (!pf.supp.empty()) raw_feats.push_back(std::move(pf));
  }
  if (raw_feats.empty()) return;

  // Drop direct outer XOR wrappers `v ^ pi` around an already-matched node `v` (`supp >= 8` or Pass 1).
  std::vector<uint8_t> in_raw(orig_len, 0u);
  std::vector<size_t> raw_ssz(orig_len, 0u);
  for (const auto& pf : raw_feats) {
    in_raw[pf.index] = 1u;
    raw_ssz[pf.index] = pf.supp.size();
  }
  std::vector<PairFeature> unk_feats;
  unk_feats.reserve(raw_feats.size());
  for (auto& pf : raw_feats) {
    uint32_t x = 0u, y = 0u, neg = 0u;
    if (extract_xor_pair(pview, pf.ol, x, y, neg)) {
      const uint32_t nx = x >> 1;
      const uint32_t ny = y >> 1;
      const bool drop_x =
          (nx <= prob.n_pi &&
           ((in_raw[ny] && raw_ssz[ny] >= 8u && raw_ssz[ny] < pf.supp.size()) || is_pass1[ny]));
      const bool drop_y =
          (ny <= prob.n_pi &&
           ((in_raw[nx] && raw_ssz[nx] >= 8u && raw_ssz[nx] < pf.supp.size()) || is_pass1[nx]));
      if (drop_x || drop_y) continue;
    }
    unk_feats.push_back(std::move(pf));
  }
  if (unk_feats.empty()) return;

  // Helper: keep only sink nodes (neither `ol` nor `or_` lies inside another member's strict fanin cone).
  auto extract_sinks = [&](const std::vector<PairFeature>& group) -> std::vector<PairFeature> {
    std::vector<uint32_t> ch_roots;
    ch_roots.reserve(group.size() * 4u);
    for (const auto& m : group) {
      for (uint32_t nd : {m.ol >> 1, m.or_ >> 1}) {
        if (nd > prob.n_pi && nd < orig_len) {
          const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
          ch_roots.push_back(l0);
          ch_roots.push_back(l1);
        }
      }
    }
    std::vector<uint8_t> in_int;
    mark_reachable(pview, ch_roots, in_int);
    std::vector<PairFeature> sinks;
    sinks.reserve(group.size());
    for (const auto& m : group) {
      if (!in_int[m.ol >> 1] && !in_int[m.or_ >> 1]) {
        sinks.push_back(m);
      }
    }
    return sinks;
  };

  auto complete_and_try = [&](const std::vector<PairFeature>& core,
                              const std::vector<uint32_t>& anchor_supp,
                              uint64_t anchor_bloom,
                              bool absorb_lower_unks) -> bool {
    if (core.size() < cfg.min_bundle_width || core.size() > cfg.max_bundle_width) {
      return false;
    }
    for (const auto& pf : core) {
      if (used_target[pf.index]) return false;
    }
    std::vector<uint32_t> cl_children;
    cl_children.reserve(core.size() * 4u);
    uint32_t max_cl_gate = 0u;
    for (const auto& pf : core) {
      max_cl_gate = std::max(max_cl_gate, std::max(pf.ol >> 1, pf.or_ >> 1));
      for (uint32_t nd : {pf.ol >> 1, pf.or_ >> 1}) {
        if (nd > prob.n_pi) {
          const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
          cl_children.push_back(l0);
          cl_children.push_back(l1);
        }
      }
    }
    std::vector<uint8_t> in_cl_internal;
    mark_reachable(pview, cl_children, in_cl_internal);

    std::vector<PairFeature> completed = core;
    std::vector<uint8_t> in_comp(orig_len, 0u);
    for (const auto& pf : completed) in_comp[pf.index] = 1u;

    if (absorb_lower_unks) {
      std::vector<PairFeature> low_cands;
      for (const auto& pf : unk_feats) {
        if (in_comp[pf.index] || used_target[pf.index]) continue;
        if (pf.supp.size() >= anchor_supp.size()) continue;
        if (in_cl_internal[pf.ol >> 1] || in_cl_internal[pf.or_ >> 1]) continue;
        if (((stats.bloom64[pf.ol >> 1] | stats.bloom64[pf.or_ >> 1]) & ~anchor_bloom) != 0ULL) {
          continue;
        }
        if (sorted_is_subset(pf.supp, anchor_supp)) {
          low_cands.push_back(pf);
        }
      }
      if (!low_cands.empty()) {
        std::vector<PairFeature> low_sinks = extract_sinks(low_cands);
        for (auto& lf : low_sinks) {
          if (!in_comp[lf.index]) {
            in_comp[lf.index] = 1u;
            max_cl_gate = std::max(max_cl_gate, std::max(lf.ol >> 1, lf.or_ >> 1));
            completed.push_back(std::move(lf));
          }
        }
      }
    }

    size_t min_unk_supp = SIZE_MAX;
    for (const auto& pf : completed) min_unk_supp = std::min(min_unk_supp, pf.supp.size());

    // Orient `completed` sides (`rem_a` vs `rem_b`) and mark gates inside `anchor_bloom`
    // that directly feed an outer gate outside `anchor_bloom` (i.e. true sub-bundle outputs).
    size_t ol_a_votes = 0u, ol_b_votes = 0u;
    for (const auto& pf : completed) {
      const uint32_t nl = pf.ol >> 1;
      const uint32_t nr = pf.or_ >> 1;
      if (in_rem_a[nl] && !in_rem_b[nl] && in_rem_b[nr] && !in_rem_a[nr]) ++ol_a_votes;
      else if (in_rem_b[nl] && !in_rem_a[nl] && in_rem_a[nr] && !in_rem_b[nr]) ++ol_b_votes;
    }
    const bool have_side_orient = (ol_a_votes > 0u || ol_b_votes > 0u) && !(ol_a_votes > 0u && ol_b_votes > 0u);
    const bool ol_is_a = (ol_a_votes >= ol_b_votes);

    std::vector<uint8_t> in_anchor_pi(prob.n_pi + 1u, 0u);
    for (uint32_t pi : anchor_supp) {
      if (pi <= prob.n_pi) in_anchor_pi[pi] = 1u;
    }
    std::vector<uint8_t> outside_anchor(orig_len, 0u);
    for (uint32_t pi = 1u; pi <= prob.n_pi; ++pi) {
      if (!in_anchor_pi[pi]) outside_anchor[pi] = 1u;
    }
    for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
      const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
      if (outside_anchor[l0 >> 1] || outside_anchor[l1 >> 1]) outside_anchor[g] = 1u;
    }
    std::vector<uint8_t> feeds_outside(orig_len, 0u);
    for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
      if (!in_rem_coi[g] || !outside_anchor[g]) continue;
      const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > prob.n_pi && !outside_anchor[ch]) {
          feeds_outside[ch] = 1u;
        }
      }
    }

    // Recompute internal cone over `completed` for fallback non-cross completion.
    std::vector<uint32_t> comp_children;
    comp_children.reserve(completed.size() * 4u);
    for (const auto& pf : completed) {
      for (uint32_t nd : {pf.ol >> 1, pf.or_ >> 1}) {
        if (nd > prob.n_pi) {
          const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
          comp_children.push_back(l0);
          comp_children.push_back(l1);
        }
      }
    }
    std::vector<uint8_t> in_comp_internal;
    mark_reachable(pview, comp_children, in_comp_internal);

    struct P1Entry {
      PairFeature pf;
      bool is_boundary = false;
      bool from_merge = false;
    };
    std::unordered_map<uint32_t, P1Entry> best_by_rhs;
    auto consider_p1 = [&](const UnknownOrigPair& mp, bool from_merge) {
      const uint32_t g = mp.orig_gate;
      const uint32_t oth = mp.orig_other_lit;
      if (g <= prob.n_pi || g >= orig_len || (oth >> 1) <= prob.n_pi || (oth >> 1) >= orig_len) return;
      if (!in_rem_coi[g] && !in_rem_coi[oth >> 1]) return;
      uint32_t ol = g << 1;
      uint32_t or_ = oth;
      bool is_cross = false;
      if (have_side_orient) {
        const uint32_t nd0 = ol >> 1;
        const uint32_t nd1 = or_ >> 1;
        const bool a0 = (in_rem_a[nd0] && !in_rem_b[nd0]);
        const bool b0 = (in_rem_b[nd0] && !in_rem_a[nd0]);
        const bool a1 = (in_rem_a[nd1] && !in_rem_b[nd1]);
        const bool b1 = (in_rem_b[nd1] && !in_rem_a[nd1]);
        if (ol_is_a) {
          if (a0 && b1) is_cross = true;
          else if (b0 && a1) {
            const uint32_t pol = or_ & 1u;
            ol = (nd1 << 1);
            or_ = (nd0 << 1) | pol;
            is_cross = true;
          } else {
            return;
          }
        } else {
          if (b0 && a1) is_cross = true;
          else if (a0 && b1) {
            const uint32_t pol = or_ & 1u;
            ol = (nd1 << 1);
            or_ = (nd0 << 1) | pol;
            is_cross = true;
          } else {
            return;
          }
        }
      } else {
        if (in_comp_internal[ol >> 1] || in_comp_internal[or_ >> 1]) return;
      }
      uint32_t lhs_nd = ol >> 1;
      uint32_t rhs_nd = or_ >> 1;
      if (is_xor_half_gate(rhs_nd)) {
        const uint32_t p_xor = rem_sole_p[rhs_nd];
        uint8_t upol = 0u;
        if (p_xor > prob.n_pi && p_xor < orig_len && !outside_anchor[p_xor] &&
            sim_match_pol(prob, orig_sim, sim_words, lhs_nd << 1, p_xor << 1, upol, false) &&
            upol == 0u) {
          rhs_nd = p_xor;
          or_ = p_xor << 1;
        } else {
          return;
        }
      }
      if (in_comp[lhs_nd] || used_target[lhs_nd] || is_xor_half_gate(lhs_nd)) return;
      if (!is_cross && lhs_nd > max_cl_gate) return;
      if (outside_anchor[lhs_nd] || outside_anchor[rhs_nd]) return;
      PairFeature pf;
      pf.index = lhs_nd;
      pf.ol = ol;
      pf.or_ = or_;
      stats.compute_pi_support(prob, pf.ol, pf.or_, pf.supp, pf.coi_gates);
      if (pf.supp.empty() || pf.supp.size() >= min_unk_supp) return;
      if (!sorted_is_subset(pf.supp, anchor_supp)) return;
      pf.depth = std::max(stats.topo_depth[lhs_nd], stats.topo_depth[rhs_nd]);
      const bool bnd = (feeds_outside[lhs_nd] != 0u || feeds_outside[rhs_nd] != 0u);
      auto it = best_by_rhs.find(rhs_nd);
      if (it == best_by_rhs.end()) {
        best_by_rhs.emplace(rhs_nd, P1Entry{std::move(pf), bnd, from_merge});
      } else {
        auto& cur_e = it->second;
        const bool better =
            (bnd != cur_e.is_boundary)
                ? bnd
                : ((from_merge != cur_e.from_merge) ? from_merge : (pf.index > cur_e.pf.index));
        if (better) {
          cur_e = P1Entry{std::move(pf), bnd, from_merge};
        }
      }
    };
    for (const auto& mp : pass1_merges) consider_p1(mp, true);
    for (const auto& sp : pass1_strashes) consider_p1(sp, false);

    if (!best_by_rhs.empty()) {
      std::vector<uint32_t> rhs_keys;
      rhs_keys.reserve(best_by_rhs.size());
      for (const auto& kv : best_by_rhs) rhs_keys.push_back(kv.first);
      std::sort(rhs_keys.begin(), rhs_keys.end());
      std::vector<PairFeature> p1_bnd;
      std::vector<PairFeature> p1_all;
      std::unordered_set<uint32_t> used_lhs;
      used_lhs.reserve(rhs_keys.size() * 2u);
      for (uint32_t rk : rhs_keys) {
        auto& e = best_by_rhs.at(rk);
        if (!used_lhs.insert(e.pf.index).second) continue;
        if (e.is_boundary) p1_bnd.push_back(e.pf);
        p1_all.push_back(std::move(e.pf));
      }
      if (!p1_bnd.empty()) {
        for (auto& pf : p1_bnd) completed.push_back(std::move(pf));
      } else {
        std::vector<PairFeature> p1_sinks = extract_sinks(p1_all);
        for (auto& pf : p1_sinks) completed.push_back(std::move(pf));
      }
    }

    std::vector<PairFeature> dedup_comp;
    dedup_comp.reserve(completed.size());
    std::unordered_set<uint32_t> seen_rhs_comp;
    seen_rhs_comp.reserve(completed.size() * 2u);
    std::sort(completed.begin(), completed.end(), [](const PairFeature& a, const PairFeature& b) {
      return a.index < b.index;
    });
    for (auto& pf : completed) {
      if (seen_rhs_comp.insert(pf.or_ >> 1).second) {
        dedup_comp.push_back(std::move(pf));
      }
    }
    completed = std::move(dedup_comp);
    if (completed.size() < cfg.min_bundle_width || completed.size() > cfg.max_bundle_width) {
      return false;
    }
    size_t eff_root_hits = 0u;
    for (const auto& pf : completed) {
      if (in_eff_root[pf.ol >> 1] || in_eff_root[pf.or_ >> 1]) ++eff_root_hits;
    }
    if (eff_root_hits * 2u >= completed.size()) {
      return false;
    }
    bool dm = false;
    return run_scored_orders(prob, swept, completed, cfg, "internal",
                             used_target, accepted, nullptr, false, dm);
  };

  // Path A: Exact-support sink clusters (`>= max(min_bundle_width, 4)`) in bottom-up DAG order.
  const size_t min_exact_sz = std::max<size_t>(cfg.min_bundle_width, 4u);
  std::vector<PairFeature> sorted_unk = unk_feats;
  std::sort(sorted_unk.begin(), sorted_unk.end(), [](const PairFeature& a, const PairFeature& b) {
    if (a.supp.size() != b.supp.size()) return a.supp.size() > b.supp.size();
    if (a.supp != b.supp) return a.supp < b.supp;
    return a.index < b.index;
  });

  struct SinkCluster {
    std::vector<uint32_t> usupp;
    uint64_t ubloom = 0ULL;
    std::vector<PairFeature> sinks;
    uint32_t max_gate = 0u;
    bool alive = true;
  };
  std::vector<SinkCluster> sink_cls;
  for (size_t i = 0u; i < sorted_unk.size();) {
    size_t j = i + 1u;
    while (j < sorted_unk.size() && sorted_unk[j].supp == sorted_unk[i].supp) {
      ++j;
    }
    if (sorted_unk[i].supp.size() >= 16u && (j - i) >= min_exact_sz) {
      std::vector<PairFeature> grp(sorted_unk.begin() + i, sorted_unk.begin() + j);
      std::vector<PairFeature> sinks = extract_sinks(grp);
      if (sinks.size() >= min_exact_sz && sinks.size() <= cfg.max_bundle_width) {
        SinkCluster sc;
        sc.usupp = sorted_unk[i].supp;
        for (const auto& s : sinks) {
          sc.ubloom |= stats.bloom64[s.ol >> 1] | stats.bloom64[s.or_ >> 1];
          sc.max_gate = std::max(sc.max_gate, std::max(s.ol >> 1, s.or_ >> 1));
        }
        sc.sinks = std::move(sinks);
        sink_cls.push_back(std::move(sc));
      }
    }
    i = j;
  }

  // Sort bottom-up (smallest support, then smallest max_gate) and drop any cluster downstream of >=2
  // sinks from a smaller-support surviving cluster (eliminating `p1 + p2` above `p1`, `p2`).
  std::sort(sink_cls.begin(), sink_cls.end(), [](const SinkCluster& a, const SinkCluster& b) {
    if (a.usupp.size() != b.usupp.size()) return a.usupp.size() < b.usupp.size();
    if (a.max_gate != b.max_gate) return a.max_gate < b.max_gate;
    return a.usupp < b.usupp;
  });

  const size_t before_accepted = accepted.size();
  auto attach_internal_re_strash = [&]() {
    if (!cfg.enable_re_strash || accepted.size() <= before_accepted) return;
    size_t last_i = before_accepted;
    for (size_t i = before_accepted + 1u; i < accepted.size(); ++i) {
      if (accepted[i].max_orig_gate >= accepted[last_i].max_orig_gate) {
        last_i = i;
      }
    }
    const uint32_t limit = std::min(accepted[last_i].max_orig_gate, orig_len - 1u);
    if (limit <= prob.n_pi) return;
    std::vector<uint8_t> is_tgt(orig_len, 0u);
    for (size_t i = before_accepted; i < accepted.size(); ++i) {
      for (uint32_t t : accepted[i].orig_targets) {
        if (t > prob.n_pi && t < orig_len) is_tgt[t] = 1u;
      }
    }
    std::vector<uint8_t> in_outer(orig_len, 0u);
    std::vector<uint32_t> stk;
    for (uint32_t idx : remaining_pos) {
      for (uint32_t r : {prob.outs[idx].first >> 1, prob.outs[idx].second >> 1}) {
        if (r > prob.n_pi && r < orig_len && !is_tgt[r] && !in_outer[r]) {
          in_outer[r] = 1u;
          stk.push_back(r);
        }
      }
    }
    while (!stk.empty()) {
      const uint32_t nd = stk.back();
      stk.pop_back();
      const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
      for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
        if (ch > prob.n_pi && ch < orig_len && !is_tgt[ch] && !in_outer[ch]) {
          in_outer[ch] = 1u;
          stk.push_back(ch);
        }
      }
    }
    std::vector<uint8_t> dep(limit + 1u, 0u);
    for (uint32_t g = prob.n_pi + 1u; g <= limit; ++g) {
      if (is_tgt[g]) dep[g] = 1u;
    }
    std::vector<uint32_t> rs_gates;
    for (uint32_t g = prob.n_pi + 1u; g <= limit; ++g) {
      if (!in_outer[g]) continue;
      const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
      if (dep[l0 >> 1] || dep[l1 >> 1]) {
        dep[g] = 1u;
        rs_gates.push_back(g);
      }
    }
    accepted[last_i].re_strash_gates = std::move(rs_gates);
  };

  for (size_t ci = 0u; ci < sink_cls.size(); ++ci) {
    if (!sink_cls[ci].alive) continue;
    std::vector<uint32_t> c_roots;
    c_roots.reserve(sink_cls[ci].sinks.size() * 2u);
    for (const auto& s : sink_cls[ci].sinks) {
      c_roots.push_back(s.ol);
      c_roots.push_back(s.or_);
    }
    std::vector<uint8_t> in_c_coi;
    mark_reachable(pview, c_roots, in_c_coi);

    // Skip if downstream of any already-accepted internal target or smaller surviving cluster.
    uint32_t used_hits = 0u;
    for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
      if (in_c_coi[g] && used_target[g] && ++used_hits >= 2u) break;
    }
    if (used_hits >= 2u) {
      sink_cls[ci].alive = false;
      continue;
    }
    bool downstream = false;
    for (size_t prev = 0u; prev < ci; ++prev) {
      if (!sink_cls[prev].alive || sink_cls[prev].usupp.size() >= sink_cls[ci].usupp.size()) continue;
      uint32_t hits = 0u;
      for (const auto& s : sink_cls[prev].sinks) {
        if (in_c_coi[s.ol >> 1] || in_c_coi[s.or_ >> 1]) {
          if (++hits >= 2u) {
            downstream = true;
            break;
          }
        }
      }
      if (downstream) break;
    }
    if (downstream) {
      sink_cls[ci].alive = false;
      continue;
    }
    complete_and_try(sink_cls[ci].sinks, sink_cls[ci].usupp, sink_cls[ci].ubloom, true);
  }
  if (accepted.size() > before_accepted) {
    attach_internal_re_strash();
    return;
  }

  // Path B: Minimal-frontier DAG (`>= 4` smaller-supp backward COI pruning, up to 3 rounds)
  // + strict mutual-overlap clustering (`inter * 4 >= max_sz * 3`, no transitive chaining).
  std::vector<PairFeature> frontier = unk_feats;
  for (int round = 0; round < 3; ++round) {
    std::vector<uint8_t> in_fr(orig_len, 0u);
    std::vector<size_t> fr_ssz(orig_len, 0u);
    for (const auto& pf : frontier) {
      in_fr[pf.index] = 1u;
      fr_ssz[pf.index] = pf.supp.size();
    }
    std::vector<PairFeature> nxt;
    nxt.reserve(frontier.size());
    std::vector<uint32_t> vis_stamp(orig_len, 0u);
    uint32_t cur_st = 0u;
    std::vector<uint32_t> stk;
    for (const auto& pf : frontier) {
      if (++cur_st == 0u) {
        std::fill(vis_stamp.begin(), vis_stamp.end(), 0u);
        cur_st = 1u;
      }
      stk.clear();
      vis_stamp[pf.index] = cur_st;
      stk.push_back(pf.index);
      uint32_t sub = 0u;
      while (!stk.empty()) {
        const uint32_t nd = stk.back();
        stk.pop_back();
        if (nd != pf.index && in_fr[nd] && fr_ssz[nd] < pf.supp.size()) {
          if (++sub >= 4u) break;
        }
        if (nd <= prob.n_pi) continue;
        const auto [l0, l1] = prob.gates[nd - (prob.n_pi + 1u)];
        for (uint32_t ch : {l0 >> 1, l1 >> 1}) {
          if (ch > 0u && vis_stamp[ch] != cur_st) {
            vis_stamp[ch] = cur_st;
            stk.push_back(ch);
          }
        }
      }
      if (sub < 4u) nxt.push_back(pf);
    }
    if (nxt.size() == frontier.size()) break;
    frontier = std::move(nxt);
  }

  std::sort(frontier.begin(), frontier.end(), [](const PairFeature& a, const PairFeature& b) {
    if (a.supp.size() != b.supp.size()) return a.supp.size() < b.supp.size();
    return a.index < b.index;
  });
  std::vector<uint8_t> assigned(frontier.size(), 0u);
  for (size_t i = 0u; i < frontier.size(); ++i) {
    if (assigned[i] || frontier[i].supp.empty()) continue;
    assigned[i] = 1u;
    std::vector<PairFeature> cl;
    cl.push_back(frontier[i]);
    std::vector<uint32_t> usupp = frontier[i].supp;
    uint64_t ubloom = stats.bloom64[frontier[i].ol >> 1] | stats.bloom64[frontier[i].or_ >> 1];
    for (size_t j = i + 1u; j < frontier.size(); ++j) {
      if (assigned[j] || frontier[j].supp.empty()) continue;
      const size_t inter = sorted_intersection_count(frontier[i].supp, frontier[j].supp);
      const size_t mx = std::max(frontier[i].supp.size(), frontier[j].supp.size());
      if (inter * 4u >= mx * 3u) {
        assigned[j] = 1u;
        cl.push_back(frontier[j]);
        usupp.insert(usupp.end(), frontier[j].supp.begin(), frontier[j].supp.end());
        ubloom |= stats.bloom64[frontier[j].ol >> 1] | stats.bloom64[frontier[j].or_ >> 1];
      }
    }
    std::sort(usupp.begin(), usupp.end());
    usupp.erase(std::unique(usupp.begin(), usupp.end()), usupp.end());
    complete_and_try(cl, usupp, ubloom, false);
  }
  attach_internal_re_strash();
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

inline void peel_outer_xors(
    const CecProb& prob,
    const OrigStats& stats,
    const std::vector<uint32_t>& unresolved_pos,
    const ArtDetectConfig& cfg,
    const std::vector<uint64_t>* orig_sim,
    uint32_t sim_words,
    std::vector<std::pair<uint32_t, uint32_t>>& eff_pairs,
    std::vector<uint8_t>& peeled,
    const std::vector<uint8_t>& fast_resolved,
    std::vector<UnknownOrigPair>& out_force_merges) {
  const AigView pview = AigView::from_prob(prob);
  std::unordered_map<uint64_t, int> glue_cache;  // -1 = fail, 0 = eq pol0, 1 = eq pol1
  std::unordered_set<uint32_t> seen_force;
  for (const auto& fm : out_force_merges) seen_force.insert(fm.orig_gate);
  std::vector<uint8_t> is_unres(prob.n_out, 0u);
  for (uint32_t idx : unresolved_pos) {
    if (idx < prob.n_out) is_unres[idx] = 1u;
  }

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

  uint32_t glue_sat_misses = 0u;
  auto check_glue_equiv = [&](uint32_t gl, uint32_t gr, uint8_t& out_pol) -> bool {
    if (gl == gr) {
      out_pol = 0u;
      return true;
    }
    if (gl == (gr ^ 1u)) {
      out_pol = 1u;
      return true;
    }
    if ((gl >> 1) <= prob.n_pi && (gr >> 1) <= prob.n_pi) return false;
    const uint64_t key = (static_cast<uint64_t>(gl >> 1) << 32) | (gr >> 1);
    auto it = glue_cache.find(key);
    if (it != glue_cache.end()) {
      if (it->second < 0) return false;
      out_pol = static_cast<uint8_t>(it->second ^ (gl & 1u) ^ (gr & 1u));
      return true;
    }
    if (glue_sat_misses >= 12u) return false;
    uint8_t sim_pol = 0u;
    const bool have_sim = (orig_sim != nullptr && sim_words > 0u);
    if (have_sim && !sim_match_pol(prob, orig_sim, sim_words, gl, gr, sim_pol, true)) {
      glue_cache[key] = -1;
      return false;
    }
    const uint64_t budget = std::min<uint64_t>(cfg.pre_art_merge_budget, 800ULL);
    if ((!have_sim || sim_pol == 0u) &&
        verify_orig_pair_sat(prob, gl, gr, 1024u, cfg.pre_art_cut_limit, budget)) {
      glue_cache[key] = static_cast<int>(0u ^ (gl & 1u) ^ (gr & 1u));
      out_pol = 0u;
      return true;
    }
    if ((!have_sim || sim_pol == 1u) &&
        verify_orig_pair_sat(prob, gl, gr ^ 1u, 1024u, cfg.pre_art_cut_limit, budget)) {
      glue_cache[key] = static_cast<int>(1u ^ (gl & 1u) ^ (gr & 1u));
      out_pol = 1u;
      return true;
    }
    ++glue_sat_misses;
    glue_cache[key] = -1;
    return false;
  };

  struct XorMatch {
    uint32_t idx, gl, gr, new_al, new_ar;
    uint8_t gpol;
  };

  for (int round = 0; round < 2; ++round) {
    std::vector<XorMatch> matches;
    size_t unres_hits = 0u;
    for (uint32_t idx = 0u; idx < prob.n_out; ++idx) {
      if (fast_resolved[idx]) continue;
      const auto [cur_l, cur_r] = eff_pairs[idx];
      uint32_t xl = 0u, yl = 0u, negl = 0u;
      uint32_t xr = 0u, yr = 0u, negr = 0u;
      if (!extract_xor_pair(pview, cur_l, xl, yl, negl) ||
          !extract_xor_pair(pview, cur_r, xr, yr, negr)) {
        continue;
      }
      struct Cand {
        uint32_t gl, gr, sl, sr, rank;
      };
      auto make_cand = [&](uint32_t gl, uint32_t gr, uint32_t sl, uint32_t sr) -> Cand {
        const bool is_pi = ((gl >> 1) <= prob.n_pi) || ((gr >> 1) <= prob.n_pi);
        const uint32_t d = std::max(stats.topo_depth[gl >> 1], stats.topo_depth[gr >> 1]);
        return {gl, gr, sl, sr, (is_pi ? 0u : (1u << 28)) + d};
      };
      Cand cands[4] = {
          make_cand(xl, xr, yl, yr),
          make_cand(xl, yr, yl, xr),
          make_cand(yl, xr, xl, yr),
          make_cand(yl, yr, xl, xr),
      };
      std::sort(cands, cands + 4, [](const Cand& a, const Cand& b) {
        return a.rank < b.rank;
      });
      for (const auto& c : cands) {
        uint8_t gpol = 0u;
        if (!check_glue_equiv(c.gl, c.gr, gpol)) continue;
        matches.push_back({idx, c.gl, c.gr, c.sl ^ negl, c.sr ^ negr ^ gpol, gpol});
        if (is_unres[idx]) ++unres_hits;
        break;
      }
    }
    if (unres_hits < cfg.min_bundle_width) break;
    for (const auto& m : matches) {
      record_force(m.gl, m.gr, m.gpol);
      eff_pairs[m.idx] = {m.new_al, m.new_ar};
      peeled[m.idx] = 1u;
    }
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
    uint32_t sim_words = 0u,
    const std::vector<UnknownOrigPair>& pass1_strashes = {}) {
  if (!cfg.spec_path.empty()) {
    return detail::load_spec_bundles(prob, pass1_merges, cfg, orig_sim, sim_words);
  }
  if (unresolved_pos.empty()) return {};

  const detail::OrigStats stats(prob);

  // 1. Peel outer identical-branch hold/enable muxes and outer bitwise XORs,
  //    collecting wide-selector/glue SAT merge targets BEFORE `PreArtSwept`.
  std::vector<std::pair<uint32_t, uint32_t>> eff_pairs;
  std::vector<uint8_t> peeled;
  std::vector<uint8_t> fast_resolved;
  std::vector<UnknownOrigPair> force_merges;
  detail::peel_outer_muxes(prob, unresolved_pos, cfg, orig_sim, sim_words,
                           eff_pairs, peeled, fast_resolved, force_merges);
  detail::peel_outer_xors(prob, stats, unresolved_pos, cfg, orig_sim, sim_words,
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
  uint32_t fast_unpeeled_unk = 0u;
  for (uint32_t idx : unresolved_pos) {
    if (fast_resolved[idx]) continue;
    const auto [el, er] = eff_pairs[idx];
    const uint32_t wl = swept.map_orig_lit(el);
    const uint32_t wr = swept.map_orig_lit(er);
    if (wl == wr) {
      fast_resolved[idx] = 1u;
      continue;
    }
    const bool allow_sat =
        (peeled[idx] != 0u) || (!swept.pre_merges.empty() && fast_unpeeled_unk < 4u);
    if (wl != (wr ^ 1u) && allow_sat) {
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
      if (peeled[idx] == 0u) ++fast_unpeeled_unk;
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
        prob, stats, swept, remaining_pos, unknown_pairs, pass1_merges, cfg,
        used_target, accepted, eff_pairs, pass1_strashes, orig_sim, sim_words);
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
  arisca::RawAig p2_raw;
  if (!detail::build_arisca_raw_aig(
          waig_view, out_hint.lhs, out_hint.rhs, out_hint.cut_nodes, out_hint.cone, p2_raw)) {
    return false;
  }
  // Single-pass reuse: if Pass 2's working-AIG cut-cone matches the exact RawAig
  // already verified during detection, skip the duplicate ARiSCA solve.
  if (bundle.has_verified_raw && detail::raw_aig_equal(p2_raw, bundle.verified_raw)) {
    if (cfg.verbose) {
      std::fprintf(stderr, "[art] pass2 reuse tag=%s w=%zu cut=%zu cone=%zu -> OK (cached)\n",
                   bundle.tag.c_str(), w, out_hint.cut_nodes.size(), out_hint.cone.size());
    }
    return true;
  }
  const uint64_t p2_ms =
      bundle.was_promoted
          ? detail::effective_arisca_promo_ms(cfg)
          : (cfg.deadline_explicit
                 ? cfg.arisca_deadline_ms
                 : std::max<uint64_t>(detail::effective_arisca_deadline_ms(cfg), 10000ULL));
  const size_t p2_terms = bundle.was_promoted
                              ? detail::effective_arisca_promo_max_terms(cfg)
                              : cfg.arisca_max_terms;
  return detail::verify_raw_with_arisca(p2_raw, p2_ms, p2_terms, cfg.arisca_max_steps);
}

}  // namespace cec_tools
