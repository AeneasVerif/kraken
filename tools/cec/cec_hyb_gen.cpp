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
#include "cec_art_upper.hpp"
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
#include <limits>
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
  uint32_t sim_words = 16u;
  uint32_t cut_limit = 8192u;
  uint32_t jobs = 1u;
  bool art_cut = true;
  ArtDetectConfig art_cfg;
  bool quiet = false;
};

// splitmix64, pack_pi_cex, verify_cex_on_orig, run_initial_sim, ConeScratch,
// VerifyResult, solve_cone_with_core, verify_equiv_sat, SigKey, and SigKeyHash
// are shared from cec_sweep_core.hpp (via cec_art_detect.hpp).

struct SweepPassOutput {
  std::string status;
  uint32_t merges = 0u;
  uint32_t art_cuts = 0u;
  uint32_t re_strash_ops = 0u;
  std::vector<uint32_t> unresolved_pos;
  std::vector<UnknownOrigPair> unknown_pairs;
  std::vector<UnknownOrigPair> merges_list;
  std::vector<UnknownOrigPair> strashes_list;
};

SweepPassOutput run_sweep_pass(
    const CecProb& prob,
    const HybridConfig& cfg,
    const std::vector<uint64_t>& orig_sim,
    const std::vector<ArtBundleCandidate>* bundles,
    const std::vector<UpperArtBundle>* upper_bundles,
    Ceh2Writer& writer) {
  SweepPassOutput out;
  const uint32_t orig_len = prob.orig_len();
  WorkingAig waig(prob.n_pi, prob.n_gates + 4u * prob.n_out);
  std::vector<uint32_t> subst(orig_len, 0u);
  std::vector<uint32_t> waig_origin(prob.n_pi + 1u, 0u);
  for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
    subst[i] = 2u * i;
    waig_origin[i] = 2u * i;
  }

  const bool has_bundles = (bundles != nullptr && !bundles->empty()) ||
                           (upper_bundles != nullptr && !upper_bundles->empty());
  const bool is_pass1 = (bundles == nullptr && upper_bundles == nullptr);
  std::vector<uint32_t> frozen_cnt;
  std::vector<uint32_t> frozen_merge_cnt;
  std::vector<uint8_t> waig_frozen;
  std::vector<uint32_t> pre_art_merge_target;
  std::unordered_map<uint32_t, std::vector<size_t>> bundles_at_gate;
  std::unordered_map<uint32_t, std::vector<size_t>> upper_bundles_at_gate;
  if (has_bundles) {
    frozen_cnt.assign(orig_len, 0u);
    frozen_merge_cnt.assign(orig_len, 0u);
    waig_frozen.assign(prob.n_pi + 1u, 0u);
    pre_art_merge_target.assign(orig_len, kCecNone);
    std::vector<uint32_t> bundle_frozen_stamp(orig_len, 0u);
    uint32_t cur_bundle_stamp = 0u;
    auto tally_frozen = [&](const ArtBundleCandidate& b) {
      for (uint32_t g : b.frozen_orig_gates) {
        if (g < orig_len) ++frozen_cnt[g];
      }
    };
    auto register_merges = [&](const ArtBundleCandidate& b) {
      if (++cur_bundle_stamp == 0u) {
        std::fill(bundle_frozen_stamp.begin(), bundle_frozen_stamp.end(), 0u);
        cur_bundle_stamp = 1u;
      }
      for (uint32_t g : b.frozen_orig_gates) {
        if (g < orig_len) bundle_frozen_stamp[g] = cur_bundle_stamp;
      }
      for (const auto& pm : b.pre_art_merges) {
        if (pm.orig_gate <= prob.n_pi || pm.orig_gate >= orig_len ||
            (pm.orig_other_lit >> 1) >= pm.orig_gate) {
          continue;
        }
        const uint32_t g = pm.orig_gate;
        if (bundle_frozen_stamp[g] == cur_bundle_stamp) {
          if (pre_art_merge_target[g] == kCecNone) {
            pre_art_merge_target[g] = pm.orig_other_lit;
          }
          if (pre_art_merge_target[g] == pm.orig_other_lit) {
            ++frozen_merge_cnt[g];
          }
        } else if (frozen_cnt[g] == 0u && pre_art_merge_target[g] == kCecNone) {
          pre_art_merge_target[g] = pm.orig_other_lit;
        }
      }
    };
    if (bundles != nullptr) {
      for (size_t bi = 0u; bi < bundles->size(); ++bi) {
        tally_frozen((*bundles)[bi]);
        bundles_at_gate[(*bundles)[bi].max_orig_gate].push_back(bi);
      }
    }
    if (upper_bundles != nullptr) {
      for (size_t bi = 0u; bi < upper_bundles->size(); ++bi) {
        tally_frozen((*upper_bundles)[bi].base);
        upper_bundles_at_gate[(*upper_bundles)[bi].base.max_orig_gate].push_back(bi);
      }
    }
    if (bundles != nullptr) {
      for (const auto& b : *bundles) register_merges(b);
    }
    if (upper_bundles != nullptr) {
      for (const auto& ub : *upper_bundles) register_merges(ub.base);
    }
    // Never mutate a gate frozen by a bundle (e.g. a clean_swept bundle) unless
    // every bundle freezing that gate recorded the same pre-ART merge.
    for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
      if (frozen_cnt[g] > 0u && frozen_merge_cnt[g] != frozen_cnt[g]) {
        pre_art_merge_target[g] = kCecNone;
      }
    }
  }

  SimTable sim_tbl;
  sim_tbl.init(prob.n_pi, cfg.sim_words, &orig_sim, cfg.sim_words);
  CexSimState cex_state;
  cex_state.init(prob.n_pi);
  PendingOrigCexBatch orig_cex_batch;
  orig_cex_batch.init(prob.n_pi);
  std::vector<uint8_t> hit_pi;

  auto append_new_sim = [&](uint32_t nid, uint32_t l, uint32_t r, bool is_frozen) {
    sim_tbl.append(nid, l, r);
    cex_state.ensure_gate(nid, l, r);
    if (!waig_frozen.empty() && waig_frozen.size() < nid + 1u) {
      waig_frozen.resize(nid + 1u, 0u);
    }
    if (!waig_frozen.empty()) {
      waig_frozen[nid] = is_frozen ? 1u : 0u;
    }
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
    sig_map[sim_tbl.norm_key(0u, p)].push_back(0u);
    for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
      const uint32_t lit = 2u * i;
      SigKey k = sim_tbl.norm_key(lit, p);
      sig_map[k].push_back(lit ^ p);
    }
  }

  ConeScratch scratch;
  SimCutScratch sim_scratch;
  uint32_t cur = prob.n_pi + 1u;
  uint32_t pass_unknown_sat = 0u;
  uint32_t total_unknown_sat = 0u;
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
    } else if (is_pass1 && cfg.art_cut && (t_w >> 1) > prob.n_pi) {
      const uint32_t orig_lit = lit_to_orig(t_w);
      if ((orig_lit >> 1) > prob.n_pi && (orig_lit >> 1) < g) {
        out.strashes_list.push_back({g, orig_lit});
      }
    }

    const bool allow_pre_art_merge =
        !g_frozen || (!frozen_merge_cnt.empty() && frozen_merge_cnt[g] == frozen_cnt[g]);
    bool merged = false;
    if (do_fraig && allow_pre_art_merge && !pre_art_merge_target.empty() &&
        pre_art_merge_target[g] != kCecNone) {
      const uint32_t p_lit = pre_art_merge_target[g];
      const uint32_t r_w = subst[p_lit >> 1] ^ (p_lit & 1u);
      if (r_w == t_w) {
        merged = true;
      } else {
        auto sres = verify_equiv_sim(waig, sim_scratch, t_w, r_w, 8u, 256u);
        if (sres.status == SimCutStatus::Proved) {
          if (cur < g + 1u) {
            writer.add_strash(g + 1u);
            cur = g + 1u;
          }
          writer.add_equiv_sim(g, r_w, 0u, sres.cut_nodes, sres.cone_nodes);
          subst[g] = r_w;
          ++out.merges;
          merged = true;
        } else if (sres.status == SimCutStatus::CexPi) {
          if (orig_cex_batch.push_and_maybe_verify(prob, sres.pi_bits, hit_pi)) {
            writer.clear();
            writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
            out.status = "SAT_SWEEP";
            return out;
          }
          cex_state.record(waig, sres.pi_bits);
        } else {
          auto res = verify_equiv_sat(waig, scratch, t_w, r_w,
                                      cfg.cut_limit, cfg.merge_budget, true);
          if (res.status == SatStatus::Unsat) {
            if (cur < g + 1u) {
              writer.add_strash(g + 1u);
              cur = g + 1u;
            }
            writer.add_equiv_sat(g, r_w, 0u, res.cone);
            subst[g] = r_w;
            ++out.merges;
            merged = true;
          } else if (res.status == SatStatus::Sat && res.has_cex) {
            if (orig_cex_batch.push_and_maybe_verify(prob, res.pi_bits, hit_pi)) {
              writer.clear();
              writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
              out.status = "SAT_SWEEP";
              return out;
            }
            cex_state.record(waig, res.pi_bits);
          }
        }
      }
    }

    if (do_fraig && !g_frozen && !merged) {
      uint32_t t_pol = 0;
      const SigKey key = sim_tbl.norm_key(t_w, t_pol);
      auto& bucket = sig_map[key];

      for (uint32_t cand_norm : bucket) {
        if (merged) break;
        const uint32_t r_w = cand_norm ^ t_pol;
        if (r_w == t_w) {
          merged = true;
          break;
        }
        if (!waig_frozen.empty() && waig_frozen[r_w >> 1]) {
          continue;
        }
        if (!sim_tbl.extra_words_match(t_w, r_w)) {
          continue;
        }
        if (cex_state.mismatch(t_w, r_w)) {
          continue;
        }
        const bool fast_probe =
            (cfg.art_cut && (pass_unknown_sat >= 16u || total_unknown_sat >= 64u));
        const uint64_t eff_merge_budget =
            fast_probe
                ? std::min<uint64_t>(cfg.merge_budget, 250ULL)
                : ((total_unknown_sat >= 8u) ? std::min<uint64_t>(cfg.merge_budget, 500ULL)
                                             : cfg.merge_budget);
        auto res = verify_equiv_sat(waig, scratch, t_w, r_w,
                                    cfg.cut_limit, eff_merge_budget, !fast_probe);
        if (res.status == SatStatus::Unsat) {
          if (cur < g + 1u) {
            writer.add_strash(g + 1u);
            cur = g + 1u;
          }
          writer.add_equiv_sat(g, r_w, 0u, res.cone);
          subst[g] = r_w;
          ++out.merges;
          if (is_pass1) {
            out.merges_list.push_back({g, lit_to_orig(r_w)});
            pass_unknown_sat = 0u;
          }
          merged = true;
          break;
        }
        if (res.status == SatStatus::Sat && res.has_cex) {
          if (orig_cex_batch.push_and_maybe_verify(prob, res.pi_bits, hit_pi)) {
            writer.clear();
            writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
            out.status = "SAT_SWEEP";
            return out;
          }
          cex_state.record(waig, res.pi_bits);
        } else if (res.status == SatStatus::Unknown) {
          ++pass_unknown_sat;
          ++total_unknown_sat;
          if (is_pass1) {
            out.unknown_pairs.push_back({g, lit_to_orig(r_w)});
          }
        }
      }
      if (!merged && bucket.size() < 16u) {
        bucket.push_back(t_w ^ t_pol);
      }
    }

    auto post_commit = [&](const ArtBundleCandidate& b,
                           const std::vector<uint32_t>& lhs_lits,
                           const std::vector<uint32_t>& rhs_lits,
                           bool committed) {
      if (committed) {
        for (size_t j = 0u; j < b.orig_targets.size(); ++j) {
          subst[b.orig_targets[j]] = rhs_lits[j];
          ++out.merges;
        }
        ++out.art_cuts;
        if (!b.re_strash_gates.empty()) {
          const uint32_t new_cap = (orig_len + 4u * prob.n_out + 1u) & 0xFFFFFFFEu;
          bool can_re_strash = (waig.new_len() + b.re_strash_gates.size() <= new_cap);
          if (!can_re_strash) {
            WorkingAig dry_waig = waig;
            std::vector<uint32_t> dry_subst = subst;
            for (uint32_t g_rs : b.re_strash_gates) {
              const auto [rl0, rl1] = prob.gates[g_rs - (prob.n_pi + 1u)];
              const uint32_t rs0 = dry_subst[rl0 >> 1] ^ (rl0 & 1u);
              const uint32_t rs1 = dry_subst[rl1 >> 1] ^ (rl1 & 1u);
              dry_subst[g_rs] = dry_waig.mk_and(rs0, rs1);
              if (dry_waig.new_len() > new_cap) break;
            }
            can_re_strash = (dry_waig.new_len() <= new_cap);
          }
          if (can_re_strash) {
            writer.add_re_strash(b.re_strash_gates);
            for (uint32_t g_rs : b.re_strash_gates) {
              const auto [rl0, rl1] = prob.gates[g_rs - (prob.n_pi + 1u)];
              const uint32_t rs0 = subst[rl0 >> 1] ^ (rl0 & 1u);
              const uint32_t rs1 = subst[rl1 >> 1] ^ (rl1 & 1u);
              bool rcreated = false;
              const uint32_t rt_w = waig.mk_and(rs0, rs1, &rcreated);
              subst[g_rs] = rt_w;
              if (rcreated) {
                const uint32_t nid = rt_w >> 1;
                if (waig_origin.size() <= nid) waig_origin.resize(nid + 1u, 0u);
                waig_origin[nid] = g_rs << 1;
                append_new_sim(nid, rs0, rs1, false);
              } else if (!waig_frozen.empty() && (rt_w >> 1) < waig_frozen.size()) {
                waig_frozen[rt_w >> 1] = 0u;
              }
              if (do_fraig) {
                uint32_t rp = 0;
                const SigKey rk = sim_tbl.norm_key(rt_w, rp);
                auto& rbucket = sig_map[rk];
                const uint32_t entry = rt_w ^ rp;
                rbucket.erase(std::remove(rbucket.begin(), rbucket.end(), entry), rbucket.end());
                rbucket.insert(rbucket.begin(), entry);
                if (rbucket.size() > 16u) rbucket.pop_back();
              }
            }
            ++out.re_strash_ops;
          }
        }
      }
      for (uint32_t fg : b.frozen_orig_gates) {
        if (fg < frozen_cnt.size() && frozen_cnt[fg] > 0u) --frozen_cnt[fg];
      }
      for (uint32_t lit : lhs_lits) {
        const uint32_t nd = lit >> 1;
        if (nd < waig_frozen.size()) waig_frozen[nd] = 0u;
      }
      for (uint32_t lit : rhs_lits) {
        const uint32_t nd = lit >> 1;
        if (nd < waig_frozen.size()) waig_frozen[nd] = 0u;
      }
    };

    auto it_b = bundles_at_gate.find(g);
    if (it_b != bundles_at_gate.end()) {
      for (size_t bi : it_b->second) {
        const auto& b = (*bundles)[bi];
        if (cur < g + 1u) {
          writer.add_strash(g + 1u);
          cur = g + 1u;
        }
        ArtCutHint hint;
        const bool ok = build_pass2_art_cut_hint(waig, subst, b, cfg.art_cfg, hint);
        if (ok) writer.add_equiv_art_cut(hint);
        post_commit(b, hint.lhs, hint.rhs, ok);
      }
    }

    auto it_ub = upper_bundles_at_gate.find(g);
    if (it_ub != upper_bundles_at_gate.end()) {
      for (size_t bi : it_ub->second) {
        const auto& ub = (*upper_bundles)[bi];
        if (cur < g + 1u) {
          writer.add_strash(g + 1u);
          cur = g + 1u;
        }
        ArtCutAuxHint aux_hint;
        const bool ok = build_pass2_art_cut_aux_hint(waig, subst, ub, cfg.art_cfg, aux_hint);
        if (ok) writer.add_equiv_art_cut_aux(aux_hint);
        post_commit(ub.base, aux_hint.lhs, aux_hint.rhs, ok);
      }
    }
  }

  if (orig_cex_batch.flush(prob, hit_pi)) {
    writer.clear();
    writer.add_cex_pi(pack_pi_cex(prob.n_pi, hit_pi));
    out.status = "SAT_SWEEP";
    return out;
  }

  if (cur < orig_len) {
    writer.add_strash(orig_len);
    cur = orig_len;
  }

  if (do_fraig) {
    OutDischargeOpts dopts;
    dopts.jobs = cfg.jobs;
    dopts.sim_max_cut = 0u;
    dopts.sat_flags = 0u;
    dopts.cut_limit = cfg.cut_limit;
    dopts.out_budget =
        cfg.art_cut ? std::min<uint64_t>(cfg.out_budget, 2000ULL) : cfg.out_budget;
    dopts.allow_full_coi_fallback = !cfg.art_cut;
    dopts.art_small_full_fallback = cfg.art_cut;
    dopts.early_stop_art_unknown = (is_pass1 && cfg.art_cut);
    dopts.total_unknown_sat = total_unknown_sat;
    if (discharge_outputs(prob, waig, scratch, sim_scratch, subst, writer,
                          out.merges, dopts, &out.unresolved_pos, out.status)) {
      return out;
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
      (cfg.art_cut && !out.unresolved_pos.empty())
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
  out = run_sweep_pass(prob, cfg, orig_sim, nullptr, nullptr, writer);
  if (out.status != "UNKNOWN" || !cfg.art_cut || cfg.mode != "fraig") {
    return out;
  }
  if (out.unresolved_pos.empty() && cfg.art_cfg.spec_path.empty()) {
    return out;
  }

  // Detect & ARiSCA-verify arithmetic word bundles, then run Pass 2 (freeze-before-art).
  ArtDetectConfig art_cfg = cfg.art_cfg;
  art_cfg.pre_art_merge_budget = cfg.merge_budget;
  art_cfg.pre_art_cut_limit = cfg.cut_limit;
  art_cfg.jobs = cfg.jobs;
  std::vector<ArtBundleCandidate> bundles = detect_art_word_bundles(
      prob, out.unresolved_pos, out.unknown_pairs, out.merges_list,
      art_cfg, &orig_sim, cfg.sim_words, out.strashes_list);
  std::vector<UpperArtBundle> upper_bundles;
  if (cfg.art_cfg.spec_path.empty()) {
    std::vector<uint8_t> cov_po(prob.n_out, 0u);
    std::vector<uint8_t> int_tgt_mark;
    bool has_internal_bundle = false;
    for (const auto& b : bundles) {
      if (b.covered_out_indices.empty() && !b.orig_targets.empty()) {
        has_internal_bundle = true;
        if (int_tgt_mark.empty()) int_tgt_mark.assign(prob.orig_len(), 0u);
        for (uint32_t t : b.orig_targets) {
          if (t < int_tgt_mark.size()) int_tgt_mark[t] = 1u;
        }
      }
      for (uint32_t idx : b.covered_out_indices) {
        if (idx < cov_po.size()) cov_po[idx] = 1u;
      }
    }
    if (has_internal_bundle) {
      std::vector<uint8_t> reaches_int(prob.orig_len(), 0u);
      for (uint32_t g = prob.n_pi + 1u; g < prob.orig_len(); ++g) {
        if (int_tgt_mark[g]) {
          reaches_int[g] = 1u;
        } else {
          const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
          if (reaches_int[l0 >> 1] || reaches_int[l1 >> 1]) {
            reaches_int[g] = 1u;
          }
        }
      }
      for (uint32_t idx : out.unresolved_pos) {
        if (idx >= cov_po.size() || cov_po[idx]) continue;
        const uint32_t nl = prob.outs[idx].first >> 1;
        const uint32_t nr = prob.outs[idx].second >> 1;
        if ((nl < reaches_int.size() && reaches_int[nl]) ||
            (nr < reaches_int.size() && reaches_int[nr])) {
          cov_po[idx] = 1u;
        }
      }
    }
    std::vector<uint32_t> rem_unres;
    for (uint32_t idx : out.unresolved_pos) {
      if (idx < cov_po.size() && !cov_po[idx]) rem_unres.push_back(idx);
    }
    if (!rem_unres.empty()) {
      upper_bundles = detect_upper_art_bundles(
          prob, rem_unres, out.merges_list, art_cfg, &orig_sim, cfg.sim_words);
    }
  }
  if (bundles.empty() && upper_bundles.empty()) {
    if (!cfg.art_cfg.deadline_explicit && !cfg.art_cfg.promo_ms_explicit &&
        out.merges >= 64u) {
      HybridConfig fcfg = cfg;
      fcfg.art_cut = false;
      fcfg.out_budget = std::min<uint64_t>(cfg.out_budget, 2000ULL);
      Ceh2Writer rw;
      SweepPassOutput r_out =
          run_sweep_pass(prob, fcfg, orig_sim, nullptr, nullptr, rw);
      if (r_out.status != "UNKNOWN") {
        writer = std::move(rw);
        return r_out;
      }
    }
    return out;
  }

  Ceh2Writer pass2_writer;
  SweepPassOutput pass2_out =
      run_sweep_pass(prob, cfg, orig_sim, &bundles, &upper_bundles, pass2_writer);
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
            << "[--pre-art-sweep | --no-pre-art-sweep] "
            << "[--re-strash | --no-re-strash] "
            << "[--art-timeout-ms N] [--art-deadline-ms N] "
            << "[--arisca-max-terms N] [--arisca-promo-ms MS] "
            << "[--arisca-promo-max-terms N] [-j|--jobs N] [-q|--quiet]\n";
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
  cfg.art_cfg.arisca_deadline_ms = 3500ULL;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "-h" || arg == "--help") {
      print_usage();
      return 0;
    } else if (arg == "-q" || arg == "--quiet") {
      cfg.quiet = true;
    } else if (arg == "-v" || arg == "--verbose") {
      cfg.art_cfg.verbose = true;
    } else if (arg == "--art-cut") {
      cfg.art_cut = true;
    } else if (arg == "--no-art-cut") {
      cfg.art_cut = false;
    } else if (arg == "--art-cut-spec" && i + 1 < argc) {
      cfg.art_cfg.spec_path = argv[++i];
      cfg.art_cut = true;
    } else if (arg == "--pre-art-sweep") {
      cfg.art_cfg.pre_art_sweep = true;
    } else if (arg == "--no-pre-art-sweep") {
      cfg.art_cfg.pre_art_sweep = false;
    } else if (arg == "--re-strash") {
      cfg.art_cfg.enable_re_strash = true;
    } else if (arg == "--no-re-strash") {
      cfg.art_cfg.enable_re_strash = false;
    } else if ((arg == "--art-timeout-ms" || arg == "--art-deadline-ms") && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.art_cfg.arisca_deadline_ms)) {
        std::cerr << "cec_hyb_gen: invalid " << arg << "\n";
        return 2;
      }
      cfg.art_cfg.deadline_explicit = true;
    } else if (arg == "--arisca-max-terms") {
      uint64_t mt = 0;
      if (i + 1 >= argc || !parse_u64_arg(argv[++i], mt) || mt == 0ULL ||
          mt > std::numeric_limits<size_t>::max()) {
        std::cerr << "cec_hyb_gen: invalid --arisca-max-terms\n";
        return 2;
      }
      cfg.art_cfg.arisca_max_terms = static_cast<size_t>(mt);
    } else if (arg == "--arisca-promo-ms") {
      if (i + 1 >= argc || !parse_u64_arg(argv[++i], cfg.art_cfg.arisca_promo_ms)) {
        std::cerr << "cec_hyb_gen: invalid --arisca-promo-ms\n";
        return 2;
      }
      cfg.art_cfg.promo_ms_explicit = true;
    } else if (arg == "--arisca-promo-max-terms") {
      uint64_t pmt = 0;
      if (i + 1 >= argc || !parse_u64_arg(argv[++i], pmt) || pmt == 0ULL ||
          pmt > std::numeric_limits<size_t>::max()) {
        std::cerr << "cec_hyb_gen: invalid --arisca-promo-max-terms\n";
        return 2;
      }
      cfg.art_cfg.arisca_promo_max_terms = static_cast<size_t>(pmt);
      cfg.art_cfg.promo_max_terms_explicit = true;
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
    } else if ((arg == "-j" || arg == "--jobs") && i + 1 < argc) {
      uint64_t jv = 0;
      if (!parse_u64_arg(argv[++i], jv) || jv == 0 || jv > 128ULL) {
        std::cerr << "cec_hyb_gen: -j/--jobs expects integer in [1, 128]\n";
        return 2;
      }
      cfg.jobs = static_cast<uint32_t>(jv);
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
          "merges=%u art_cuts=%u re_strash=%u ops=%u time_ms=%.2f\n",
          res.status.c_str(), prob.n_pi, prob.n_gates, prob.n_out,
          res.merges, res.art_cuts, res.re_strash_ops, writer.num_ops(), ms);
    }
  } catch (const std::exception& e) {
    std::cerr << "cec_hyb_gen: error: " << e.what() << "\n";
    return 1;
  }
  return 0;
}
