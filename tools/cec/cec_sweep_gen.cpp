// Self-contained C++20 untrusted CEC2 sweeper and CEH2 hint producer.
//
// Pipeline:
//   1. Fast 64-bit bit-parallel simulation (targeted + random, or exhaustive for n_pi <= 9)
//      for immediate counterexample bailout (OP_CEX_PI).
//   2. Exact working-AIG structural hashing matching `cec_mk_and` + phase-normalized
//      signature hashing + CEX-guided equivalence-class refinement + CDCL SAT sweeping
//      with shared-cut extraction and resolution-DAG UNSAT-core cone trimming.
//   3. Per-compare-point output discharge (`OP_EQUIV_SAT`) followed by `OP_OUTPUT_SAT`.

#include "cec_cdcl.hpp"
#include "cec_sim_cut.hpp"
#include "cec_sweep_core.hpp"
#include "cec_wire.hpp"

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

struct SweepConfig {
  std::string prob_path;
  std::string hints_path;
  std::string mode = "fraig";  // fraig | mono | empty
  uint64_t seed = 0x5EED2026ULL;
  uint64_t merge_budget = 4000ULL;
  uint64_t out_budget = 200000ULL;
  uint32_t sim_words = 8u;
  uint32_t sim_max_cut = kCecSimMaxCut;
  uint32_t kitten_tick_cap = 0u;
  uint32_t cut_limit = 8192u;
  bool quiet = false;
};

inline uint32_t equiv_sat_flags(uint32_t tick_cap, bool ref_is_orig) {
  const uint32_t cap = std::min(tick_cap, 1048576u);
  return (cap << 1) | (ref_is_orig ? 1u : 0u);
}

bool run_sweeper(const CecProb& prob, const SweepConfig& cfg, Ceh2Writer& writer,
                 std::string& status_out, uint32_t& merges_out) {
  merges_out = 0;
  if (cfg.mode == "empty") {
    status_out = "EMPTY";
    return true;
  }

  std::vector<uint64_t> orig_sim;
  std::vector<uint32_t> cex_words;
  if (run_initial_sim(prob, cfg.sim_words, cfg.seed, orig_sim, cex_words)) {
    writer.add_cex_pi(cex_words);
    status_out = "SAT_SIM";
    return true;
  }

  constexpr uint32_t kBaseWords = 6u;
  const uint32_t use_words = std::min(cfg.sim_words, kBaseWords);
  const uint32_t orig_len = prob.orig_len();
  WorkingAig waig(prob.n_pi, prob.n_gates + 4u * prob.n_out);
  std::vector<uint32_t> subst(orig_len, 0u);
  for (uint32_t i = 1u; i <= prob.n_pi; ++i) {
    subst[i] = 2u * i;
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

  auto append_new_sim = [&](uint32_t nid, uint32_t l, uint32_t r) {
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
  SimCutScratch sim_scratch;
  uint32_t cur = prob.n_pi + 1u;
  const bool do_fraig = (cfg.mode == "fraig");
  const uint32_t sat_flags = equiv_sat_flags(cfg.kitten_tick_cap, false);

  for (uint32_t g = prob.n_pi + 1u; g < orig_len; ++g) {
    const auto [l0, l1] = prob.gates[g - (prob.n_pi + 1u)];
    const uint32_t s0 = subst[l0 >> 1] ^ (l0 & 1u);
    const uint32_t s1 = subst[l1 >> 1] ^ (l1 & 1u);
    bool created = false;
    const uint32_t t_w = waig.mk_and(s0, s1, &created);
    subst[g] = t_w;
    if (created) {
      append_new_sim(t_w >> 1, s0, s1);
    }

    if (!do_fraig) continue;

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
      if (cex_mask != 0ULL && t_cex != cex_val(r_w)) {
        continue;
      }
      if (cfg.sim_max_cut > 0u) {
        const auto sim_res =
            verify_equiv_sim(waig, sim_scratch, t_w, r_w, cfg.sim_max_cut);
        if (sim_res.status == SimCutStatus::Proved) {
          if (cur < g + 1u) {
            writer.add_strash(g + 1u);
            cur = g + 1u;
          }
          writer.add_equiv_sim(g, r_w, 0u, sim_res.cut_nodes, sim_res.cone_nodes);
          subst[g] = r_w;
          ++merges_out;
          merged = true;
          break;
        }
        if (sim_res.status == SimCutStatus::CexPi) {
          if (verify_cex_on_orig(prob, sim_res.pi_bits)) {
            writer.clear();
            writer.add_cex_pi(pack_pi_cex(prob.n_pi, sim_res.pi_bits));
            status_out = "SAT_SWEEP";
            return true;
          }
          record_pi_cex(sim_res.pi_bits);
          continue;
        }
      }
      auto res = verify_equiv_sat(waig, scratch, t_w, r_w,
                                  cfg.cut_limit, cfg.merge_budget);
      if (res.status == SatStatus::Unsat) {
        if (cur < g + 1u) {
          writer.add_strash(g + 1u);
          cur = g + 1u;
        }
        writer.add_equiv_sat(g, r_w, sat_flags, res.cone);
        subst[g] = r_w;
        ++merges_out;
        merged = true;
        break;
      }
      if (res.status == SatStatus::Sat && res.has_cex) {
        if (verify_cex_on_orig(prob, res.pi_bits)) {
          writer.clear();
          writer.add_cex_pi(pack_pi_cex(prob.n_pi, res.pi_bits));
          status_out = "SAT_SWEEP";
          return true;
        }
        record_pi_cex(res.pi_bits);
      }
    }
    if (!merged && bucket.size() < 16u) {
      bucket.push_back(t_w ^ t_pol);
    }
  }

  if (cur < orig_len) {
    writer.add_strash(orig_len);
    cur = orig_len;
  }

  // Per-compare-point discharge before final OUTPUT_SAT.
  if (do_fraig) {
    for (const auto [ol, or_] : prob.outs) {
      const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
      const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
      if (nl == nr) continue;
      if (cfg.sim_max_cut > 0u) {
        const auto sim_res =
            verify_equiv_sim(waig, sim_scratch, nl, nr, cfg.sim_max_cut);
        if (sim_res.status == SimCutStatus::CexPi) {
          if (verify_cex_on_orig(prob, sim_res.pi_bits)) {
            writer.clear();
            writer.add_cex_pi(pack_pi_cex(prob.n_pi, sim_res.pi_bits));
            status_out = "SAT_OUTPUT";
            return true;
          }
        } else if (sim_res.status == SimCutStatus::Proved) {
          if ((ol >> 1) > prob.n_pi) {
            const uint32_t tgt = ol >> 1;
            const uint32_t rw = nr ^ (ol & 1u);
            writer.add_equiv_sim(tgt, rw, 0u, sim_res.cut_nodes, sim_res.cone_nodes);
            subst[tgt] = rw;
            ++merges_out;
            continue;
          } else if ((or_ >> 1) > prob.n_pi) {
            const uint32_t tgt = or_ >> 1;
            const uint32_t rw = nl ^ (or_ & 1u);
            writer.add_equiv_sim(tgt, rw, 0u, sim_res.cut_nodes, sim_res.cone_nodes);
            subst[tgt] = rw;
            ++merges_out;
            continue;
          }
        }
      }
      auto res = verify_equiv_sat(waig, scratch, nl, nr,
                                  cfg.cut_limit, cfg.out_budget);
      if (res.status == SatStatus::Sat && res.has_cex) {
        if (verify_cex_on_orig(prob, res.pi_bits)) {
          writer.clear();
          writer.add_cex_pi(pack_pi_cex(prob.n_pi, res.pi_bits));
          status_out = "SAT_OUTPUT";
          return true;
        }
      } else if (res.status == SatStatus::Unsat) {
        if ((ol >> 1) > prob.n_pi) {
          const uint32_t tgt = ol >> 1;
          const uint32_t rw = nr ^ (ol & 1u);
          writer.add_equiv_sat(tgt, rw, sat_flags, res.cone);
          subst[tgt] = rw;
          ++merges_out;
        } else if ((or_ >> 1) > prob.n_pi) {
          const uint32_t tgt = or_ >> 1;
          const uint32_t rw = nl ^ (or_ & 1u);
          writer.add_equiv_sat(tgt, rw, sat_flags, res.cone);
          subst[tgt] = rw;
          ++merges_out;
        }
      }
    }
  }

  // Exact replay of `cec_fold_miter_xor`.
  uint32_t acc = 0u;
  for (const auto [ol, or_] : prob.outs) {
    const uint32_t nl = subst[ol >> 1] ^ (ol & 1u);
    const uint32_t nr = subst[or_ >> 1] ^ (or_ & 1u);
    const uint32_t x = waig.aig_xor(nl, nr);
    acc = waig.aig_or(acc, x);
  }
  if (acc == 0u) {
    writer.add_output_sat({});
    status_out = "UNSAT_STRASH";
    return true;
  }

  std::vector<uint32_t> out_cone;
  bool dummy_cut = false;
  scratch.extract(waig, acc, 0u, /*stop_shared=*/false, 0u, out_cone, dummy_cut);
  auto final_res = solve_cone_with_core(waig, scratch, out_cone, acc, 0u,
                                        false, cfg.out_budget);
  if (final_res.status == SatStatus::Sat && final_res.has_cex) {
    if (verify_cex_on_orig(prob, final_res.pi_bits)) {
      writer.clear();
      writer.add_cex_pi(pack_pi_cex(prob.n_pi, final_res.pi_bits));
      status_out = "SAT_FINAL";
      return true;
    }
  }
  if (final_res.status == SatStatus::Unsat) {
    writer.add_output_sat(final_res.cone);
    status_out = "UNSAT_SAT";
    return true;
  }

  writer.add_output_sat(out_cone);
  status_out = "UNKNOWN";
  return true;
}

void print_usage() {
  std::cerr << "usage: cec_sweep_gen <problem.cec2> <hints.ceh2> "
            << "[--mode fraig|mono|empty] [--seed N] [--sim-words N] "
            << "[--sim-max-cut N] [--kitten-tick-cap N] "
            << "[--merge-budget N] [--out-budget N] [-q|--quiet]\n";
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
  SweepConfig cfg;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "-h" || arg == "--help") {
      print_usage();
      return 0;
    } else if (arg == "-q" || arg == "--quiet") {
      cfg.quiet = true;
    } else if (arg == "--mode" && i + 1 < argc) {
      cfg.mode = argv[++i];
      if (cfg.mode != "fraig" && cfg.mode != "mono" && cfg.mode != "empty") {
        std::cerr << "cec_sweep_gen: unknown --mode '" << cfg.mode << "'\n";
        print_usage();
        return 2;
      }
    } else if (arg == "--seed" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.seed)) {
        std::cerr << "cec_sweep_gen: invalid --seed\n";
        return 2;
      }
    } else if (arg == "--sim-words" && i + 1 < argc) {
      uint64_t sw = 0;
      if (!parse_u64_arg(argv[++i], sw) || sw == 0 || sw > 1024ULL) {
        std::cerr << "cec_sweep_gen: --sim-words expects integer in [1, 1024]\n";
        return 2;
      }
      cfg.sim_words = static_cast<uint32_t>(sw);
    } else if (arg == "--sim-max-cut" && i + 1 < argc) {
      uint64_t mc = 0;
      if (!parse_u64_arg(argv[++i], mc) || mc > kCecSimMaxCut) {
        std::cerr << "cec_sweep_gen: --sim-max-cut expects integer in [0, 12]\n";
        return 2;
      }
      cfg.sim_max_cut = static_cast<uint32_t>(mc);
    } else if (arg == "--kitten-tick-cap" && i + 1 < argc) {
      uint64_t tc = 0;
      if (!parse_u64_arg(argv[++i], tc) || tc > 1048576ULL) {
        std::cerr << "cec_sweep_gen: --kitten-tick-cap expects integer in [0, 1048576]\n";
        return 2;
      }
      cfg.kitten_tick_cap = static_cast<uint32_t>(tc);
    } else if (arg == "--merge-budget" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.merge_budget)) {
        std::cerr << "cec_sweep_gen: invalid --merge-budget\n";
        return 2;
      }
    } else if (arg == "--out-budget" && i + 1 < argc) {
      if (!parse_u64_arg(argv[++i], cfg.out_budget)) {
        std::cerr << "cec_sweep_gen: invalid --out-budget\n";
        return 2;
      }
    } else if (!arg.empty() && arg[0] == '-') {
      std::cerr << "cec_sweep_gen: unknown option " << arg << "\n";
      print_usage();
      return 2;
    } else if (cfg.prob_path.empty()) {
      cfg.prob_path = arg;
    } else if (cfg.hints_path.empty()) {
      cfg.hints_path = arg;
    } else {
      std::cerr << "cec_sweep_gen: unexpected argument " << arg << "\n";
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
    std::string status;
    uint32_t merges = 0;
    run_sweeper(prob, cfg, writer, status, merges);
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
          "cec_sweep_gen: status=%s n_pi=%u n_gates=%u n_out=%u "
          "merges=%u ops=%u time_ms=%.2f\n",
          status.c_str(), prob.n_pi, prob.n_gates, prob.n_out,
          merges, writer.num_ops(), ms);
    }
  } catch (const std::exception& e) {
    std::cerr << "cec_sweep_gen: error: " << e.what() << "\n";
    return 1;
  }
  return 0;
}
