#include "reduce_driver.hpp"

#include "art_emit.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#if defined(__wasm32__)
extern "C" {
void arisca_wasm_arena_ctl(uint32_t op) noexcept;
}
#endif

namespace arisca {
namespace {

[[nodiscard]] ARISCA_NOINLINE std::vector<StratEntry> build_miter_schedule(
    const SolveConfig& cfg,
    ScheduleTier tier) {
  if (tier == ScheduleTier::FastDefault) {
    const std::size_t cap30k = std::min<std::size_t>(cfg.max_terms, 30'000U);
    const std::size_t cap60k = std::min<std::size_t>(cfg.max_terms, 60'000U);
    const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 45'000U);
    const std::size_t nt_steps = std::min<std::size_t>(cfg.max_steps, 90'000U);
    return {
        {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
        {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
        {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cap60k, nt_steps, true, false},
        {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, cap30k, s1_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cap30k, s1_steps, true},
    };
  }
  if (tier == ScheduleTier::FastAdderQuick) {
    const std::size_t s1_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
    const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
    return {
        {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},
        {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s1_terms, s1_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s1_terms, s1_steps, true},
    };
  }
  if (tier == ScheduleTier::FullDefaultW4) {
    const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
    return {
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, cfg.max_terms, s2_steps, true},
    };
  }
  if (tier == ScheduleTier::FastAdderTail) {
    const std::size_t fa_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
    const std::size_t fa_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
    return {
        {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, fa_terms, fa_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, fa_terms, fa_steps, true},
    };
  }
  if (tier == ScheduleTier::FullDefault) {
    const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
    return {
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cfg.max_terms, s2_steps, true, false},
        {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Low, true, false, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
    };
  }
  if (tier == ScheduleTier::FullAdder) {
    const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
    return {
        {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, cfg.max_terms, s2_steps, true},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, cfg.max_terms, s2_steps, true},
    };
  }
  const std::size_t h_terms = cfg.max_terms;
  const std::size_t h_steps =
      cfg.cap_heavy_fallback ? cfg.max_steps : std::max<std::size_t>(cfg.max_steps, 4'000'000U);
  return {
      {{ReductionMode::Heuristic, ConeExpansion::Low, true, false, 10U}, h_terms, h_steps, false},
      {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, h_terms, h_steps, false},
      {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 50U}, h_terms, h_steps, false},
      {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},
      {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},
  };
}

[[nodiscard]] ARISCA_NOINLINE std::vector<StratEntry> build_mul_schedule(
    const SolveConfig& cfg,
    ScheduleTier tier) {
  const std::size_t s1_terms = std::min<std::size_t>(cfg.max_terms, 100'000U);
  const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 90'000U);
  const std::size_t fa_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
  const std::size_t fa_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
  const std::size_t s2_terms = cfg.max_terms;
  const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);

  switch (tier) {
    case ScheduleTier::FastDefault:
      return {
          // Stage 1: Fast screen (100k terms / 90k steps / stall-bail, cone cap 8192 for -cl & bp-cn-bc)
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s1_terms, s1_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s1_terms, s1_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s1_terms, s1_steps, true},       // W8
      };
    case ScheduleTier::FastAdderQuick:
      // Paper -e adder fast workers (solves sp-cn-csf, bp-cn-csv in seconds without delaying bp16).
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, fa_terms, fa_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, fa_terms, fa_steps, true},      // W3
      };
    case ScheduleTier::FullDefaultW4:
      // Stage-2 W4 solves 24/36 bp16-* quickly before slow delay=true -e adder workers run.
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, s2_terms, s2_steps, true},     // W4
      };
    case ScheduleTier::FastAdderTail:
      // Remaining -e adder fast workers (solves bp-cn-csf & sp-cwt-csf before Stage-2 Medium/Delay).
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, fa_terms, fa_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, fa_terms, fa_steps, true},       // W8
      };
    case ScheduleTier::FullDefault:
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s2_terms, s2_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s2_terms, s2_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::Medium, true, false, 10U}, s2_terms, s2_steps, true},    // W2
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, s2_terms, s2_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s2_terms, s2_steps, true},       // W8
      };
    case ScheduleTier::FullAdder:
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s2_terms, s2_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s2_terms, s2_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::Medium, true, false, 10U}, s2_terms, s2_steps, true},    // W2
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, s2_terms, s2_steps, true},     // W4
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, s2_terms, s2_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s2_terms, s2_steps, true},       // W8
      };
    case ScheduleTier::HeavyFallback: {
      const std::size_t h_terms = cfg.max_terms;
      const std::size_t h_steps = std::max<std::size_t>(cfg.max_steps, 4'000'000U);
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, h_terms, h_steps, false},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, h_terms, h_steps, false},     // W4
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, h_terms, h_steps, false},       // W8
      };
    }
  }
  return {};
}

[[nodiscard]] ARISCA_NOINLINE std::vector<StratEntry> build_schedule(
    const SolveConfig& cfg,
    ScheduleTier tier) {
  if (cfg.spec == SpecKind::Miter) {
    return build_miter_schedule(cfg, tier);
  }
  return build_mul_schedule(cfg, tier);
}

[[nodiscard]] ARISCA_NOINLINE std::vector<std::array<uint64_t, 4>> sim_eval_aig(
    const RawAig& aig) {
  const std::size_t maxvar = static_cast<std::size_t>(aig.maxvar());
  SplitMix64 rng(0x9E3779B97F4A7C15ULL);
  std::vector<std::array<uint64_t, 4>> vals(
      maxvar + 1U, std::array<uint64_t, 4>{0ULL, 0ULL, 0ULL, 0ULL});
  for (std::size_t v = 1U; v <= static_cast<std::size_t>(aig.n_in); ++v) {
    vals[v][0] = (rng.next_u64() & ~uint64_t{3}) | uint64_t{2};
    vals[v][1] = rng.next_u64();
    vals[v][2] = rng.next_u64();
    vals[v][3] = rng.next_u64();
  }
  for (std::size_t k = 0U; k < aig.ands.size(); ++k) {
    const AndGate& g = aig.ands[k];
    const auto& a = vals[static_cast<std::size_t>(g.rhs0 >> 1U)];
    const auto& b = vals[static_cast<std::size_t>(g.rhs1 >> 1U)];
    const bool na = (g.rhs0 & 1U) != 0U;
    const bool nb = (g.rhs1 & 1U) != 0U;
    std::array<uint64_t, 4> out{};
    for (std::size_t lane = 0U; lane < 4U; ++lane) {
      const uint64_t va = na ? ~a[lane] : a[lane];
      const uint64_t vb = nb ? ~b[lane] : b[lane];
      out[lane] = va & vb;
    }
    vals[static_cast<std::size_t>(aig.n_in) + 1U + k] = out;
  }
  return vals;
}

struct SimCheckReq {
  const RawAig& aig;
  std::span<const std::array<uint64_t, 4>> vals;
  std::size_t w{0};
  u128 mask{0};
  SpecKind spec{SpecKind::UnsignedMul};
};

[[nodiscard]] ARISCA_NOINLINE bool sim_check_miter(const SimCheckReq& req) {
  const RawAig& aig = req.aig;
  const auto vals = req.vals;
  const std::size_t w = req.w;
  for (std::size_t j = 0U; j < w; ++j) {
    const uint32_t la = aig.outs[j];
    const uint32_t lb = aig.outs[w + j];
    const auto& va = vals[static_cast<std::size_t>(la >> 1U)];
    const auto& vb = vals[static_cast<std::size_t>(lb >> 1U)];
    const uint64_t flip = ((la ^ lb) & 1U) != 0U ? ~uint64_t{0} : uint64_t{0};
    for (std::size_t lane = 0U; lane < 4U; ++lane) {
      if ((va[lane] ^ vb[lane] ^ flip) != 0ULL) {
        return true;
      }
    }
  }
  return false;
}

[[nodiscard]] ARISCA_NOINLINE bool sim_check_mul(const SimCheckReq& req) {
  const RawAig& aig = req.aig;
  const auto vals = req.vals;
  const std::size_t w = req.w;
  const u128 mask = req.mask;
  const std::size_t n = static_cast<std::size_t>(aig.n_in / 2U);
  const bool is_signed = (req.spec == SpecKind::SignedMul);
  const u128 sign_ext =
      (n > 0U && n < 128U) ? ~((u128{1} << n) - u128{1}) : u128{0};
  for (std::size_t lane = 0U; lane < 4U; ++lane) {
    for (std::size_t bit = 0U; bit < 64U; ++bit) {
      u128 a_val = 0;
      u128 b_val = 0;
      for (std::size_t i = 0U; i < n; ++i) {
        const u128 ba = static_cast<u128>((vals[1U + i][lane] >> bit) & 1ULL);
        const u128 bb = static_cast<u128>((vals[1U + n + i][lane] >> bit) & 1ULL);
        a_val |= ba << i;
        b_val |= bb << i;
      }
      if (is_signed && n > 0U && n < 128U) {
        if (((a_val >> (n - 1U)) & u128{1}) != 0) {
          a_val |= sign_ext;
        }
        if (((b_val >> (n - 1U)) & u128{1}) != 0) {
          b_val |= sign_ext;
        }
      }
      u128 out_val = 0;
      for (std::size_t j = 0U; j < w; ++j) {
        const uint32_t lit = aig.outs[j];
        const uint64_t bv = ((vals[static_cast<std::size_t>(lit >> 1U)][lane] >> bit) ^
                             static_cast<uint64_t>(lit & 1U)) &
                            1ULL;
        out_val |= static_cast<u128>(bv) << j;
      }
      u128 exp = 0;
      mul_u128_into(exp, a_val, b_val);
      if (((out_val ^ exp) & mask) != 0) {
        return true;
      }
    }
  }
  return false;
}

[[nodiscard]] inline Circuit build_and_extract_circuit(
    const RawAig& aig,
    SpecKind spec,
    std::span<const ExtractPass> passes) {
  Circuit circuit = Circuit::from_raw_aig(aig, spec);
  circuit.fixup_outputs_for_art(aig, spec);
  circuit = circuit.apply_extractions(passes);
  circuit.fixup_outputs_for_art(aig, spec);
  return circuit;
}

[[nodiscard]] ARISCA_NOINLINE SolveOutcome run_extract_tier(
    const RawAig& aig,
    const SolveConfig& cfg,
    uint32_t w,
    std::span<const ExtractPass> passes,
    ScheduleTier tier) {
  const std::vector<StratEntry> strategies = build_schedule(cfg, tier);
  if (strategies.empty()) {
    return SolveOutcome{SolveStatus::Limit, {}, 0U, 0U, 0ULL};
  }
  const Circuit circuit = build_and_extract_circuit(aig, cfg.spec, passes);
  return run_portfolio_strategies(aig, circuit, cfg, w, tier, strategies);
}

inline void merge_outcome_stats(
    std::size_t& max_terms_seen,
    std::size_t& total_steps,
    SolveOutcome& out) {
  max_terms_seen = std::max(max_terms_seen, out.max_terms);
  total_steps += out.steps;
  out.max_terms = max_terms_seen;
  out.steps = total_steps;
}

[[nodiscard]] ARISCA_NOINLINE bool check_trivial_equal_miter(
    const RawAig& aig,
    uint32_t w) {
  const std::size_t wu = static_cast<std::size_t>(w);
  for (std::size_t j = 0U; j < wu; ++j) {
    if (aig.outs[j] != aig.outs[wu + j]) {
      return false;
    }
  }
  return true;
}

struct TierSpec {
  std::span<const ExtractPass> passes;
  ScheduleTier tier;
  bool heavy;
  bool miter_only;
};

[[nodiscard]] ARISCA_NOINLINE bool run_tier_list(
    const RawAig& aig,
    const SolveConfig& cfg,
    const SolveConfig& heavy_cfg,
    uint32_t w,
    std::span<const TierSpec> list,
    bool first_no_reset,
    std::size_t& max_terms_seen,
    std::size_t& total_steps,
    SolveOutcome& out) {
  for (std::size_t i = 0U; i < list.size(); ++i) {
    const TierSpec& ts = list[i];
    if (ts.miter_only && cfg.spec != SpecKind::Miter) {
      continue;
    }
    if (!first_no_reset || i > 0U) {
#if defined(__wasm32__)
      arisca_wasm_arena_ctl(3U);
#endif
    }
    out = run_extract_tier(aig, ts.heavy ? heavy_cfg : cfg, w, ts.passes, ts.tier);
    merge_outcome_stats(max_terms_seen, total_steps, out);
    if (out.status == SolveStatus::Ok || out.status == SolveStatus::NonZero) {
      return true;
    }
  }
  return false;
}

}  // namespace

ARISCA_NOINLINE bool sim_finds_cex(const RawAig& aig, SpecKind spec) {
  const auto w_exp = aig.modulus_width(spec);
  if (!w_exp.has_value()) {
    return false;
  }
  const std::size_t w = static_cast<std::size_t>(w_exp.value());
  const u128 mask = coeff_mask(static_cast<uint32_t>(w));
  const auto vals = sim_eval_aig(aig);
  const SimCheckReq req{aig, vals, w, mask, spec};
  if (spec == SpecKind::Miter) {
    return sim_check_miter(req);
  }
  return sim_check_mul(req);
}

SolveOutcome solve_aig(const RawAig& aig, const SolveConfig& cfg) {
  const auto w_exp = aig.modulus_width(cfg.spec);
  if (!w_exp.has_value()) {
    return SolveOutcome{SolveStatus::NonZero, {}, 0U, 0U, 0ULL};
  }
  const uint32_t w = *w_exp;

  // Fast structural miter check (`outA == outB` everywhere -> zero-gate ART).
  if (cfg.spec == SpecKind::Miter && check_trivial_equal_miter(aig, w)) {
    return SolveOutcome{
        SolveStatus::Ok,
        emit_trivial_miter_art(aig),
        0U,
        0U,
        0ULL,
    };
  }

  // Fast deterministic 256-bit simulation pre-filter (< 1 ms on counterexamples).
  if (sim_finds_cex(aig, cfg.spec)) {
    return SolveOutcome{
        SolveStatus::NonZero,
        {},
        0U,
        0U,
        0ULL,
    };
  }

  constexpr std::array<ExtractPass, 4> kDefaultPasses = {
      ExtractPass::Adder,
      ExtractPass::Xor3,
      ExtractPass::Maj,
      ExtractPass::Xor,
  };
  constexpr std::array<ExtractPass, 1> kAdderPasses = {
      ExtractPass::Adder,
  };
  constexpr std::array<ExtractPass, 1> kAdderDeepPasses = {
      ExtractPass::AdderDeep,
  };
  constexpr std::array<ExtractPass, 1> kAdderLut4Passes = {
      ExtractPass::AdderLut4,
  };

  const std::array<TierSpec, 10> kTiers = {{
      {kDefaultPasses, ScheduleTier::FastDefault, false, false},
      {kDefaultPasses, ScheduleTier::FullDefaultW4, false, false},
      {kAdderPasses, ScheduleTier::FastAdderQuick, false, false},
      {kAdderLut4Passes, ScheduleTier::FastAdderQuick, false, false},
      {kAdderPasses, ScheduleTier::FastAdderTail, false, false},
      {kDefaultPasses, ScheduleTier::FullDefault, false, false},
      {kAdderPasses, ScheduleTier::FullAdder, false, false},
      {kAdderDeepPasses, ScheduleTier::FullAdder, false, false},
      {kAdderLut4Passes, ScheduleTier::FullAdder, false, false},
      {kAdderDeepPasses, ScheduleTier::HeavyFallback, true, false},
  }};
  const std::array<TierSpec, 2> kHeavyTail = {{
      {kAdderLut4Passes, ScheduleTier::HeavyFallback, true, false},
      {kDefaultPasses, ScheduleTier::HeavyFallback, true, false},
  }};

  SolveConfig heavy_cfg = cfg;
  if (!cfg.cap_heavy_fallback && cfg.max_terms == 1'000'000U) {
#if defined(__wasm32__)
    heavy_cfg.max_terms = std::max<std::size_t>(cfg.max_terms, 4'500'000U);
#else
    heavy_cfg.max_terms = std::max<std::size_t>(cfg.max_terms, 8'000'000U);
#endif
    heavy_cfg.max_steps = std::max<std::size_t>(cfg.max_steps, 4'000'000U);
  }

  std::size_t max_terms_seen = 0U;
  std::size_t total_steps = 0U;
  SolveOutcome out{SolveStatus::Limit, {}, 0U, 0U, 0ULL};
  if (run_tier_list(aig, cfg, heavy_cfg, w, kTiers, true, max_terms_seen, total_steps, out)) {
    return out;
  }
  (void)run_tier_list(aig, cfg, heavy_cfg, w, kHeavyTail, false, max_terms_seen, total_steps, out);
  return out;
}

}  // namespace arisca
