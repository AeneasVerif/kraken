#pragma once

#include "reduce.hpp"

#include <cstddef>
#include <cstdint>
#include <span>

namespace arisca {

struct StratEntry {
  StrategyConfig cfg;
  std::size_t max_terms{0};
  std::size_t max_steps{0};
  bool check_stall{false};
  bool use_tier{true};
  constexpr StratEntry(
      StrategyConfig c, std::size_t t, std::size_t s, bool cs, bool ut = true) noexcept
      : cfg(c), max_terms(t), max_steps(s), check_stall(cs), use_tier(ut) {}
};

enum class ScheduleTier : uint8_t {
  FastDefault,
  FastAdderQuick,
  FullDefaultW4,
  FastAdderTail,
  FullDefault,
  FullAdder,
  HeavyFallback,
};

[[nodiscard]] SolveOutcome run_portfolio_strategies(
    const RawAig& aig,
    const Circuit& circuit,
    const SolveConfig& cfg,
    uint32_t w,
    ScheduleTier tier,
    std::span<const StratEntry> strategies);

}  // namespace arisca
