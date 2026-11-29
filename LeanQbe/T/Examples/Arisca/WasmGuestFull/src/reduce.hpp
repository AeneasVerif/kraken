#pragma once

#include "circuit.hpp"
#include "io.hpp"
#include "poly.hpp"
#include "safe_annotations.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace arisca {

class SplitMix64 {
 public:
  explicit constexpr SplitMix64(uint64_t seed) noexcept : state_(seed) {}

  [[nodiscard]] constexpr uint64_t next_u64() noexcept {
    state_ += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state_;
    z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31U);
  }

 private:
  uint64_t state_{0};
};

struct ArtOp {
  enum class Kind : uint8_t {
    Subst,
    Flip,
  };

  Kind kind{Kind::Subst};
  VarId var{0};

  [[nodiscard]] static constexpr ArtOp subst(VarId v) noexcept { return ArtOp{Kind::Subst, v}; }
  [[nodiscard]] static constexpr ArtOp flip(VarId v) noexcept { return ArtOp{Kind::Flip, v}; }
};

struct ArtCone {
  VarId root{0};
  std::vector<VarId> ops;
};

enum class ReductionMode : uint8_t {
  Heuristic,
  Bfs,
  Dfs,
  MaxId,
};

[[nodiscard]] constexpr const char* reduction_mode_name(ReductionMode m) noexcept {
  switch (m) {
    case ReductionMode::Heuristic:
      return "Heuristic";
    case ReductionMode::Bfs:
      return "Bfs";
    case ReductionMode::Dfs:
      return "Dfs";
    case ReductionMode::MaxId:
      return "MaxId";
  }
  return "Unknown";
}

enum class ConeExpansion : uint8_t {
  None,
  Low,
  Medium,
  High,
};

[[nodiscard]] constexpr uint8_t cone_expansion_threshold(ConeExpansion ce) noexcept {
  switch (ce) {
    case ConeExpansion::None:
      return 10;
    case ConeExpansion::Low:
      return 9;
    case ConeExpansion::Medium:
      return 5;
    case ConeExpansion::High:
      return 0;
  }
  return 10;
}

[[nodiscard]] constexpr const char* cone_expansion_name(ConeExpansion ce) noexcept {
  switch (ce) {
    case ConeExpansion::None:
      return "None";
    case ConeExpansion::Low:
      return "Low";
    case ConeExpansion::Medium:
      return "Medium";
    case ConeExpansion::High:
      return "High";
  }
  return "Unknown";
}

struct StrategyConfig {
  ReductionMode mode{ReductionMode::Heuristic};
  ConeExpansion cone_expansion{ConeExpansion::Medium};
  bool flip{false};
  bool delay{false};
  uint32_t max_ratio_milli{10};
};

struct SolveConfig {
  SpecKind spec{SpecKind::Miter};
  uint64_t deadline_ms{10'000};
  std::size_t max_terms{1'000'000};
  std::size_t max_steps{2'000'000};
  std::size_t threads{1};
};

enum class SolveStatus : uint8_t {
  Ok,
  Timeout,
  Limit,
  NonZero,
};

[[nodiscard]] constexpr const char* solve_status_as_str(SolveStatus s) noexcept {
  switch (s) {
    case SolveStatus::Ok:
      return "ok";
    case SolveStatus::Timeout:
      return "timeout";
    case SolveStatus::Limit:
      return "limit";
    case SolveStatus::NonZero:
      return "nonzero";
  }
  return "error";
}

[[nodiscard]] constexpr int solve_status_exit_code(SolveStatus s) noexcept {
  switch (s) {
    case SolveStatus::Ok:
      return 0;
    case SolveStatus::Timeout:
    case SolveStatus::Limit:
      return 1;
    case SolveStatus::NonZero:
      return 2;
  }
  return 3;
}

struct SolveOutcome {
  SolveStatus status{SolveStatus::Timeout};
  std::vector<uint8_t> art_bytes;
  std::size_t max_terms{0};
  std::size_t steps{0};
  uint64_t search_ms{0};
};

/// Fast 256-pattern `SplitMix64` simulation check (all-0, all-1, and 254 random patterns).
[[nodiscard]] bool sim_finds_cex(const RawAig& aig, SpecKind spec);

/// Assign negative `VarId`s to `Gate::HalfAdder` outputs so `(carry, sum)` pairs cancel cleanly.
[[nodiscard]] std::vector<VarId> init_vars(const Circuit& circuit);

/// Solve a parsed `RawAig` and emit an `ART v1.5` binary certificate on success.
[[nodiscard]] SolveOutcome solve_aig(const RawAig& aig, const SolveConfig& cfg);

}  // namespace arisca
