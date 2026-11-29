#pragma once

#include "circuit.hpp"
#include "io.hpp"
#include "poly.hpp"
#include "reduce.hpp"
#include "safe_annotations.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace arisca {

inline constexpr uint32_t AR_ART_MAGIC = 0x31545241U;  // "ART1"
inline constexpr uint32_t AR_NONE = 0xFFFFFFFFU;
inline constexpr std::size_t AR_TT_MAX_AND = 64;
inline constexpr std::size_t AR_TT_STK = 160;

struct LeafVal {
  uint32_t node{0};
  uint64_t mask{0};
};

/// Exact mirror of `ar_ttsim` in `Arisca/Src/Driver.lean` (64-AND memo, 160-entry explicit stack).
[[nodiscard]] std::optional<uint64_t> ar_ttsim_exact(
    const RawAig& aig,
    uint32_t lit,
    std::span<const LeafVal> leaves,
    uint64_t all);

/// Emit a minimal zero-gate `ART v1.5` certificate when `spec == Miter` and `outA == outB`.
[[nodiscard]] std::vector<uint8_t> emit_trivial_miter_art(const RawAig& aig);

/// Emit an `ART v1.5` binary certificate for an extracted circuit and recorded proof operations.
[[nodiscard]] Expected<std::vector<uint8_t>, std::string> emit_art(
    const RawAig& aig,
    SpecKind spec,
    const Circuit& circuit,
    std::span<const ArtCone> art_cones,
    std::span<const ArtOp> art_ops);

}  // namespace arisca
