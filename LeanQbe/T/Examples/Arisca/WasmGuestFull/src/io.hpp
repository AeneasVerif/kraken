#pragma once

#include "safe_annotations.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace arisca {

inline constexpr uint32_t RAW_AIG_MAGIC = 0x31474941U;  // "AIG1" in little-endian

enum class InputFormat : uint8_t {
  RawAig,
  Aig,
};

enum class SpecKind : uint32_t {
  UnsignedMul = 0,
  SignedMul = 1,
  Miter = 2,
};

[[nodiscard]] Expected<SpecKind, std::string> spec_kind_from_u32(uint32_t v);

[[nodiscard]] constexpr uint32_t spec_kind_as_u32(SpecKind s) noexcept {
  return static_cast<uint32_t>(s);
}

struct AndGate {
  uint32_t rhs0{0};
  uint32_t rhs1{0};

  [[nodiscard]] constexpr bool operator==(const AndGate&) const noexcept = default;
};

/// Normalized in-memory AIG (`node 0 = const false`, `1..=n_in` = PIs, `n_in+1..=maxvar` = ANDs).
/// `ands[k]` stores `(rhs0, rhs1)` for node `n_in + 1 + k`. Only topological acyclicity
/// `(rhs >> 1) < lhs_node` is required (not `rhs0 >= rhs1`).
struct RawAig {
  uint32_t n_in{0};
  std::vector<AndGate> ands;
  std::vector<uint32_t> outs;

  [[nodiscard]] uint32_t maxvar() const noexcept {
    return n_in + static_cast<uint32_t>(ands.size());
  }

  [[nodiscard]] uint32_t maxlit() const noexcept {
    return 2U * maxvar() + 1U;
  }

  [[nodiscard]] Expected<uint32_t, std::string> modulus_width(SpecKind spec) const;
};

/// Parse binary raw AIG stream (`[0x31474941, n_in, n_and, n_out]` + AoS `u64` gates + `u32` outs).
[[nodiscard]] Expected<RawAig, std::string> parse_raw_aig(std::span<const uint8_t> bytes);

/// Encode a `RawAig` into raw binary AIG bytes (`lo32 <= hi32` packed `u64` gates).
[[nodiscard]] Expected<std::vector<uint8_t>, std::string> encode_raw_aig(const RawAig& aig);

/// Parse binary AIGER `.aig` stream matching `Arisca/Src/Parse.lean`.
[[nodiscard]] Expected<RawAig, std::string> parse_aig(std::span<const uint8_t> bytes);

/// Encode a `RawAig` into binary AIGER `.aig` bytes (canonicalizing `rhs0 >= rhs1` per gate).
[[nodiscard]] Expected<std::vector<uint8_t>, std::string> encode_aig(const RawAig& aig);

}  // namespace arisca
