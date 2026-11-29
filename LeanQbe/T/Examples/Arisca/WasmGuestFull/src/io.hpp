#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace arisca {

inline constexpr uint32_t RAW_AIG_MAGIC = 0x31474941U;  // "AIG1" in little-endian

enum class SpecKind : uint32_t {
  UnsignedMul = 0,
  SignedMul = 1,
  Miter = 2,
};

[[nodiscard]] constexpr uint32_t spec_kind_as_u32(SpecKind s) noexcept {
  return static_cast<uint32_t>(s);
}

struct AndGate {
  uint32_t rhs0{0};
  uint32_t rhs1{0};

  [[nodiscard]] constexpr bool operator==(const AndGate&) const noexcept = default;
};

/// Normalized in-memory AIG (`node 0 = const false`, `1..=n_in` = PIs, `n_in+1..=maxvar` = ANDs).
/// `ands[k]` stores `(rhs0, rhs1)` for node `n_in + 1 + k`.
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

  [[nodiscard]] std::optional<uint32_t> modulus_width(SpecKind spec) const noexcept {
    const std::size_t n_out = outs.size();
    switch (spec) {
      case SpecKind::UnsignedMul:
      case SpecKind::SignedMul:
        if (n_in < 2U || (n_in & 1U) != 0U || n_out == 0U || n_out > 128U) {
          return std::nullopt;
        }
        return static_cast<uint32_t>(n_out);
      case SpecKind::Miter:
        if (n_out < 2U || (n_out & 1U) != 0U || n_out > 256U) {
          return std::nullopt;
        }
        return static_cast<uint32_t>(n_out / 2U);
    }
    return std::nullopt;
  }
};

}  // namespace arisca
