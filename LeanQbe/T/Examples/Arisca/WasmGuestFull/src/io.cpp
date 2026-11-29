#include "io.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace arisca {
namespace {

[[nodiscard]] std::string hex_u32(uint32_t v, std::size_t min_digits) {
  static constexpr std::array<char, 16> kHex = {
      '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  std::string rev;
  rev.reserve(8U);
  uint32_t x = v;
  do {
    rev.push_back(kHex[static_cast<std::size_t>(x & 0xFU)]);
    x >>= 4U;
  } while (x != 0U || rev.size() < min_digits);
  std::reverse(rev.begin(), rev.end());
  return rev;
}

[[nodiscard]] constexpr std::optional<uint64_t> checked_mul_u64(uint64_t a, uint64_t b) noexcept {
  if (a != 0ULL && b > std::numeric_limits<uint64_t>::max() / a) {
    return std::nullopt;
  }
  return a * b;
}

[[nodiscard]] constexpr std::optional<uint64_t> checked_add_u64(uint64_t a, uint64_t b) noexcept {
  if (b > std::numeric_limits<uint64_t>::max() - a) {
    return std::nullopt;
  }
  return a + b;
}

[[nodiscard]] constexpr std::optional<std::size_t> checked_mul_size(
    std::size_t a,
    std::size_t b) noexcept {
  if (a != 0U && b > std::numeric_limits<std::size_t>::max() / a) {
    return std::nullopt;
  }
  return a * b;
}

[[nodiscard]] constexpr std::optional<std::size_t> checked_add_size(
    std::size_t a,
    std::size_t b) noexcept {
  if (b > std::numeric_limits<std::size_t>::max() - a) {
    return std::nullopt;
  }
  return a + b;
}

[[nodiscard]] std::optional<uint64_t> read_u64_le_at_byte(
    std::span<const uint8_t> bytes,
    std::size_t byte_off) noexcept {
  auto sub = checked_subspan(bytes, byte_off, 8U);
  if (!sub.has_value()) {
    return std::nullopt;
  }
  const auto s = *sub;
  return static_cast<uint64_t>(s[0]) |
         (static_cast<uint64_t>(s[1]) << 8U) |
         (static_cast<uint64_t>(s[2]) << 16U) |
         (static_cast<uint64_t>(s[3]) << 24U) |
         (static_cast<uint64_t>(s[4]) << 32U) |
         (static_cast<uint64_t>(s[5]) << 40U) |
         (static_cast<uint64_t>(s[6]) << 48U) |
         (static_cast<uint64_t>(s[7]) << 56U);
}

void append_u64_le(std::vector<uint8_t>& out, uint64_t v) {
  for (unsigned shift = 0U; shift < 64U; shift += 8U) {
    out.push_back(static_cast<uint8_t>((v >> shift) & 0xFFULL));
  }
}

[[nodiscard]] Expected<uint32_t, std::string> parse_u32_ascii(
    std::span<const uint8_t> b,
    std::size_t& pos) {
  uint64_t v = 0;
  uint32_t nd = 0;
  while (pos < b.size() && b[pos] >= static_cast<uint8_t>('0') &&
         b[pos] <= static_cast<uint8_t>('9')) {
    v = v * 10ULL + static_cast<uint64_t>(b[pos] - static_cast<uint8_t>('0'));
    ++nd;
    ++pos;
    if (nd > 10U || v > 0xFFFFFFFFULL) {
      return make_unexpected(std::string("AIGER header integer overflow"));
    }
  }
  if (nd == 0U) {
    return make_unexpected(std::string("expected ASCII decimal number in AIGER"));
  }
  return static_cast<uint32_t>(v);
}

[[nodiscard]] Expected<void, std::string> expect_byte(
    std::span<const uint8_t> b,
    std::size_t& pos,
    uint8_t expected) {
  if (pos >= b.size() || b[pos] != expected) {
    return make_unexpected(
        "unexpected byte in AIGER at offset " + std::to_string(pos) + " (expected 0x" +
        hex_u32(static_cast<uint32_t>(expected), 2U) + ")");
  }
  ++pos;
  return {};
}

[[nodiscard]] Expected<uint32_t, std::string> parse_aig_varint(
    std::span<const uint8_t> b,
    std::size_t& pos) {
  uint64_t x = 0;
  for (uint32_t i = 0; i < 5U; ++i) {
    if (pos >= b.size()) {
      return make_unexpected(std::string("unexpected EOF in AIGER delta stream"));
    }
    const uint8_t c = b[pos];
    ++pos;
    x |= static_cast<uint64_t>(c & 0x7FU) << (7U * i);
    if ((c & 0x80U) == 0U) {
      if (x > 0xFFFFFFFFULL) {
        return make_unexpected(std::string("AIGER delta varint overflow"));
      }
      return static_cast<uint32_t>(x);
    }
  }
  return make_unexpected(std::string("AIGER delta varint exceeds 5 bytes"));
}

void push_varint(std::vector<uint8_t>& buf, uint32_t x) {
  while (x >= 0x80U) {
    buf.push_back(static_cast<uint8_t>((x & 0x7FU) | 0x80U));
    x >>= 7U;
  }
  buf.push_back(static_cast<uint8_t>(x));
}

void append_ascii(std::vector<uint8_t>& out, const std::string& s) {
  for (char c : s) {
    out.push_back(static_cast<uint8_t>(static_cast<unsigned char>(c)));
  }
}

}  // namespace

Expected<SpecKind, std::string> spec_kind_from_u32(uint32_t v) {
  switch (v) {
    case 0:
      return SpecKind::UnsignedMul;
    case 1:
      return SpecKind::SignedMul;
    case 2:
      return SpecKind::Miter;
    default:
      return make_unexpected("unsupported --spec " + std::to_string(v) + " (expected 0, 1, or 2)");
  }
}

Expected<uint32_t, std::string> RawAig::modulus_width(SpecKind spec) const {
  const std::size_t n_out = outs.size();
  switch (spec) {
    case SpecKind::UnsignedMul:
    case SpecKind::SignedMul:
      if (n_in < 2U || (n_in & 1U) != 0U) {
        return make_unexpected(
            "spec=" + std::to_string(spec_kind_as_u32(spec)) +
            " requires even n_in >= 2, got n_in=" + std::to_string(n_in));
      }
      if (n_out == 0U || n_out > 128U) {
        return make_unexpected(
            "spec=" + std::to_string(spec_kind_as_u32(spec)) +
            " requires 1 <= n_out <= 128, got n_out=" + std::to_string(n_out));
      }
      return static_cast<uint32_t>(n_out);
    case SpecKind::Miter:
      if (n_out < 2U || (n_out & 1U) != 0U || n_out > 256U) {
        return make_unexpected(
            "spec=2 (SPEC_MITER) requires even 2 <= n_out <= 256, got n_out=" +
            std::to_string(n_out));
      }
      return static_cast<uint32_t>(n_out / 2U);
  }
  return make_unexpected(std::string("invalid SpecKind"));
}

Expected<RawAig, std::string> parse_raw_aig(std::span<const uint8_t> bytes) {
  if (bytes.size() < 16U || (bytes.size() & 3U) != 0U) {
    return make_unexpected(
        "raw AIG byte length " + std::to_string(bytes.size()) + " invalid (expected >= 16 and 4B-aligned)");
  }

  const auto magic_opt = rd_u32_le(bytes, 0U);
  const auto n_in_opt = rd_u32_le(bytes, 1U);
  const auto n_and_opt = rd_u32_le(bytes, 2U);
  const auto n_out_opt = rd_u32_le(bytes, 3U);
  if (!magic_opt.has_value() || !n_in_opt.has_value() || !n_and_opt.has_value() ||
      !n_out_opt.has_value()) {
    return make_unexpected(std::string("raw AIG truncated header"));
  }
  const uint32_t magic = *magic_opt;
  if (magic != RAW_AIG_MAGIC) {
    return make_unexpected(
        "invalid raw AIG magic 0x" + hex_u32(magic, 8U) + " (expected 0x" +
        hex_u32(RAW_AIG_MAGIC, 8U) + ")");
  }
  const uint32_t n_in = *n_in_opt;
  const uint32_t n_and = *n_and_opt;
  const uint32_t n_out = *n_out_opt;

  const uint64_t maxvar_u64 = static_cast<uint64_t>(n_in) + static_cast<uint64_t>(n_and);
  if (maxvar_u64 > 0x3FFFFFF0ULL) {
    return make_unexpected("raw AIG M=" + std::to_string(maxvar_u64) + " exceeds 0x3FFFFFF0");
  }

  const auto and_bytes = checked_mul_u64(8ULL, static_cast<uint64_t>(n_and));
  const auto out_bytes = checked_mul_u64(4ULL, static_cast<uint64_t>(n_out));
  if (!and_bytes.has_value() || !out_bytes.has_value()) {
    return make_unexpected(std::string("raw AIG byte count overflow"));
  }
  const auto sum1 = checked_add_u64(16ULL, *and_bytes);
  const auto expected_bytes = sum1.has_value() ? checked_add_u64(*sum1, *out_bytes) : std::nullopt;
  if (!expected_bytes.has_value()) {
    return make_unexpected(std::string("raw AIG byte count overflow"));
  }
  if (static_cast<uint64_t>(bytes.size()) != *expected_bytes) {
    return make_unexpected(
        "raw AIG size mismatch: expected " + std::to_string(*expected_bytes) + ", got " +
        std::to_string(bytes.size()));
  }

  std::vector<AndGate> ands;
  ands.reserve(static_cast<std::size_t>(n_and));
  std::size_t byte_pos = 16U;
  for (std::size_t k = 0; k < static_cast<std::size_t>(n_and); ++k) {
    const uint32_t nd = n_in + 1U + static_cast<uint32_t>(k);
    const auto entry_opt = read_u64_le_at_byte(bytes, byte_pos);
    if (!entry_opt.has_value()) {
      return make_unexpected(std::string("raw AIG truncated gate table"));
    }
    byte_pos += 8U;
    const uint64_t entry = *entry_opt;
    const uint32_t r0 = static_cast<uint32_t>(entry & 0xFFFFFFFFULL);
    const uint32_t r1 = static_cast<uint32_t>(entry >> 32U);
    if ((r0 >> 1U) >= nd || (r1 >> 1U) >= nd) {
      return make_unexpected(
          "raw AIG non-acyclic AND node " + std::to_string(nd) + " with rhs=(" +
          std::to_string(r0) + ", " + std::to_string(r1) + ")");
    }
    ands.push_back(AndGate{r0, r1});
  }

  const uint32_t maxlit = 2U * static_cast<uint32_t>(maxvar_u64) + 1U;
  std::vector<uint32_t> outs;
  outs.reserve(static_cast<std::size_t>(n_out));
  for (std::size_t j = 0; j < static_cast<std::size_t>(n_out); ++j) {
    const auto lit_opt = read_u32_le_at_byte(bytes, byte_pos);
    if (!lit_opt.has_value()) {
      return make_unexpected(std::string("raw AIG truncated output table"));
    }
    byte_pos += 4U;
    const uint32_t lit = *lit_opt;
    if (lit > maxlit) {
      return make_unexpected(
          "raw AIG output literal " + std::to_string(lit) + " exceeds maxlit " +
          std::to_string(maxlit));
    }
    outs.push_back(lit);
  }

  return RawAig{n_in, std::move(ands), std::move(outs)};
}

Expected<std::vector<uint8_t>, std::string> encode_raw_aig(const RawAig& aig) {
  if (aig.ands.size() > static_cast<std::size_t>(std::numeric_limits<uint32_t>::max())) {
    return make_unexpected(std::string("encode_raw_aig AND count exceeds uint32_t"));
  }
  if (aig.outs.size() > static_cast<std::size_t>(std::numeric_limits<uint32_t>::max())) {
    return make_unexpected(std::string("encode_raw_aig output count exceeds uint32_t"));
  }
  const uint64_t maxvar_u64 =
      static_cast<uint64_t>(aig.n_in) + static_cast<uint64_t>(aig.ands.size());
  if (maxvar_u64 > 0x3FFFFFF0ULL) {
    return make_unexpected(
        "encode_raw_aig maxvar=" + std::to_string(maxvar_u64) + " exceeds 0x3FFFFFF0");
  }
  const auto and_bytes = checked_mul_size(aig.ands.size(), 8U);
  const auto out_bytes = checked_mul_size(aig.outs.size(), 4U);
  const auto b1 = and_bytes.has_value() ? checked_add_size(16U, *and_bytes) : std::nullopt;
  const auto total_bytes =
      (b1.has_value() && out_bytes.has_value()) ? checked_add_size(*b1, *out_bytes) : std::nullopt;
  if (!total_bytes.has_value()) {
    return make_unexpected(std::string("encode_raw_aig byte size overflow"));
  }

  std::vector<uint8_t> out;
  out.reserve(*total_bytes);
  const std::array<uint32_t, 4> hdr = {
      RAW_AIG_MAGIC,
      aig.n_in,
      static_cast<uint32_t>(aig.ands.size()),
      static_cast<uint32_t>(aig.outs.size()),
  };
  for (uint32_t word : hdr) {
    append_u32_le(out, word);
  }
  for (const AndGate& g : aig.ands) {
    const uint32_t lo = std::min(g.rhs0, g.rhs1);
    const uint32_t hi = std::max(g.rhs0, g.rhs1);
    const uint64_t entry = static_cast<uint64_t>(lo) | (static_cast<uint64_t>(hi) << 32U);
    append_u64_le(out, entry);
  }
  for (uint32_t lit : aig.outs) {
    append_u32_le(out, lit);
  }
  return out;
}

Expected<RawAig, std::string> parse_aig(std::span<const uint8_t> b) {
  if (b.size() < 4U || b[0] != static_cast<uint8_t>('a') || b[1] != static_cast<uint8_t>('i') ||
      b[2] != static_cast<uint8_t>('g') || b[3] != static_cast<uint8_t>(' ')) {
    return make_unexpected(std::string("missing 'aig ' header"));
  }
  std::size_t p = 4U;

  auto m_res = parse_u32_ascii(b, p);
  if (!m_res.has_value()) {
    return make_unexpected(m_res.take_error());
  }
  if (auto r = expect_byte(b, p, static_cast<uint8_t>(' ')); !r.has_value()) {
    return make_unexpected(r.take_error());
  }
  auto i_res = parse_u32_ascii(b, p);
  if (!i_res.has_value()) {
    return make_unexpected(i_res.take_error());
  }
  if (auto r = expect_byte(b, p, static_cast<uint8_t>(' ')); !r.has_value()) {
    return make_unexpected(r.take_error());
  }
  auto l_res = parse_u32_ascii(b, p);
  if (!l_res.has_value()) {
    return make_unexpected(l_res.take_error());
  }
  if (auto r = expect_byte(b, p, static_cast<uint8_t>(' ')); !r.has_value()) {
    return make_unexpected(r.take_error());
  }
  auto o_res = parse_u32_ascii(b, p);
  if (!o_res.has_value()) {
    return make_unexpected(o_res.take_error());
  }
  if (auto r = expect_byte(b, p, static_cast<uint8_t>(' ')); !r.has_value()) {
    return make_unexpected(r.take_error());
  }
  auto a_res = parse_u32_ascii(b, p);
  if (!a_res.has_value()) {
    return make_unexpected(a_res.take_error());
  }
  if (auto r = expect_byte(b, p, static_cast<uint8_t>('\n')); !r.has_value()) {
    return make_unexpected(r.take_error());
  }

  const uint32_t m = m_res.value();
  const uint32_t i = i_res.value();
  const uint32_t l = l_res.value();
  const uint32_t o = o_res.value();
  const uint32_t a = a_res.value();

  if (l != 0U) {
    return make_unexpected(std::string("AIGER latches (L != 0) are unsupported"));
  }
  if (m > 0x3FFFFFF0U) {
    return make_unexpected("AIGER M=" + std::to_string(m) + " exceeds 0x3FFFFFF0");
  }
  if (static_cast<uint64_t>(i) + static_cast<uint64_t>(a) != static_cast<uint64_t>(m)) {
    return make_unexpected(
        "AIGER M != I + A (M=" + std::to_string(m) + ", I=" + std::to_string(i) +
        ", A=" + std::to_string(a) + ")");
  }

  const uint32_t maxlit = 2U * m + 1U;
  std::vector<uint32_t> outs;
  outs.reserve(std::min<std::size_t>(static_cast<std::size_t>(o), (b.size() - p) / 2U));
  for (uint32_t oi = 0; oi < o; ++oi) {
    auto v_res = parse_u32_ascii(b, p);
    if (!v_res.has_value()) {
      return make_unexpected(v_res.take_error());
    }
    if (auto r = expect_byte(b, p, static_cast<uint8_t>('\n')); !r.has_value()) {
      return make_unexpected(r.take_error());
    }
    const uint32_t v = v_res.value();
    if (v > maxlit) {
      return make_unexpected(
          "AIGER output literal " + std::to_string(v) + " exceeds maxlit " +
          std::to_string(maxlit));
    }
    outs.push_back(v);
  }

  std::vector<AndGate> ands;
  ands.reserve(std::min<std::size_t>(static_cast<std::size_t>(a), (b.size() - p) / 2U));
  for (uint32_t j = 0; j < a; ++j) {
    const uint32_t lhs = 2U * (i + 1U + j);
    auto d0_res = parse_aig_varint(b, p);
    if (!d0_res.has_value()) {
      return make_unexpected(d0_res.take_error());
    }
    auto d1_res = parse_aig_varint(b, p);
    if (!d1_res.has_value()) {
      return make_unexpected(d1_res.take_error());
    }
    const uint32_t d0 = d0_res.value();
    const uint32_t d1 = d1_res.value();
    if (d0 == 0U || d0 > lhs) {
      return make_unexpected(
          "invalid AIGER d0=" + std::to_string(d0) + " for lhs=" + std::to_string(lhs));
    }
    const uint32_t r0 = lhs - d0;
    if (d1 > r0) {
      return make_unexpected(
          "invalid AIGER d1=" + std::to_string(d1) + " for r0=" + std::to_string(r0));
    }
    const uint32_t r1 = r0 - d1;
    ands.push_back(AndGate{r0, r1});
  }

  return RawAig{i, std::move(ands), std::move(outs)};
}

Expected<std::vector<uint8_t>, std::string> encode_aig(const RawAig& aig) {
  const uint64_t maxvar_u64 =
      static_cast<uint64_t>(aig.n_in) + static_cast<uint64_t>(aig.ands.size());
  if (maxvar_u64 > 0x3FFFFFF0ULL) {
    return make_unexpected("encode_aig maxvar=" + std::to_string(maxvar_u64) + " exceeds 0x3FFFFFF0");
  }
  if (aig.outs.size() > static_cast<std::size_t>(std::numeric_limits<uint32_t>::max())) {
    return make_unexpected(std::string("encode_aig output count exceeds uint32_t"));
  }

  const uint32_t m = aig.maxvar();
  const uint32_t i = aig.n_in;
  const uint32_t o = static_cast<uint32_t>(aig.outs.size());
  const uint32_t a = static_cast<uint32_t>(aig.ands.size());

  std::vector<uint8_t> out;
  append_ascii(
      out,
      "aig " + std::to_string(m) + " " + std::to_string(i) + " 0 " + std::to_string(o) + " " +
          std::to_string(a) + "\n");
  for (uint32_t lit : aig.outs) {
    append_ascii(out, std::to_string(lit) + "\n");
  }
  for (std::size_t j = 0; j < aig.ands.size(); ++j) {
    const uint32_t lhs = 2U * (i + 1U + static_cast<uint32_t>(j));
    const uint32_t in0 = aig.ands[j].rhs0;
    const uint32_t in1 = aig.ands[j].rhs1;
    const uint32_t r0 = std::max(in0, in1);
    const uint32_t r1 = std::min(in0, in1);
    if (r0 >= lhs) {
      return make_unexpected(
          "non-acyclic AND gate at " + std::to_string(j) + ": r0=" + std::to_string(r0) +
          " >= lhs=" + std::to_string(lhs));
    }
    push_varint(out, lhs - r0);
    push_varint(out, r0 - r1);
  }
  return out;
}

}  // namespace arisca
