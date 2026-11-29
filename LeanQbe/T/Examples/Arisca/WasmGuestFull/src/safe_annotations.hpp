#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#if defined(__cpp_exceptions)
#include <stdexcept>
#endif
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

// Compiler-guarded lifetime, bounds, and nullability annotations.
// Note: `-fbounds-safety` and `__attribute__((counted_by(...)))` are C-only in
// upstream Clang 21.1.8 and GCC 15.2.0; C++20 enforces bounds structurally via
// `std::span`, Clang's `-Werror=unsafe-buffer-usage`, `-D_GLIBCXX_ASSERTIONS`,
// and `-fsanitize=bounds`.

#if defined(__has_cpp_attribute)
#  if __has_cpp_attribute(clang::lifetimebound)
#    define ARISCA_LIFETIMEBOUND [[clang::lifetimebound]]
#  else
#    define ARISCA_LIFETIMEBOUND
#  endif
#  if __has_cpp_attribute(gnu::nonnull)
#    define ARISCA_NONNULL(...) [[gnu::nonnull(__VA_ARGS__)]]
#  else
#    define ARISCA_NONNULL(...)
#  endif
#  if __has_cpp_attribute(gnu::access)
#    define ARISCA_ACCESS_READ(ptr_idx, size_idx) [[gnu::access(read_only, ptr_idx, size_idx)]]
#    define ARISCA_ACCESS_WRITE(ptr_idx, size_idx) [[gnu::access(write_only, ptr_idx, size_idx)]]
#  else
#    define ARISCA_ACCESS_READ(ptr_idx, size_idx)
#    define ARISCA_ACCESS_WRITE(ptr_idx, size_idx)
#  endif
#  if __has_cpp_attribute(gnu::always_inline)
#    define ARISCA_ALWAYS_INLINE [[gnu::always_inline]] inline
#  else
#    define ARISCA_ALWAYS_INLINE inline
#  endif
#else
#  define ARISCA_LIFETIMEBOUND
#  define ARISCA_NONNULL(...)
#  define ARISCA_ACCESS_READ(ptr_idx, size_idx)
#  define ARISCA_ACCESS_WRITE(ptr_idx, size_idx)
#  define ARISCA_ALWAYS_INLINE inline
#endif

namespace arisca {

__extension__ using u128 = unsigned __int128;
__extension__ using i128 = __int128;

template <typename E>
struct Unexpected {
  E error;

  explicit Unexpected(E e) : error(std::move(e)) {}
};

template <typename E>
[[nodiscard]] inline Unexpected<std::decay_t<E>> make_unexpected(E&& e) {
  return Unexpected<std::decay_t<E>>(std::forward<E>(e));
}

template <typename T, typename E>
class Expected {
 public:
  Expected(T value) : storage_(std::in_place_index<0>, std::move(value)) {}
  Expected(Unexpected<E> err) : storage_(std::in_place_index<1>, std::move(err.error)) {}

  [[nodiscard]] bool has_value() const noexcept { return storage_.index() == 0; }
  [[nodiscard]] explicit operator bool() const noexcept { return has_value(); }

  [[nodiscard]] T& value() ARISCA_LIFETIMEBOUND { return std::get<0>(storage_); }
  [[nodiscard]] const T& value() const ARISCA_LIFETIMEBOUND { return std::get<0>(storage_); }

  [[nodiscard]] E& error() ARISCA_LIFETIMEBOUND { return std::get<1>(storage_); }
  [[nodiscard]] const E& error() const ARISCA_LIFETIMEBOUND { return std::get<1>(storage_); }

  [[nodiscard]] T take_value() { return std::move(std::get<0>(storage_)); }
  [[nodiscard]] E take_error() { return std::move(std::get<1>(storage_)); }

 private:
  std::variant<T, E> storage_;
};

template <typename E>
class Expected<void, E> {
 public:
  Expected() : storage_(std::in_place_index<0>, std::monostate{}) {}
  Expected(Unexpected<E> err) : storage_(std::in_place_index<1>, std::move(err.error)) {}

  [[nodiscard]] bool has_value() const noexcept { return storage_.index() == 0; }
  [[nodiscard]] explicit operator bool() const noexcept { return has_value(); }

  [[nodiscard]] E& error() ARISCA_LIFETIMEBOUND { return std::get<1>(storage_); }
  [[nodiscard]] const E& error() const ARISCA_LIFETIMEBOUND { return std::get<1>(storage_); }

  [[nodiscard]] E take_error() { return std::move(std::get<1>(storage_)); }

 private:
  std::variant<std::monostate, E> storage_;
};

template <typename T>
[[nodiscard]] inline T& checked_at(std::span<T> s ARISCA_LIFETIMEBOUND, std::size_t idx) {
  if (idx >= s.size()) {
#if defined(__cpp_exceptions)
    throw std::out_of_range("arisca::checked_at index out of bounds");
#else
    __builtin_trap();
#endif
  }
  return s[idx];
}

template <typename T>
[[nodiscard]] inline std::optional<std::span<const T>> checked_subspan(
    std::span<const T> s ARISCA_LIFETIMEBOUND,
    std::size_t offset,
    std::size_t count) noexcept {
  if (offset > s.size() || count > s.size() - offset) {
    return std::nullopt;
  }
  return s.subspan(offset, count);
}

[[nodiscard]] inline std::optional<uint32_t> read_u32_le_at_byte(
    std::span<const uint8_t> bytes,
    std::size_t byte_off) noexcept {
  auto sub = checked_subspan(bytes, byte_off, 4);
  if (!sub.has_value()) {
    return std::nullopt;
  }
  const auto s = *sub;
  return static_cast<uint32_t>(s[0]) |
         (static_cast<uint32_t>(s[1]) << 8U) |
         (static_cast<uint32_t>(s[2]) << 16U) |
         (static_cast<uint32_t>(s[3]) << 24U);
}

[[nodiscard]] inline std::optional<uint32_t> rd_u32_le(
    std::span<const uint8_t> bytes,
    std::size_t word_idx) noexcept {
  if (word_idx > bytes.size() / 4U) {
    return std::nullopt;
  }
  return read_u32_le_at_byte(bytes, word_idx * 4U);
}

inline void append_u32_le(std::vector<uint8_t>& out, uint32_t v) {
  out.push_back(static_cast<uint8_t>(v & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 8U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 16U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 24U) & 0xFFU));
}

[[nodiscard]] inline std::optional<uint64_t> parse_u64_decimal(std::string_view sv) noexcept {
  if (sv.empty()) {
    return std::nullopt;
  }
  uint64_t val = 0;
  for (char c : sv) {
    if (c < '0' || c > '9') {
      return std::nullopt;
    }
    const uint64_t digit = static_cast<uint64_t>(c - '0');
    if (val > (UINT64_MAX - digit) / 10ULL) {
      return std::nullopt;
    }
    val = val * 10ULL + digit;
  }
  return val;
}

[[nodiscard]] inline std::optional<uint32_t> parse_u32_decimal(std::string_view sv) noexcept {
  const auto v = parse_u64_decimal(sv);
  if (!v.has_value() || *v > UINT32_MAX) {
    return std::nullopt;
  }
  return static_cast<uint32_t>(*v);
}

[[nodiscard]] inline std::optional<std::size_t> parse_usize_decimal(std::string_view sv) noexcept {
  const auto v = parse_u64_decimal(sv);
  if (!v.has_value() || *v > static_cast<uint64_t>(SIZE_MAX)) {
    return std::nullopt;
  }
  return static_cast<std::size_t>(*v);
}

}  // namespace arisca
