#pragma once

#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

#if defined(__has_cpp_attribute)
#  if __has_cpp_attribute(clang::lifetimebound)
#    define ARISCA_LIFETIMEBOUND [[clang::lifetimebound]]
#  else
#    define ARISCA_LIFETIMEBOUND
#  endif
#else
#  define ARISCA_LIFETIMEBOUND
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

inline void append_u32_le(std::vector<uint8_t>& out, uint32_t v) {
  out.push_back(static_cast<uint8_t>(v & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 8U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 16U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 24U) & 0xFFU));
}

}  // namespace arisca
