#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>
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

#if defined(__GNUC__) || defined(__clang__)
#  define ARISCA_NOINLINE __attribute__((noinline))
#else
#  define ARISCA_NOINLINE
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
  Expected(T value) : val_(std::move(value)) {}
  Expected(Unexpected<E> err) : err_(std::move(err.error)) {}

  [[nodiscard]] bool has_value() const noexcept { return val_.has_value(); }
  [[nodiscard]] explicit operator bool() const noexcept { return has_value(); }

  [[nodiscard]] T& value() ARISCA_LIFETIMEBOUND { return *val_; }
  [[nodiscard]] const T& value() const ARISCA_LIFETIMEBOUND { return *val_; }

  [[nodiscard]] E& error() ARISCA_LIFETIMEBOUND { return err_; }
  [[nodiscard]] const E& error() const ARISCA_LIFETIMEBOUND { return err_; }

  [[nodiscard]] T take_value() { return std::move(*val_); }
  [[nodiscard]] E take_error() { return std::move(err_); }

 private:
  std::optional<T> val_;
  E err_{};
};

template <typename E>
class Expected<void, E> {
 public:
  Expected() noexcept : ok_(true) {}
  Expected(Unexpected<E> err) : ok_(false), err_(std::move(err.error)) {}

  [[nodiscard]] bool has_value() const noexcept { return ok_; }
  [[nodiscard]] explicit operator bool() const noexcept { return ok_; }

  [[nodiscard]] E& error() ARISCA_LIFETIMEBOUND { return err_; }
  [[nodiscard]] const E& error() const ARISCA_LIFETIMEBOUND { return err_; }

  [[nodiscard]] E take_error() { return std::move(err_); }

 private:
  bool ok_{true};
  E err_{};
};

inline void append_u32_le(std::vector<uint8_t>& out, uint32_t v) {
  out.push_back(static_cast<uint8_t>(v & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 8U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 16U) & 0xFFU));
  out.push_back(static_cast<uint8_t>((v >> 24U) & 0xFFU));
}

}  // namespace arisca
