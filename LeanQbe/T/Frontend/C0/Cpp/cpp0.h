#ifndef LEANQBE_T_FRONTEND_C0_CPP_CPP0_H
#define LEANQBE_T_FRONTEND_C0_CPP_CPP0_H

#ifndef __cplusplus
#error "cpp0.h requires a C++17 (or newer) compiler"
#endif

#include "../c0.h"

#if defined(__has_include) && __has_include(<algorithm>) && __has_include(<utility>)
#include <algorithm>
#include <utility>
#define CPP0_HAS_HOST_STD_ALGO 1
#else
#define CPP0_HAS_HOST_STD_ALGO 0
#endif

/*
 * Standalone C++17 compatibility header for LeanQbe C++0 differential testing
 * (`clang++` / `g++ -std=c++17 -fsanitize=undefined,address`, plus freestanding
 * `clang -x c++ -std=c++17` environments without host libstdc++ paths).
 *
 * Mirrors C++0 Tier-1 semantics for `optional<T>`, `expected<T, E>`,
 * `expected<void, E>`, `span<T>`, `nullopt`, `TRY(...)`, `TRY_VOID(...)`,
 * and `std::find(span<T>, val)` -> `optional<u64>`.
 */

namespace cpp0 {

struct nullopt_t {
  struct tag_t {};
  explicit constexpr nullopt_t(tag_t) noexcept {}
};

inline constexpr nullopt_t nullopt{nullopt_t::tag_t{}};

namespace detail {

template <typename A, typename B>
struct is_same {
  static constexpr bool value = false;
};

template <typename A>
struct is_same<A, A> {
  static constexpr bool value = true;
};

template <typename T>
struct is_ref {
  static constexpr bool value = false;
};

template <typename T>
struct is_ref<T &> {
  static constexpr bool value = true;
};

template <typename T>
struct is_ref<T &&> {
  static constexpr bool value = true;
};

template <typename T>
struct remove_cv {
  using type = T;
};

template <typename T>
struct remove_cv<const T> {
  using type = T;
};

template <typename T>
struct remove_cv<volatile T> {
  using type = T;
};

template <typename T>
struct remove_cv<const volatile T> {
  using type = T;
};

template <bool B, typename T = void>
struct enable_if {};

template <typename T>
struct enable_if<true, T> {
  using type = T;
};

template <typename E>
struct err_box {
  E err;
};

}  // namespace detail

template <typename T>
class optional {
  static_assert(!detail::is_same<T, void>::value, "optional<void> is invalid");
  static_assert(!detail::is_ref<T>::value, "optional<T&> is unsupported in C++0");

 private:
  bool m_has;
  T m_val;

 public:
  using value_type = T;

  constexpr optional() noexcept : m_has(false), m_val{} {}
  constexpr optional(nullopt_t) noexcept : m_has(false), m_val{} {}
  constexpr optional(T v) noexcept : m_has(true), m_val(v) {}

  static constexpr optional some(T v) noexcept { return optional(v); }
  static constexpr optional none() noexcept { return optional(); }

  constexpr bool has_value() const noexcept { return m_has; }
  constexpr explicit operator bool() const noexcept { return m_has; }

  T value() const noexcept {
    check(m_has);
    return m_val;
  }

  constexpr T value_unchecked() const noexcept { return m_val; }
  constexpr T operator*() const noexcept { return m_val; }

  template <typename U>
  constexpr T value_or(U default_val) const noexcept {
    return m_has ? m_val : static_cast<T>(default_val);
  }
};

template <typename T>
constexpr bool operator==(const optional<T> & a, nullopt_t) noexcept {
  return !a.has_value();
}

template <typename T>
constexpr bool operator==(nullopt_t, const optional<T> & a) noexcept {
  return !a.has_value();
}

template <typename T>
constexpr bool operator!=(const optional<T> & a, nullopt_t) noexcept {
  return a.has_value();
}

template <typename T>
constexpr bool operator!=(nullopt_t, const optional<T> & a) noexcept {
  return a.has_value();
}

template <typename T>
constexpr bool operator==(const optional<T> & a, const optional<T> & b) noexcept {
  return (!a.has_value() && !b.has_value()) ||
         (a.has_value() && b.has_value() &&
          a.value_unchecked() == b.value_unchecked());
}

template <typename T>
constexpr bool operator!=(const optional<T> & a, const optional<T> & b) noexcept {
  return !(a == b);
}

template <typename T, typename E>
class expected {
  static_assert(!detail::is_same<E, void>::value,
                "expected error type cannot be void");
  static_assert(!detail::is_ref<T>::value && !detail::is_ref<E>::value,
                "expected<T, E> does not support reference types in C++0");

 private:
  bool m_ok;
  T m_val;
  E m_err;

  constexpr expected(bool ok_flag, T v, E e) noexcept
      : m_ok(ok_flag), m_val(v), m_err(e) {}

 public:
  using value_type = T;
  using error_type = E;

  constexpr expected(detail::err_box<E> b) noexcept
      : m_ok(false), m_val{}, m_err(b.err) {}

  static constexpr expected ok(T v) noexcept { return expected(true, v, E{}); }
  static constexpr expected err(E e) noexcept { return expected(false, T{}, e); }

  constexpr bool is_ok() const noexcept { return m_ok; }
  constexpr bool has_value() const noexcept { return m_ok; }
  constexpr bool is_err() const noexcept { return !m_ok; }
  constexpr explicit operator bool() const noexcept { return m_ok; }

  T value() const noexcept {
    check(m_ok);
    return m_val;
  }

  constexpr T value_unchecked() const noexcept { return m_val; }
  constexpr T operator*() const noexcept { return m_val; }

  E error() const noexcept {
    check(!m_ok);
    return m_err;
  }

  constexpr E error_unchecked() const noexcept { return m_err; }

  template <typename U>
  constexpr T value_or(U default_val) const noexcept {
    return m_ok ? m_val : static_cast<T>(default_val);
  }
};

template <typename E>
class expected<void, E> {
  static_assert(!detail::is_same<E, void>::value,
                "expected error type cannot be void");
  static_assert(!detail::is_ref<E>::value,
                "expected<void, E> does not support reference error type");

 private:
  bool m_ok;
  E m_err;

  constexpr expected(bool ok_flag, E e) noexcept : m_ok(ok_flag), m_err(e) {}

 public:
  using value_type = void;
  using error_type = E;

  constexpr expected(detail::err_box<E> b) noexcept
      : m_ok(false), m_err(b.err) {}

  static constexpr expected ok() noexcept { return expected(true, E{}); }
  static constexpr expected err(E e) noexcept { return expected(false, e); }

  constexpr bool is_ok() const noexcept { return m_ok; }
  constexpr bool has_value() const noexcept { return m_ok; }
  constexpr bool is_err() const noexcept { return !m_ok; }
  constexpr explicit operator bool() const noexcept { return m_ok; }

  void value() const noexcept { check(m_ok); }
  constexpr void value_unchecked() const noexcept {}

  E error() const noexcept {
    check(!m_ok);
    return m_err;
  }

  constexpr E error_unchecked() const noexcept { return m_err; }
};

template <typename T>
class span {
 private:
  T * m_data;
  u64 m_len;

 public:
  using element_type = T;
  using value_type = typename detail::remove_cv<T>::type;

  constexpr span() noexcept : m_data(nullptr), m_len(0ULL) {}
  constexpr span(T * d, u64 n) noexcept : m_data(d), m_len(n) {}

  template <size_t N>
  constexpr span(T (&arr)[N]) noexcept
      : m_data(arr), m_len(static_cast<u64>(N)) {}

  template <typename U,
            typename = typename detail::enable_if<
                detail::is_same<const U, T>::value>::type>
  constexpr span(span<U> other) noexcept
      : m_data(other.data()), m_len(other.size()) {}

  constexpr T * data() const noexcept { return m_data; }
  constexpr u64 size() const noexcept { return m_len; }
  constexpr bool empty() const noexcept { return m_len == 0ULL; }

  constexpr T & operator[](u64 idx) const noexcept { return m_data[idx]; }

  T & at(u64 idx) const noexcept {
    check(idx < m_len);
    return m_data[idx];
  }

  span<T> subspan(u64 off, u64 count) const noexcept {
    check(off <= m_len && count <= m_len - off);
    return span<T>(m_data + off, count);
  }

  span<T> subspan(u64 off) const noexcept {
    check(off <= m_len);
    return span<T>(m_data + off, m_len - off);
  }

  constexpr T * begin() const noexcept { return m_data; }
  constexpr T * end() const noexcept { return m_data + m_len; }
};

template <typename T, typename V>
inline optional<u64> find(span<T> sp, const V & target) noexcept {
  for (u64 i = 0ULL; i < sp.size(); ++i) {
    if (sp[i] == target) {
      return optional<u64>::some(i);
    }
  }
  return optional<u64>::none();
}

template <typename T, size_t N, typename V>
inline optional<u64> find(const T (&arr)[N], const V & target) noexcept {
  for (u64 i = 0ULL; i < static_cast<u64>(N); ++i) {
    if (arr[i] == target) {
      return optional<u64>::some(i);
    }
  }
  return optional<u64>::none();
}

}  // namespace cpp0

namespace std {
#if !CPP0_HAS_HOST_STD_ALGO
template <typename T>
constexpr const T & min(const T & a, const T & b) noexcept {
  return (b < a) ? b : a;
}

template <typename T>
constexpr const T & max(const T & a, const T & b) noexcept {
  return (a < b) ? b : a;
}

template <typename T>
constexpr const T & clamp(const T & v, const T & lo, const T & hi) noexcept {
  return (v < lo) ? lo : ((hi < v) ? hi : v);
}

template <typename T>
constexpr void swap(T & a, T & b) noexcept {
  T tmp = a;
  a = b;
  b = tmp;
}
#endif
using ::cpp0::expected;
using ::cpp0::find;
using ::cpp0::nullopt;
using ::cpp0::nullopt_t;
using ::cpp0::optional;
using ::cpp0::span;
}  // namespace std

using ::cpp0::expected;
using ::cpp0::nullopt;
using ::cpp0::nullopt_t;
using ::cpp0::optional;
using ::cpp0::span;

#define CPP0_CONCAT_INNER(a, b) a##b
#define CPP0_CONCAT(a, b) CPP0_CONCAT_INNER(a, b)

#define CPP0_TRY_IMPL(tmp, decl, expr)                                        \
  auto tmp = (expr);                                                          \
  if (!tmp.is_ok()) {                                                         \
    return ::cpp0::detail::err_box<typename decltype(tmp)::error_type>{       \
        tmp.error_unchecked()};                                               \
  }                                                                           \
  decl = tmp.value_unchecked()

#define TRY(decl, expr) \
  CPP0_TRY_IMPL(CPP0_CONCAT(_cpp0_try_, __COUNTER__), decl, expr)

#define CPP0_TRY_VOID_IMPL(tmp, expr)                                         \
  do {                                                                        \
    auto tmp = (expr);                                                        \
    if (!tmp.is_ok()) {                                                       \
      return ::cpp0::detail::err_box<typename decltype(tmp)::error_type>{     \
          tmp.error_unchecked()};                                             \
    }                                                                         \
  } while (0)

#define TRY_VOID(expr) \
  CPP0_TRY_VOID_IMPL(CPP0_CONCAT(_cpp0_tryv_, __COUNTER__), expr)

#endif /* LEANQBE_T_FRONTEND_C0_CPP_CPP0_H */
