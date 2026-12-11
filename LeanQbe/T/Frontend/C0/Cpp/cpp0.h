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
struct is_const {
  static constexpr bool value = false;
};
template <typename T>
struct is_const<const T> {
  static constexpr bool value = true;
};

template <typename T>
struct is_pointer {
  static constexpr bool value = false;
};
template <typename T>
struct is_pointer<T *> {
  static constexpr bool value = true;
};
template <typename T>
struct is_pointer<T * const> {
  static constexpr bool value = true;
};

template <typename T>
struct is_lvalue_reference {
  static constexpr bool value = false;
};
template <typename T>
struct is_lvalue_reference<T &> {
  static constexpr bool value = true;
};

template <typename T>
struct is_rvalue_reference {
  static constexpr bool value = false;
};
template <typename T>
struct is_rvalue_reference<T &&> {
  static constexpr bool value = true;
};

template <typename T>
struct is_void {
  static constexpr bool value = is_same<T, void>::value || is_same<T, const void>::value;
};

template <typename T>
struct is_floating_point {
  static constexpr bool value = is_same<T, double>::value || is_same<T, const double>::value;
};

template <typename T>
struct is_array {
  static constexpr bool value = false;
};
template <typename T, size_t N>
struct is_array<T[N]> {
  static constexpr bool value = true;
};
template <typename T>
struct is_array<T[]> {
  static constexpr bool value = true;
};

template <typename T>
struct is_unsigned_base {
  static constexpr bool value = is_same<T, bool>::value || is_same<T, uint8_t>::value ||
      is_same<T, uint16_t>::value || is_same<T, uint32_t>::value || is_same<T, uint64_t>::value;
};

template <typename T>
struct is_signed_base {
  static constexpr bool value = is_same<T, int8_t>::value || is_same<T, int16_t>::value ||
      is_same<T, int32_t>::value || is_same<T, int64_t>::value;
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

  span<T> first(u64 cnt) const noexcept { return subspan(0ULL, cnt); }
  span<T> last(u64 cnt) const noexcept {
    check(cnt <= m_len);
    return subspan(m_len - cnt, cnt);
  }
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

template <typename A, typename B>
inline constexpr bool is_same_v = detail::is_same<A, B>::value;
template <typename T>
inline constexpr bool is_const_v = detail::is_const<T>::value;
template <typename T>
inline constexpr bool is_pointer_v = detail::is_pointer<T>::value;
template <typename T>
inline constexpr bool is_reference_v = detail::is_ref<T>::value;
template <typename T>
inline constexpr bool is_lvalue_reference_v = detail::is_lvalue_reference<T>::value;
template <typename T>
inline constexpr bool is_rvalue_reference_v = detail::is_rvalue_reference<T>::value;
template <typename T>
inline constexpr bool is_void_v = detail::is_void<T>::value;
template <typename T>
inline constexpr bool is_floating_point_v = detail::is_floating_point<T>::value;
template <typename T>
inline constexpr bool is_array_v = detail::is_array<T>::value;
template <typename T>
inline constexpr bool is_unsigned_v =
    detail::is_unsigned_base<typename detail::remove_cv<T>::type>::value;
template <typename T>
inline constexpr bool is_signed_v =
    detail::is_signed_base<typename detail::remove_cv<T>::type>::value;
template <typename T>
inline constexpr bool is_integral_v = is_unsigned_v<T> || is_signed_v<T>;

}  // namespace cpp0

namespace std {
#if !CPP0_HAS_HOST_STD_ALGO
template <typename T>
struct remove_ref { using type = T; };
template <typename T>
struct remove_ref<T &> { using type = T; };
template <typename T>
struct remove_ref<T &&> { using type = T; };

template <typename T>
constexpr typename remove_ref<T>::type && move(T && x) noexcept {
  return static_cast<typename remove_ref<T>::type &&>(x);
}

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

extern "C" {
u64 c0_calloc(void * h, u64 nmemb, u64 esz);
void c0_free(void * h, u64 p);
}

namespace bssl {

template <typename T>
constexpr ::cpp0::span<T> MakeSpan(T * ptr, u64 len) noexcept {
  return ::cpp0::span<T>(ptr, len);
}

template <typename T, size_t N>
constexpr ::cpp0::span<T> MakeSpan(T (&arr)[N]) noexcept {
  return ::cpp0::span<T>(arr, static_cast<u64>(N));
}

template <typename T>
constexpr ::cpp0::span<const T> MakeConstSpan(const T * ptr, u64 len) noexcept {
  return ::cpp0::span<const T>(ptr, len);
}

template <typename T, size_t N>
constexpr ::cpp0::span<const T> MakeConstSpan(const T (&arr)[N]) noexcept {
  return ::cpp0::span<const T>(arr, static_cast<u64>(N));
}

template <typename T>
class UniquePtr {
 private:
  T * m_ptr;
  void * m_heap;

 public:
  constexpr UniquePtr() noexcept : m_ptr(nullptr), m_heap(nullptr) {}
  constexpr UniquePtr(decltype(nullptr)) noexcept
      : m_ptr(nullptr), m_heap(nullptr) {}
  explicit constexpr UniquePtr(T * p) noexcept : m_ptr(p), m_heap(nullptr) {}
  constexpr UniquePtr(void * h, T * p) noexcept : m_ptr(p), m_heap(h) {}

  UniquePtr(const UniquePtr &) = delete;
  UniquePtr & operator=(const UniquePtr &) = delete;

  constexpr UniquePtr(UniquePtr && other) noexcept
      : m_ptr(other.m_ptr), m_heap(other.m_heap) {
    other.m_ptr = nullptr;
    other.m_heap = nullptr;
  }

  UniquePtr & operator=(UniquePtr && other) noexcept {
    if (this != &other) {
      reset();
      m_ptr = other.m_ptr;
      m_heap = other.m_heap;
      other.m_ptr = nullptr;
      other.m_heap = nullptr;
    }
    return *this;
  }

  UniquePtr & operator=(decltype(nullptr)) noexcept {
    reset();
    return *this;
  }

  ~UniquePtr() noexcept { reset(); }

  constexpr T * get() const noexcept { return m_ptr; }

  T * release() noexcept {
    T * tmp = m_ptr;
    m_ptr = nullptr;
    m_heap = nullptr;
    return tmp;
  }

  void reset(T * p = nullptr) noexcept {
    if (m_ptr != p) {
      if (m_ptr != nullptr) {
        m_ptr->~T();
        if (m_heap != nullptr) {
          c0_free(m_heap, reinterpret_cast<u64>(m_ptr));
        }
      }
      m_ptr = p;
      m_heap = nullptr;
    }
  }

  void reset(void * h, T * p) noexcept {
    if (m_ptr != p) {
      reset();
    }
    m_ptr = p;
    m_heap = h;
  }

  constexpr explicit operator bool() const noexcept { return m_ptr != nullptr; }
  T & operator*() const noexcept {
    check(m_ptr != nullptr);
    return *m_ptr;
  }
  T * operator->() const noexcept {
    check(m_ptr != nullptr);
    return m_ptr;
  }
};

template <typename T>
constexpr bool operator==(const UniquePtr<T> & p, decltype(nullptr)) noexcept {
  return p.get() == nullptr;
}
template <typename T>
constexpr bool operator==(decltype(nullptr), const UniquePtr<T> & p) noexcept {
  return p.get() == nullptr;
}
template <typename T>
constexpr bool operator!=(const UniquePtr<T> & p, decltype(nullptr)) noexcept {
  return p.get() != nullptr;
}
template <typename T>
constexpr bool operator!=(decltype(nullptr), const UniquePtr<T> & p) noexcept {
  return p.get() != nullptr;
}

template <typename T>
UniquePtr<T> MakeUnique(void * h) noexcept {
  if (h == nullptr) return UniquePtr<T>();
  u64 raw = c0_calloc(h, 1ULL, sizeof(T));
  if (raw == 0ULL) return UniquePtr<T>();
  T * p = reinterpret_cast<T *>(raw);
  *p = T{};
  return UniquePtr<T>(h, p);
}

template <typename T, typename V>
UniquePtr<T> MakeUnique(void * h, V v) noexcept {
  if (h == nullptr) return UniquePtr<T>();
  u64 raw = c0_calloc(h, 1ULL, sizeof(T));
  if (raw == 0ULL) return UniquePtr<T>();
  T * p = reinterpret_cast<T *>(raw);
  *p = static_cast<T>(v);
  return UniquePtr<T>(h, p);
}

template <typename T>
class Array {
 private:
  T * m_data;
  u64 m_size;
  void * m_heap;

 public:
  constexpr Array() noexcept
      : m_data(nullptr), m_size(0ULL), m_heap(nullptr) {}
  explicit constexpr Array(void * h) noexcept
      : m_data(nullptr), m_size(0ULL), m_heap(h) {}

  Array(const Array &) = delete;
  Array & operator=(const Array &) = delete;

  constexpr Array(Array && other) noexcept
      : m_data(other.m_data), m_size(other.m_size), m_heap(other.m_heap) {
    other.m_data = nullptr;
    other.m_size = 0ULL;
    other.m_heap = nullptr;
  }

  Array & operator=(Array && other) noexcept {
    if (this != &other) {
      Reset();
      m_data = other.m_data;
      m_size = other.m_size;
      m_heap = other.m_heap;
      other.m_data = nullptr;
      other.m_size = 0ULL;
      other.m_heap = nullptr;
    }
    return *this;
  }

  ~Array() noexcept { Reset(); }

  void Reset() noexcept {
    if (m_data != nullptr) {
      for (u64 i = m_size; i > 0ULL; --i) {
        m_data[i - 1ULL].~T();
      }
      if (m_heap != nullptr) {
        c0_free(m_heap, reinterpret_cast<u64>(m_data));
      }
      m_data = nullptr;
    }
    m_size = 0ULL;
  }

  bool Init(void * h, u64 n) noexcept {
    Reset();
    m_heap = h;
    if (n == 0ULL) return true;
    if (m_heap == nullptr) return false;
    u64 raw = c0_calloc(m_heap, n, sizeof(T));
    if (raw == 0ULL) return false;
    m_data = reinterpret_cast<T *>(raw);
    m_size = n;
    return true;
  }

  bool Init(u64 n) noexcept { return Init(m_heap, n); }

  bool CopyFrom(void * h, ::cpp0::span<const T> src) noexcept {
    u64 n = src.size();
    if (n == 0ULL) {
      Reset();
      m_heap = h;
      return true;
    }
    if (h == nullptr) {
      Reset();
      m_heap = h;
      return false;
    }
    u64 raw = c0_calloc(h, n, sizeof(T));
    if (raw == 0ULL) {
      Reset();
      m_heap = h;
      return false;
    }
    T * new_data = reinterpret_cast<T *>(raw);
    for (u64 k = 0ULL; k < n; ++k) {
      new_data[k] = src[k];
    }
    Reset();
    m_data = new_data;
    m_size = n;
    m_heap = h;
    return true;
  }

  bool CopyFrom(::cpp0::span<const T> src) noexcept {
    return CopyFrom(m_heap, src);
  }

  T * data() noexcept { return m_data; }
  const T * data() const noexcept { return m_data; }
  constexpr u64 size() const noexcept { return m_size; }
  constexpr bool empty() const noexcept { return m_size == 0ULL; }

  T & operator[](u64 idx) noexcept {
    check(idx < m_size);
    return m_data[idx];
  }
  const T & operator[](u64 idx) const noexcept {
    check(idx < m_size);
    return m_data[idx];
  }

  ::cpp0::span<T> MakeSpan() noexcept {
    return ::cpp0::span<T>(m_data, m_size);
  }
  ::cpp0::span<const T> MakeSpan() const noexcept {
    return ::cpp0::span<const T>(m_data, m_size);
  }
  ::cpp0::span<const T> MakeConstSpan() const noexcept {
    return ::cpp0::span<const T>(m_data, m_size);
  }
  T * begin() noexcept { return m_data; }
  T * end() noexcept { return m_data + m_size; }
  const T * begin() const noexcept { return m_data; }
  const T * end() const noexcept { return m_data + m_size; }
};

template <typename T, size_t N>
class InplaceVector {
 private:
  T m_data[N == 0 ? 1 : N];
  u64 m_size;

 public:
  constexpr InplaceVector() noexcept : m_data{}, m_size(0ULL) {}
  constexpr u64 size() const noexcept { return m_size; }
  constexpr u64 capacity() const noexcept { return static_cast<u64>(N); }
  constexpr bool empty() const noexcept { return m_size == 0ULL; }
  void clear() noexcept { m_size = 0ULL; }

  bool TryPushBack(T v) noexcept {
    if (m_size >= static_cast<u64>(N)) return false;
    m_data[m_size] = v;
    m_size += 1ULL;
    return true;
  }

  void PopBack() noexcept {
    check(m_size > 0ULL);
    m_size -= 1ULL;
  }

  T * data() noexcept { return m_data; }
  const T * data() const noexcept { return m_data; }

  T & operator[](u64 idx) noexcept {
    check(idx < m_size);
    return m_data[idx];
  }
  const T & operator[](u64 idx) const noexcept {
    check(idx < m_size);
    return m_data[idx];
  }

  ::cpp0::span<T> MakeSpan() noexcept {
    return ::cpp0::span<T>(m_data, m_size);
  }
  ::cpp0::span<const T> MakeSpan() const noexcept {
    return ::cpp0::span<const T>(m_data, m_size);
  }
  ::cpp0::span<const T> MakeConstSpan() const noexcept {
    return ::cpp0::span<const T>(m_data, m_size);
  }
  T * begin() noexcept { return m_data; }
  T * end() noexcept { return m_data + m_size; }
  const T * begin() const noexcept { return m_data; }
  const T * end() const noexcept { return m_data + m_size; }
};

template <typename T>
::cpp0::span<T> MakeSpan(Array<T> & a) noexcept { return a.MakeSpan(); }
template <typename T>
::cpp0::span<const T> MakeSpan(const Array<T> & a) noexcept {
  return a.MakeConstSpan();
}
template <typename T>
::cpp0::span<const T> MakeConstSpan(const Array<T> & a) noexcept {
  return a.MakeConstSpan();
}
template <typename T, size_t N>
::cpp0::span<T> MakeSpan(InplaceVector<T, N> & v) noexcept {
  return v.MakeSpan();
}
template <typename T, size_t N>
::cpp0::span<const T> MakeSpan(const InplaceVector<T, N> & v) noexcept {
  return v.MakeConstSpan();
}
template <typename T, size_t N>
::cpp0::span<const T> MakeConstSpan(const InplaceVector<T, N> & v) noexcept {
  return v.MakeConstSpan();
}

}  // namespace bssl

using ::bssl::Array;
using ::bssl::InplaceVector;
using ::bssl::MakeConstSpan;
using ::bssl::MakeSpan;
using ::bssl::MakeUnique;
using ::bssl::UniquePtr;

using ::cpp0::expected;
using ::cpp0::nullopt;
using ::cpp0::nullopt_t;
using ::cpp0::optional;
using ::cpp0::span;

namespace cpp0 {

namespace detail {

template <typename T>
struct fr_remove_ref { using type = T; };
template <typename T>
struct fr_remove_ref<T &> { using type = T; };
template <typename T>
struct fr_remove_ref<T &&> { using type = T; };

template <typename T>
struct fr_remove_const { using type = T; };
template <typename T>
struct fr_remove_const<const T> { using type = T; };

template <typename T>
struct fr_is_const { static constexpr bool value = false; };
template <typename T>
struct fr_is_const<const T> { static constexpr bool value = true; };

template <typename T>
struct fr_is_ptr { static constexpr bool value = false; };
template <typename T>
struct fr_is_ptr<T *> { static constexpr bool value = true; };
template <typename T>
struct fr_is_ptr<T * const> { static constexpr bool value = true; };

template <bool B, typename T = int>
struct fr_enable_if {};
template <typename T>
struct fr_enable_if<true, T> { using type = T; };

}  // namespace detail

template <typename Sig>
class function_ref;

template <typename Ret, typename... Args>
class function_ref<Ret(Args...)> {
 private:
  void * m_env;
  Ret (*m_fn)(void *, Args...);

  template <typename RawFn>
  static Ret call_obj(void * env, Args... args) {
    return (*reinterpret_cast<RawFn *>(env))(args...);
  }

  static Ret call_fnptr(void * env, Args... args) {
    return (reinterpret_cast<Ret (*)(Args...)>(env))(args...);
  }

 public:
  constexpr function_ref() noexcept : m_env(nullptr), m_fn(nullptr) {}
  constexpr function_ref(decltype(nullptr)) noexcept : m_env(nullptr), m_fn(nullptr) {}

  function_ref(Ret (*fp)(Args...)) noexcept
      : m_env(reinterpret_cast<void *>(fp)),
        m_fn(fp == nullptr ? nullptr : &call_fnptr) {}

  template <typename Fn,
            typename Raw = typename detail::fr_remove_ref<Fn>::type,
            typename RawNoC = typename detail::fr_remove_const<Raw>::type,
            typename detail::fr_enable_if<
                !detail::is_same<RawNoC, function_ref<Ret(Args...)>>::value &&
                !detail::fr_is_ptr<Raw>::value &&
                !detail::is_same<RawNoC, decltype(nullptr)>::value,
                int>::type = 0>
  function_ref(Fn && fn) noexcept
      : m_env(const_cast<void *>(reinterpret_cast<const void *>(&fn))),
        m_fn(&call_obj<Raw>) {}

  explicit constexpr operator bool() const noexcept { return m_fn != nullptr; }
  constexpr bool operator==(decltype(nullptr)) const noexcept { return m_fn == nullptr; }
  constexpr bool operator!=(decltype(nullptr)) const noexcept { return m_fn != nullptr; }

  Ret operator()(Args... args) const {
    check(m_fn != nullptr);
    return m_fn(m_env, args...);
  }
};

}  // namespace cpp0

using ::cpp0::function_ref;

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
