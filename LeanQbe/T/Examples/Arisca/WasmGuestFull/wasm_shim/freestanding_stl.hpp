#pragma once

// Self-contained freestanding C++20 STL shim for 0-WASI wasm32-unknown-unknown.
// Zero OS calls, zero exceptions, zero RTTI, zero floats, zero virtual functions /
// function-pointer tables (ensuring 0 Wasm tables and 0 call_indirect instructions).

#include <stddef.h>
#include <stdint.h>

#if defined(__clang__)
#pragma clang unsafe_buffer_usage begin
#endif

extern "C" {
void* memcpy(void* dst, const void* src, size_t n);
void* memmove(void* dst, const void* src, size_t n);
void* memset(void* dst, int ch, size_t n);
int memcmp(const void* a, const void* b, size_t n);
}

namespace std {

using ::int16_t;
using ::int32_t;
using ::int64_t;
using ::int8_t;
using ::ptrdiff_t;
using ::size_t;
using ::uint16_t;
using ::uint32_t;
using ::uint64_t;
using ::uint8_t;
using ::uintptr_t;
using nullptr_t = decltype(nullptr);

enum class align_val_t : size_t {};

}  // namespace std

// Placement and global allocation operators (definitions live in wasm_entry.cpp).
inline void* operator new(std::size_t, void* p) noexcept { return p; }
inline void* operator new[](std::size_t, void* p) noexcept { return p; }
inline void operator delete(void*, void*) noexcept {}
inline void operator delete[](void*, void*) noexcept {}

void* operator new(std::size_t n);
void* operator new[](std::size_t n);
void* operator new(std::size_t n, std::align_val_t al);
void* operator new[](std::size_t n, std::align_val_t al);
void operator delete(void* p) noexcept;
void operator delete[](void* p) noexcept;
void operator delete(void* p, std::size_t) noexcept;
void operator delete[](void* p, std::size_t) noexcept;
void operator delete(void* p, std::align_val_t) noexcept;
void operator delete[](void* p, std::align_val_t) noexcept;
void operator delete(void* p, std::size_t, std::align_val_t) noexcept;
void operator delete[](void* p, std::size_t, std::align_val_t) noexcept;

namespace std {

// ---------------------------------------------------------------------------
// initializer_list (exact compiler-recognized layout: begin_, size_)
// ---------------------------------------------------------------------------
template <class T>
class initializer_list {
  const T* begin_;
  size_t size_;

  constexpr initializer_list(const T* b, size_t s) noexcept : begin_(b), size_(s) {}

 public:
  using value_type = T;
  using reference = const T&;
  using const_reference = const T&;
  using size_type = size_t;
  using iterator = const T*;
  using const_iterator = const T*;

  constexpr initializer_list() noexcept : begin_(nullptr), size_(0) {}
  constexpr size_t size() const noexcept { return size_; }
  constexpr const T* begin() const noexcept { return begin_; }
  constexpr const T* end() const noexcept { return begin_ + size_; }
};

// ---------------------------------------------------------------------------
// type_traits
// ---------------------------------------------------------------------------
template <class T, T V>
struct integral_constant {
  static constexpr T value = V;
  using value_type = T;
  using type = integral_constant;
  constexpr operator value_type() const noexcept { return value; }
};

using true_type = integral_constant<bool, true>;
using false_type = integral_constant<bool, false>;

template <bool B, class T = void>
struct enable_if {};
template <class T>
struct enable_if<true, T> {
  using type = T;
};
template <bool B, class T = void>
using enable_if_t = typename enable_if<B, T>::type;

template <bool B, class T, class F>
struct conditional {
  using type = T;
};
template <class T, class F>
struct conditional<false, T, F> {
  using type = F;
};
template <bool B, class T, class F>
using conditional_t = typename conditional<B, T, F>::type;

template <class T, class U>
struct is_same : false_type {};
template <class T>
struct is_same<T, T> : true_type {};
template <class T, class U>
inline constexpr bool is_same_v = is_same<T, U>::value;

template <class T>
struct remove_reference {
  using type = T;
};
template <class T>
struct remove_reference<T&> {
  using type = T;
};
template <class T>
struct remove_reference<T&&> {
  using type = T;
};
template <class T>
using remove_reference_t = typename remove_reference<T>::type;

template <class T>
struct remove_const {
  using type = T;
};
template <class T>
struct remove_const<const T> {
  using type = T;
};
template <class T>
using remove_const_t = typename remove_const<T>::type;

template <class T>
struct remove_volatile {
  using type = T;
};
template <class T>
struct remove_volatile<volatile T> {
  using type = T;
};
template <class T>
using remove_volatile_t = typename remove_volatile<T>::type;

template <class T>
struct remove_cv {
  using type = remove_volatile_t<remove_const_t<T>>;
};
template <class T>
using remove_cv_t = typename remove_cv<T>::type;

template <class T>
using remove_cvref_t = remove_cv_t<remove_reference_t<T>>;

template <class T>
struct is_const : false_type {};
template <class T>
struct is_const<const T> : true_type {};
template <class T>
inline constexpr bool is_const_v = is_const<T>::value;

template <class T>
struct is_array : false_type {};
template <class T>
struct is_array<T[]> : true_type {};
template <class T, size_t N>
struct is_array<T[N]> : true_type {};

template <class T>
struct remove_extent {
  using type = T;
};
template <class T>
struct remove_extent<T[]> {
  using type = T;
};
template <class T, size_t N>
struct remove_extent<T[N]> {
  using type = T;
};
template <class T>
using remove_extent_t = typename remove_extent<T>::type;

template <class T>
struct is_integral : false_type {};
template <> struct is_integral<bool> : true_type {};
template <> struct is_integral<char> : true_type {};
template <> struct is_integral<signed char> : true_type {};
template <> struct is_integral<unsigned char> : true_type {};
template <> struct is_integral<short> : true_type {};
template <> struct is_integral<unsigned short> : true_type {};
template <> struct is_integral<int> : true_type {};
template <> struct is_integral<unsigned int> : true_type {};
template <> struct is_integral<long> : true_type {};
template <> struct is_integral<unsigned long> : true_type {};
template <> struct is_integral<long long> : true_type {};
template <> struct is_integral<unsigned long long> : true_type {};
template <class T>
inline constexpr bool is_integral_v = is_integral<remove_cv_t<T>>::value;

template <class T>
struct is_trivially_copyable : integral_constant<bool, __is_trivially_copyable(T)> {};
template <class T>
inline constexpr bool is_trivially_copyable_v = is_trivially_copyable<T>::value;

template <class T>
struct is_trivially_destructible : integral_constant<bool, __is_trivially_destructible(T)> {};
template <class T>
inline constexpr bool is_trivially_destructible_v = is_trivially_destructible<T>::value;

template <class From, class To>
struct is_convertible : integral_constant<bool, __is_convertible_to(From, To)> {};
template <class From, class To>
inline constexpr bool is_convertible_v = is_convertible<From, To>::value;

template <class T>
struct decay {
  using U = remove_reference_t<T>;
  using type = conditional_t<is_array<U>::value, remove_extent_t<U>*, remove_cv_t<U>>;
};
template <class T>
using decay_t = typename decay<T>::type;

template <class T>
T&& declval() noexcept;

// ---------------------------------------------------------------------------
// utility
// ---------------------------------------------------------------------------
template <class T>
constexpr remove_reference_t<T>&& move(T&& t) noexcept {
  return static_cast<remove_reference_t<T>&&>(t);
}

template <class T>
constexpr T&& forward(remove_reference_t<T>& t) noexcept {
  return static_cast<T&&>(t);
}

template <class T>
constexpr T&& forward(remove_reference_t<T>&& t) noexcept {
  return static_cast<T&&>(t);
}

template <class T>
constexpr void swap(T& a, T& b) noexcept {
  T tmp = move(a);
  a = move(b);
  b = move(tmp);
}

template <class T, class U = T>
constexpr T exchange(T& obj, U&& new_value) {
  T old_value = move(obj);
  obj = forward<U>(new_value);
  return old_value;
}

template <size_t I>
struct in_place_index_t {
  explicit in_place_index_t() = default;
};

template <size_t I>
inline constexpr in_place_index_t<I> in_place_index{};

template <class T1, class T2>
struct pair {
  using first_type = T1;
  using second_type = T2;

  T1 first;
  T2 second;

  constexpr pair() : first(), second() {}
  constexpr pair(const T1& a, const T2& b) : first(a), second(b) {}

  template <
      class U1,
      class U2,
      enable_if_t<is_convertible_v<U1&&, T1> && is_convertible_v<U2&&, T2>, int> = 0>
  constexpr pair(U1&& a, U2&& b) : first(forward<U1>(a)), second(forward<U2>(b)) {}

  template <
      class U1,
      class U2,
      enable_if_t<is_convertible_v<const U1&, T1> && is_convertible_v<const U2&, T2>, int> = 0>
  constexpr pair(const pair<U1, U2>& p) : first(p.first), second(p.second) {}

  template <
      class U1,
      class U2,
      enable_if_t<is_convertible_v<U1&&, T1> && is_convertible_v<U2&&, T2>, int> = 0>
  constexpr pair(pair<U1, U2>&& p) : first(forward<U1>(p.first)), second(forward<U2>(p.second)) {}

  constexpr pair(const pair&) = default;
  constexpr pair(pair&&) = default;
  constexpr pair& operator=(const pair&) = default;
  constexpr pair& operator=(pair&&) = default;
};

template <class T1, class T2>
constexpr bool operator==(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return a.first == b.first && a.second == b.second;
}

template <class T1, class T2>
constexpr bool operator!=(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return !(a == b);
}

template <class T1, class T2>
constexpr bool operator<(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return a.first < b.first || (!(b.first < a.first) && a.second < b.second);
}

template <class T1, class T2>
constexpr bool operator>(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return b < a;
}

template <class T1, class T2>
constexpr bool operator<=(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return !(b < a);
}

template <class T1, class T2>
constexpr bool operator>=(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return !(a < b);
}

// ---------------------------------------------------------------------------
// compare (C++20 strong_ordering / weak_ordering / partial_ordering)
// ---------------------------------------------------------------------------
namespace detail {
struct CmpZero {
  constexpr CmpZero(int CmpZero::*) noexcept {}
};
}  // namespace detail

class strong_ordering {
  signed char v_;
  constexpr explicit strong_ordering(signed char v) noexcept : v_(v) {}

 public:
  static const strong_ordering less;
  static const strong_ordering equal;
  static const strong_ordering equivalent;
  static const strong_ordering greater;

  friend constexpr bool operator==(strong_ordering a, strong_ordering b) noexcept = default;
  friend constexpr bool operator==(strong_ordering a, detail::CmpZero) noexcept { return a.v_ == 0; }
  friend constexpr bool operator==(detail::CmpZero, strong_ordering a) noexcept { return 0 == a.v_; }
  friend constexpr bool operator!=(strong_ordering a, detail::CmpZero) noexcept { return a.v_ != 0; }
  friend constexpr bool operator!=(detail::CmpZero, strong_ordering a) noexcept { return 0 != a.v_; }
  friend constexpr bool operator<(strong_ordering a, detail::CmpZero) noexcept { return a.v_ < 0; }
  friend constexpr bool operator<(detail::CmpZero, strong_ordering a) noexcept { return 0 < a.v_; }
  friend constexpr bool operator<=(strong_ordering a, detail::CmpZero) noexcept { return a.v_ <= 0; }
  friend constexpr bool operator<=(detail::CmpZero, strong_ordering a) noexcept { return 0 <= a.v_; }
  friend constexpr bool operator>(strong_ordering a, detail::CmpZero) noexcept { return a.v_ > 0; }
  friend constexpr bool operator>(detail::CmpZero, strong_ordering a) noexcept { return 0 > a.v_; }
  friend constexpr bool operator>=(strong_ordering a, detail::CmpZero) noexcept { return a.v_ >= 0; }
  friend constexpr bool operator>=(detail::CmpZero, strong_ordering a) noexcept { return 0 >= a.v_; }
  friend constexpr strong_ordering operator<=>(strong_ordering a, detail::CmpZero) noexcept {
    return a;
  }
  friend constexpr strong_ordering operator<=>(detail::CmpZero, strong_ordering a) noexcept {
    return strong_ordering(static_cast<signed char>(-a.v_));
  }
};

inline constexpr strong_ordering strong_ordering::less{-1};
inline constexpr strong_ordering strong_ordering::equal{0};
inline constexpr strong_ordering strong_ordering::equivalent{0};
inline constexpr strong_ordering strong_ordering::greater{1};

// ---------------------------------------------------------------------------
// limits
// ---------------------------------------------------------------------------
template <class T>
struct numeric_limits;

template <> struct numeric_limits<uint8_t> {
  static constexpr uint8_t min() noexcept { return 0; }
  static constexpr uint8_t max() noexcept { return UINT8_MAX; }
};
template <> struct numeric_limits<uint16_t> {
  static constexpr uint16_t min() noexcept { return 0; }
  static constexpr uint16_t max() noexcept { return UINT16_MAX; }
};
template <> struct numeric_limits<unsigned int> {
  static constexpr unsigned int min() noexcept { return 0U; }
  static constexpr unsigned int max() noexcept { return ~0U; }
};
template <> struct numeric_limits<unsigned long> {
  static constexpr unsigned long min() noexcept { return 0UL; }
  static constexpr unsigned long max() noexcept { return ~0UL; }
};
template <> struct numeric_limits<unsigned long long> {
  static constexpr unsigned long long min() noexcept { return 0ULL; }
  static constexpr unsigned long long max() noexcept { return ~0ULL; }
};
template <> struct numeric_limits<int8_t> {
  static constexpr int8_t min() noexcept { return INT8_MIN; }
  static constexpr int8_t max() noexcept { return INT8_MAX; }
};
template <> struct numeric_limits<int16_t> {
  static constexpr int16_t min() noexcept { return INT16_MIN; }
  static constexpr int16_t max() noexcept { return INT16_MAX; }
};
template <> struct numeric_limits<int> {
  static constexpr int min() noexcept { return INT32_MIN; }
  static constexpr int max() noexcept { return INT32_MAX; }
};
template <> struct numeric_limits<long> {
  static constexpr long min() noexcept { return static_cast<long>(~((~0UL) >> 1U)); }
  static constexpr long max() noexcept { return static_cast<long>((~0UL) >> 1U); }
};
template <> struct numeric_limits<long long> {
  static constexpr long long min() noexcept { return INT64_MIN; }
  static constexpr long long max() noexcept { return INT64_MAX; }
};

// ---------------------------------------------------------------------------
// array (must be aggregate)
// ---------------------------------------------------------------------------
template <class T, size_t N>
struct array {
  T elems_[N];

  using value_type = T;
  using size_type = size_t;
  using iterator = T*;
  using const_iterator = const T*;

  constexpr T* data() noexcept { return elems_; }
  constexpr const T* data() const noexcept { return elems_; }
  constexpr size_t size() const noexcept { return N; }
  constexpr bool empty() const noexcept { return N == 0; }
  constexpr T* begin() noexcept { return elems_; }
  constexpr const T* begin() const noexcept { return elems_; }
  constexpr T* end() noexcept { return elems_ + N; }
  constexpr const T* end() const noexcept { return elems_ + N; }
  constexpr T& operator[](size_t i) noexcept { return elems_[i]; }
  constexpr const T& operator[](size_t i) const noexcept { return elems_[i]; }
  constexpr T& front() noexcept { return elems_[0]; }
  constexpr const T& front() const noexcept { return elems_[0]; }
  constexpr T& back() noexcept { return elems_[N - 1]; }
  constexpr const T& back() const noexcept { return elems_[N - 1]; }
};

template <class T, size_t N>
constexpr bool operator==(const array<T, N>& a, const array<T, N>& b) {
  for (size_t i = 0; i < N; ++i) {
    if (!(a[i] == b[i])) return false;
  }
  return true;
}

template <class T, size_t N>
constexpr bool operator<(const array<T, N>& a, const array<T, N>& b) {
  for (size_t i = 0; i < N; ++i) {
    if (a[i] < b[i]) return true;
    if (b[i] < a[i]) return false;
  }
  return false;
}

template <class T, size_t N>
constexpr strong_ordering operator<=>(const array<T, N>& a, const array<T, N>& b) {
  for (size_t i = 0; i < N; ++i) {
    if (a[i] < b[i]) return strong_ordering::less;
    if (b[i] < a[i]) return strong_ordering::greater;
  }
  return strong_ordering::equal;
}

// ---------------------------------------------------------------------------
// optional
// ---------------------------------------------------------------------------
struct nullopt_t {
  explicit constexpr nullopt_t(int) noexcept {}
};
inline constexpr nullopt_t nullopt{0};

template <class T>
class optional {
  union Storage {
    unsigned char dummy_;
    T val_;
    constexpr Storage() noexcept : dummy_(0) {}
    constexpr ~Storage() requires is_trivially_destructible_v<T> = default;
    constexpr ~Storage() {}
    template <class... Args>
    constexpr explicit Storage(in_place_index_t<0>, Args&&... args) : val_(forward<Args>(args)...) {}
  };
  Storage st_;
  bool has_{false};

  constexpr T* ptr() noexcept { return &st_.val_; }
  constexpr const T* ptr() const noexcept { return &st_.val_; }

 public:
  using value_type = T;

  constexpr optional() noexcept : st_(), has_(false) {}
  constexpr optional(nullopt_t) noexcept : st_(), has_(false) {}

  constexpr optional(const T& v) : st_(in_place_index<0>, v), has_(true) {}
  constexpr optional(T&& v) : st_(in_place_index<0>, move(v)), has_(true) {}

  template <
      class U,
      enable_if_t<
          !is_same_v<remove_cvref_t<U>, optional<T>> &&
              !is_same_v<remove_cvref_t<U>, nullopt_t> && is_convertible_v<U&&, T>,
          int> = 0>
  constexpr optional(U&& v) : st_(in_place_index<0>, forward<U>(v)), has_(true) {}

  constexpr optional(const optional& o) : st_(), has_(o.has_) {
    if (has_) ::new (static_cast<void*>(&st_.val_)) T(*o.ptr());
  }

  constexpr optional(optional&& o) noexcept : st_(), has_(o.has_) {
    if (has_) ::new (static_cast<void*>(&st_.val_)) T(move(*o.ptr()));
  }

  constexpr ~optional() requires is_trivially_destructible_v<T> = default;
  constexpr ~optional() { reset(); }

  constexpr void reset() noexcept {
    if (has_) {
      if constexpr (!is_trivially_destructible_v<T>) ptr()->~T();
      has_ = false;
    }
  }

  constexpr optional& operator=(nullopt_t) noexcept {
    reset();
    return *this;
  }

  constexpr optional& operator=(const optional& o) {
    if (this == &o) return *this;
    if (o.has_) {
      if (has_) {
        *ptr() = *o.ptr();
      } else {
        ::new (static_cast<void*>(&st_.val_)) T(*o.ptr());
        has_ = true;
      }
    } else {
      reset();
    }
    return *this;
  }

  constexpr optional& operator=(optional&& o) noexcept {
    if (this == &o) return *this;
    if (o.has_) {
      if (has_) {
        *ptr() = move(*o.ptr());
      } else {
        ::new (static_cast<void*>(&st_.val_)) T(move(*o.ptr()));
        has_ = true;
      }
    } else {
      reset();
    }
    return *this;
  }

  template <
      class U,
      enable_if_t<
          !is_same_v<remove_cvref_t<U>, optional<T>> &&
              !is_same_v<remove_cvref_t<U>, nullopt_t> && is_convertible_v<U&&, T>,
          int> = 0>
  constexpr optional& operator=(U&& v) {
    if (has_) {
      *ptr() = forward<U>(v);
    } else {
      ::new (static_cast<void*>(&st_.val_)) T(forward<U>(v));
      has_ = true;
    }
    return *this;
  }

  template <class... Args>
  constexpr T& emplace(Args&&... args) {
    reset();
    ::new (static_cast<void*>(&st_.val_)) T(forward<Args>(args)...);
    has_ = true;
    return *ptr();
  }

  constexpr bool has_value() const noexcept { return has_; }
  constexpr explicit operator bool() const noexcept { return has_; }

  constexpr T& operator*() noexcept { return *ptr(); }
  constexpr const T& operator*() const noexcept { return *ptr(); }
  constexpr T* operator->() noexcept { return ptr(); }
  constexpr const T* operator->() const noexcept { return ptr(); }

  constexpr T& value() {
    if (!has_) __builtin_trap();
    return *ptr();
  }
  constexpr const T& value() const {
    if (!has_) __builtin_trap();
    return *ptr();
  }

  template <class U>
  constexpr T value_or(U&& def) const {
    return has_ ? *ptr() : static_cast<T>(forward<U>(def));
  }
};

template <class T>
bool operator==(const optional<T>& a, const optional<T>& b) {
  if (a.has_value() != b.has_value()) return false;
  return !a.has_value() || (*a == *b);
}

// ---------------------------------------------------------------------------
// variant (zero function pointers / zero call_indirect!)
// ---------------------------------------------------------------------------
struct monostate {
  constexpr bool operator==(const monostate&) const noexcept = default;
  constexpr strong_ordering operator<=>(const monostate&) const noexcept = default;
};

namespace detail {

template <size_t I, class... Ts>
struct TypeAt;
template <class T, class... Rest>
struct TypeAt<0, T, Rest...> {
  using type = T;
};
template <size_t I, class T, class... Rest>
struct TypeAt<I, T, Rest...> {
  using type = typename TypeAt<I - 1, Rest...>::type;
};
template <size_t I, class... Ts>
using TypeAtT = typename TypeAt<I, Ts...>::type;

template <class Target, size_t I, class... Ts>
struct FindType;
template <class Target, size_t I>
struct FindType<Target, I> {
  static constexpr size_t value = static_cast<size_t>(-1);
};
template <class Target, size_t I, class Head, class... Tail>
struct FindType<Target, I, Head, Tail...> {
  static constexpr size_t value =
      is_same_v<Target, Head> ? I : FindType<Target, I + 1, Tail...>::value;
};

template <class... Ts>
constexpr size_t max_sizeof() noexcept {
  size_t m = 1;
  ((m = sizeof(Ts) > m ? sizeof(Ts) : m), ...);
  return m;
}

template <class... Ts>
constexpr size_t max_alignof() noexcept {
  size_t m = 1;
  ((m = alignof(Ts) > m ? alignof(Ts) : m), ...);
  return m;
}

template <size_t I, class... Ts>
inline void variant_destroy(uint8_t idx, void* buf) noexcept {
  if constexpr (I < sizeof...(Ts)) {
    if (idx == I) {
      using T = TypeAtT<I, Ts...>;
      reinterpret_cast<T*>(buf)->~T();
    } else {
      variant_destroy<I + 1, Ts...>(idx, buf);
    }
  }
}

template <size_t I, class... Ts>
inline void variant_copy_ctor(uint8_t idx, void* dst, const void* src) {
  if constexpr (I < sizeof...(Ts)) {
    if (idx == I) {
      using T = TypeAtT<I, Ts...>;
      ::new (dst) T(*reinterpret_cast<const T*>(src));
    } else {
      variant_copy_ctor<I + 1, Ts...>(idx, dst, src);
    }
  }
}

template <size_t I, class... Ts>
inline void variant_move_ctor(uint8_t idx, void* dst, void* src) noexcept {
  if constexpr (I < sizeof...(Ts)) {
    if (idx == I) {
      using T = TypeAtT<I, Ts...>;
      ::new (dst) T(move(*reinterpret_cast<T*>(src)));
    } else {
      variant_move_ctor<I + 1, Ts...>(idx, dst, src);
    }
  }
}

}  // namespace detail

template <class... Ts>
class variant {
  alignas(detail::max_alignof<Ts...>()) unsigned char buf_[detail::max_sizeof<Ts...>()];
  uint8_t idx_{0};

 public:
  variant() : idx_(0) {
    using T0 = detail::TypeAtT<0, Ts...>;
    ::new (static_cast<void*>(buf_)) T0();
  }

  template <size_t I, class... Args>
  explicit variant(in_place_index_t<I>, Args&&... args) : idx_(static_cast<uint8_t>(I)) {
    using TI = detail::TypeAtT<I, Ts...>;
    ::new (static_cast<void*>(buf_)) TI(forward<Args>(args)...);
  }

  template <
      class U,
      size_t I = detail::FindType<remove_cvref_t<U>, 0, Ts...>::value,
      enable_if_t<I != static_cast<size_t>(-1), int> = 0>
  variant(U&& v) : idx_(static_cast<uint8_t>(I)) {
    using TI = detail::TypeAtT<I, Ts...>;
    ::new (static_cast<void*>(buf_)) TI(forward<U>(v));
  }

  variant(const variant& o) : idx_(o.idx_) {
    detail::variant_copy_ctor<0, Ts...>(idx_, buf_, o.buf_);
  }

  variant(variant&& o) noexcept : idx_(o.idx_) {
    detail::variant_move_ctor<0, Ts...>(idx_, buf_, o.buf_);
  }

  ~variant() { detail::variant_destroy<0, Ts...>(idx_, buf_); }

  variant& operator=(const variant& o) {
    if (this == &o) return *this;
    detail::variant_destroy<0, Ts...>(idx_, buf_);
    idx_ = o.idx_;
    detail::variant_copy_ctor<0, Ts...>(idx_, buf_, o.buf_);
    return *this;
  }

  variant& operator=(variant&& o) noexcept {
    if (this == &o) return *this;
    detail::variant_destroy<0, Ts...>(idx_, buf_);
    idx_ = o.idx_;
    detail::variant_move_ctor<0, Ts...>(idx_, buf_, o.buf_);
    return *this;
  }

  size_t index() const noexcept { return static_cast<size_t>(idx_); }

  template <size_t I, class... Args>
  detail::TypeAtT<I, Ts...>& emplace(Args&&... args) {
    detail::variant_destroy<0, Ts...>(idx_, buf_);
    idx_ = static_cast<uint8_t>(I);
    using TI = detail::TypeAtT<I, Ts...>;
    ::new (static_cast<void*>(buf_)) TI(forward<Args>(args)...);
    return *reinterpret_cast<TI*>(buf_);
  }

  template <size_t I>
  detail::TypeAtT<I, Ts...>* ptr_at() noexcept {
    return idx_ == I ? reinterpret_cast<detail::TypeAtT<I, Ts...>*>(buf_) : nullptr;
  }
  template <size_t I>
  const detail::TypeAtT<I, Ts...>* ptr_at() const noexcept {
    return idx_ == I ? reinterpret_cast<const detail::TypeAtT<I, Ts...>*>(buf_) : nullptr;
  }
};

template <size_t I, class... Ts>
inline detail::TypeAtT<I, Ts...>* get_if(variant<Ts...>* v) noexcept {
  return v ? v->template ptr_at<I>() : nullptr;
}

template <size_t I, class... Ts>
inline const detail::TypeAtT<I, Ts...>* get_if(const variant<Ts...>* v) noexcept {
  return v ? v->template ptr_at<I>() : nullptr;
}

template <class T, class... Ts>
inline T* get_if(variant<Ts...>* v) noexcept {
  constexpr size_t I = detail::FindType<T, 0, Ts...>::value;
  return v ? v->template ptr_at<I>() : nullptr;
}

template <class T, class... Ts>
inline const T* get_if(const variant<Ts...>* v) noexcept {
  constexpr size_t I = detail::FindType<T, 0, Ts...>::value;
  return v ? v->template ptr_at<I>() : nullptr;
}

template <size_t I, class... Ts>
inline detail::TypeAtT<I, Ts...>& get(variant<Ts...>& v) {
  auto* p = v.template ptr_at<I>();
  if (!p) __builtin_trap();
  return *p;
}

template <size_t I, class... Ts>
inline const detail::TypeAtT<I, Ts...>& get(const variant<Ts...>& v) {
  const auto* p = v.template ptr_at<I>();
  if (!p) __builtin_trap();
  return *p;
}

template <size_t I, class... Ts>
inline detail::TypeAtT<I, Ts...>&& get(variant<Ts...>&& v) {
  auto* p = v.template ptr_at<I>();
  if (!p) __builtin_trap();
  return move(*p);
}

template <class T, class... Ts>
inline T& get(variant<Ts...>& v) {
  return get<detail::FindType<T, 0, Ts...>::value>(v);
}

template <class T, class... Ts>
inline const T& get(const variant<Ts...>& v) {
  return get<detail::FindType<T, 0, Ts...>::value>(v);
}

template <class T, class... Ts>
inline T&& get(variant<Ts...>&& v) {
  return get<detail::FindType<T, 0, Ts...>::value>(move(v));
}

template <class T, class... Ts>
inline bool holds_alternative(const variant<Ts...>& v) noexcept {
  return v.index() == detail::FindType<T, 0, Ts...>::value;
}

// ---------------------------------------------------------------------------
// vector
// ---------------------------------------------------------------------------
template <class T>
class vector {
  T* data_{nullptr};
  size_t size_{0};
  size_t cap_{0};

  static T* alloc_raw(size_t n) {
    if (n == 0) return nullptr;
    if constexpr (alignof(T) > __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
      return static_cast<T*>(::operator new(n * sizeof(T), align_val_t{alignof(T)}));
    } else {
      return static_cast<T*>(::operator new(n * sizeof(T)));
    }
  }

  static void free_raw(T* p) noexcept {
    if (!p) return;
    if constexpr (alignof(T) > __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
      ::operator delete(static_cast<void*>(p), align_val_t{alignof(T)});
    } else {
      ::operator delete(static_cast<void*>(p));
    }
  }

  void destroy_range(T* first, T* last) noexcept {
    if constexpr (!is_trivially_destructible_v<T>) {
      for (T* p = first; p != last; ++p) p->~T();
    }
  }

  void reallocate(size_t new_cap) {
    T* new_data = alloc_raw(new_cap);
    if constexpr (is_trivially_copyable_v<T>) {
      if (size_ > 0) ::memcpy(new_data, data_, size_ * sizeof(T));
    } else {
      for (size_t i = 0; i < size_; ++i) {
        ::new (static_cast<void*>(new_data + i)) T(move(data_[i]));
      }
      destroy_range(data_, data_ + size_);
    }
    free_raw(data_);
    data_ = new_data;
    cap_ = new_cap;
  }

  void ensure_grow(size_t min_cap) {
    if (min_cap <= cap_) return;
    size_t next = cap_ == 0 ? 4 : cap_ * 2;
    if (next < min_cap) next = min_cap;
    reallocate(next);
  }

 public:
  using value_type = T;
  using size_type = size_t;
  using iterator = T*;
  using const_iterator = const T*;

  vector() noexcept = default;

  explicit vector(size_t n) {
    if (n > 0) {
      data_ = alloc_raw(n);
      cap_ = n;
      size_ = n;
      for (size_t i = 0; i < n; ++i) ::new (static_cast<void*>(data_ + i)) T();
    }
  }

  vector(size_t n, const T& val) {
    if (n > 0) {
      data_ = alloc_raw(n);
      cap_ = n;
      size_ = n;
      for (size_t i = 0; i < n; ++i) ::new (static_cast<void*>(data_ + i)) T(val);
    }
  }

  vector(initializer_list<T> il) {
    if (il.size() > 0) {
      data_ = alloc_raw(il.size());
      cap_ = il.size();
      size_ = il.size();
      size_t i = 0;
      for (const T& x : il) ::new (static_cast<void*>(data_ + i++)) T(x);
    }
  }

  template <class It, enable_if_t<!is_integral_v<It>, int> = 0>
  vector(It first, It last) {
    for (It it = first; it != last; ++it) push_back(*it);
  }

  vector(const vector& o) {
    if (o.size_ > 0) {
      data_ = alloc_raw(o.size_);
      cap_ = o.size_;
      size_ = o.size_;
      if constexpr (is_trivially_copyable_v<T>) {
        ::memcpy(data_, o.data_, size_ * sizeof(T));
      } else {
        for (size_t i = 0; i < size_; ++i) ::new (static_cast<void*>(data_ + i)) T(o.data_[i]);
      }
    }
  }

  vector(vector&& o) noexcept : data_(o.data_), size_(o.size_), cap_(o.cap_) {
    o.data_ = nullptr;
    o.size_ = 0;
    o.cap_ = 0;
  }

  ~vector() {
    destroy_range(data_, data_ + size_);
    free_raw(data_);
  }

  vector& operator=(const vector& o) {
    if (this == &o) return *this;
    clear();
    if (o.size_ > cap_) {
      free_raw(data_);
      data_ = alloc_raw(o.size_);
      cap_ = o.size_;
    }
    if (o.size_ > 0) {
      if constexpr (is_trivially_copyable_v<T>) {
        ::memcpy(data_, o.data_, o.size_ * sizeof(T));
      } else {
        for (size_t i = 0; i < o.size_; ++i) ::new (static_cast<void*>(data_ + i)) T(o.data_[i]);
      }
    }
    size_ = o.size_;
    return *this;
  }

  vector& operator=(vector&& o) noexcept {
    if (this == &o) return *this;
    destroy_range(data_, data_ + size_);
    free_raw(data_);
    data_ = o.data_;
    size_ = o.size_;
    cap_ = o.cap_;
    o.data_ = nullptr;
    o.size_ = 0;
    o.cap_ = 0;
    return *this;
  }

  T* data() noexcept { return data_; }
  const T* data() const noexcept { return data_; }
  size_t size() const noexcept { return size_; }
  size_t capacity() const noexcept { return cap_; }
  bool empty() const noexcept { return size_ == 0; }

  T* begin() noexcept { return data_; }
  const T* begin() const noexcept { return data_; }
  T* end() noexcept { return data_ + size_; }
  const T* end() const noexcept { return data_ + size_; }

  T& operator[](size_t i) noexcept { return data_[i]; }
  const T& operator[](size_t i) const noexcept { return data_[i]; }
  T& front() noexcept { return data_[0]; }
  const T& front() const noexcept { return data_[0]; }
  T& back() noexcept { return data_[size_ - 1]; }
  const T& back() const noexcept { return data_[size_ - 1]; }

  void reserve(size_t n) {
    if (n > cap_) reallocate(n);
  }

  void clear() noexcept {
    destroy_range(data_, data_ + size_);
    size_ = 0;
  }

  void resize(size_t n) {
    if (n < size_) {
      destroy_range(data_ + n, data_ + size_);
      size_ = n;
    } else if (n > size_) {
      ensure_grow(n);
      for (size_t i = size_; i < n; ++i) ::new (static_cast<void*>(data_ + i)) T();
      size_ = n;
    }
  }

  void resize(size_t n, const T& val) {
    if (n < size_) {
      destroy_range(data_ + n, data_ + size_);
      size_ = n;
    } else if (n > size_) {
      ensure_grow(n);
      for (size_t i = size_; i < n; ++i) ::new (static_cast<void*>(data_ + i)) T(val);
      size_ = n;
    }
  }

  void assign(size_t n, const T& val) {
    clear();
    if (n > cap_) {
      free_raw(data_);
      data_ = alloc_raw(n);
      cap_ = n;
    }
    for (size_t i = 0; i < n; ++i) ::new (static_cast<void*>(data_ + i)) T(val);
    size_ = n;
  }

  template <class It, enable_if_t<!is_integral_v<It>, int> = 0>
  void assign(It first, It last) {
    clear();
    for (It it = first; it != last; ++it) push_back(*it);
  }

  void push_back(const T& v) {
    if (size_ == cap_) {
      T copy(v);
      ensure_grow(size_ + 1);
      ::new (static_cast<void*>(data_ + size_)) T(move(copy));
      ++size_;
      return;
    }
    ::new (static_cast<void*>(data_ + size_)) T(v);
    ++size_;
  }

  void push_back(T&& v) {
    if (size_ == cap_) {
      T moved(move(v));
      ensure_grow(size_ + 1);
      ::new (static_cast<void*>(data_ + size_)) T(move(moved));
      ++size_;
      return;
    }
    ::new (static_cast<void*>(data_ + size_)) T(move(v));
    ++size_;
  }

  template <class... Args>
  T& emplace_back(Args&&... args) {
    if (size_ == cap_) ensure_grow(size_ + 1);
    ::new (static_cast<void*>(data_ + size_)) T(forward<Args>(args)...);
    return data_[size_++];
  }

  void pop_back() noexcept {
    --size_;
    if constexpr (!is_trivially_destructible_v<T>) data_[size_].~T();
  }

  T* insert(const T* pos, const T& val) {
    const size_t idx = static_cast<size_t>(pos - data_);
    T copy(val);
    ensure_grow(size_ + 1);
    if (idx < size_) {
      ::new (static_cast<void*>(data_ + size_)) T(move(data_[size_ - 1]));
      for (size_t i = size_ - 1; i > idx; --i) data_[i] = move(data_[i - 1]);
      data_[idx] = move(copy);
    } else {
      ::new (static_cast<void*>(data_ + size_)) T(move(copy));
    }
    ++size_;
    return data_ + idx;
  }

  template <class It, enable_if_t<!is_integral_v<It>, int> = 0>
  T* insert(const T* pos, It first, It last) {
    const size_t idx = static_cast<size_t>(pos - data_);
    if (idx == size_) {
      for (It it = first; it != last; ++it) push_back(*it);
      return data_ + idx;
    }
    vector<T> tmp;
    for (It it = first; it != last; ++it) tmp.push_back(*it);
    const size_t cnt = tmp.size();
    if (cnt == 0) return data_ + idx;
    ensure_grow(size_ + cnt);
    for (size_t i = size_; i > idx; --i) {
      const size_t dst = i - 1 + cnt;
      if (dst >= size_) {
        ::new (static_cast<void*>(data_ + dst)) T(move(data_[i - 1]));
      } else {
        data_[dst] = move(data_[i - 1]);
      }
    }
    for (size_t i = 0; i < cnt; ++i) {
      const size_t dst = idx + i;
      if (dst >= size_) {
        ::new (static_cast<void*>(data_ + dst)) T(move(tmp[i]));
      } else {
        data_[dst] = move(tmp[i]);
      }
    }
    size_ += cnt;
    return data_ + idx;
  }

  T* erase(const T* pos) { return erase(pos, pos + 1); }

  T* erase(const T* first, const T* last) {
    const size_t idx = static_cast<size_t>(first - data_);
    const size_t cnt = static_cast<size_t>(last - first);
    if (cnt == 0) return data_ + idx;
    for (size_t i = idx; i + cnt < size_; ++i) data_[i] = move(data_[i + cnt]);
    destroy_range(data_ + (size_ - cnt), data_ + size_);
    size_ -= cnt;
    return data_ + idx;
  }
};

template <class T>
bool operator==(const vector<T>& a, const vector<T>& b) {
  if (a.size() != b.size()) return false;
  for (size_t i = 0; i < a.size(); ++i) {
    if (!(a[i] == b[i])) return false;
  }
  return true;
}

template <class T>
bool operator!=(const vector<T>& a, const vector<T>& b) {
  return !(a == b);
}

template <class T, class Pred>
inline size_t erase_if(vector<T>& v, Pred pred) {
  size_t w = 0;
  for (size_t i = 0; i < v.size(); ++i) {
    if (!pred(v[i])) {
      if (w != i) v[w] = move(v[i]);
      ++w;
    }
  }
  const size_t removed = v.size() - w;
  v.resize(w);
  return removed;
}

// ---------------------------------------------------------------------------
// span
// ---------------------------------------------------------------------------
inline constexpr size_t dynamic_extent = static_cast<size_t>(-1);

template <class T, size_t Extent = dynamic_extent>
class span {
  T* ptr_{nullptr};
  size_t size_{0};

 public:
  using element_type = T;
  using value_type = remove_cv_t<T>;
  using size_type = size_t;
  using iterator = T*;

  constexpr span() noexcept = default;
  constexpr span(T* ptr, size_t count) noexcept : ptr_(ptr), size_(count) {}

  template <size_t N>
  constexpr span(T (&arr)[N]) noexcept : ptr_(arr), size_(N) {}

  template <class U, size_t N, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  constexpr span(array<U, N>& arr) noexcept : ptr_(arr.data()), size_(N) {}

  template <class U, size_t N, enable_if_t<is_convertible_v<const U (*)[], T (*)[]>, int> = 0>
  constexpr span(const array<U, N>& arr) noexcept : ptr_(arr.data()), size_(N) {}

  template <class U, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  span(vector<U>& v) noexcept : ptr_(v.data()), size_(v.size()) {}

  template <class U, enable_if_t<is_convertible_v<const U (*)[], T (*)[]>, int> = 0>
  span(const vector<U>& v) noexcept : ptr_(v.data()), size_(v.size()) {}

  template <class U, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  constexpr span(span<U> other) noexcept : ptr_(other.data()), size_(other.size()) {}

  constexpr T* data() const noexcept { return ptr_; }
  constexpr size_t size() const noexcept { return size_; }
  constexpr bool empty() const noexcept { return size_ == 0; }
  constexpr T* begin() const noexcept { return ptr_; }
  constexpr T* end() const noexcept { return ptr_ + size_; }
  constexpr T& operator[](size_t i) const noexcept { return ptr_[i]; }
  constexpr T& front() const noexcept { return ptr_[0]; }
  constexpr T& back() const noexcept { return ptr_[size_ - 1]; }

  constexpr span<T> first(size_t count) const noexcept { return span<T>(ptr_, count); }
  constexpr span<T> last(size_t count) const noexcept {
    return span<T>(ptr_ + (size_ - count), count);
  }
  constexpr span<T> subspan(size_t offset, size_t count = dynamic_extent) const noexcept {
    const size_t n = (count == dynamic_extent) ? (size_ - offset) : count;
    return span<T>(ptr_ + offset, n);
  }
};

// ---------------------------------------------------------------------------
// string_view & string & to_string
// ---------------------------------------------------------------------------
class string;

class string_view {
  const char* data_{nullptr};
  size_t size_{0};

  static constexpr size_t cstrlen(const char* s) noexcept {
    size_t n = 0;
    while (s && s[n] != '\0') ++n;
    return n;
  }

 public:
  constexpr string_view() noexcept = default;
  constexpr string_view(const char* s) noexcept : data_(s), size_(cstrlen(s)) {}
  constexpr string_view(const char* s, size_t n) noexcept : data_(s), size_(n) {}

  constexpr const char* data() const noexcept { return data_; }
  constexpr size_t size() const noexcept { return size_; }
  constexpr bool empty() const noexcept { return size_ == 0; }
  constexpr const char* begin() const noexcept { return data_; }
  constexpr const char* end() const noexcept { return data_ + size_; }
  constexpr char operator[](size_t i) const noexcept { return data_[i]; }

  constexpr bool starts_with(char c) const noexcept { return size_ > 0 && data_[0] == c; }
  constexpr bool ends_with(string_view s) const noexcept {
    if (s.size_ > size_) return false;
    for (size_t i = 0; i < s.size_; ++i) {
      if (data_[size_ - s.size_ + i] != s.data_[i]) return false;
    }
    return true;
  }
};

inline constexpr bool operator==(string_view a, string_view b) noexcept {
  if (a.size() != b.size()) return false;
  for (size_t i = 0; i < a.size(); ++i) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

class string {
  vector<char> buf_;

  static size_t cstrlen(const char* s) noexcept {
    size_t n = 0;
    while (s && s[n] != '\0') ++n;
    return n;
  }

 public:
  string() = default;
  string(const char* s) {
    const size_t n = cstrlen(s);
    buf_.reserve(n);
    for (size_t i = 0; i < n; ++i) buf_.push_back(s[i]);
  }
  explicit string(string_view sv) {
    buf_.reserve(sv.size());
    for (size_t i = 0; i < sv.size(); ++i) buf_.push_back(sv[i]);
  }

  size_t size() const noexcept { return buf_.size(); }
  bool empty() const noexcept { return buf_.empty(); }
  void reserve(size_t n) { buf_.reserve(n); }
  void push_back(char c) { buf_.push_back(c); }
  char* begin() noexcept { return buf_.begin(); }
  const char* begin() const noexcept { return buf_.begin(); }
  char* end() noexcept { return buf_.end(); }
  const char* end() const noexcept { return buf_.end(); }
  const char* data() const noexcept { return buf_.data(); }

  string& operator+=(const string& o) {
    buf_.reserve(buf_.size() + o.buf_.size());
    for (char c : o.buf_) buf_.push_back(c);
    return *this;
  }
  string& operator+=(const char* s) {
    const size_t n = cstrlen(s);
    buf_.reserve(buf_.size() + n);
    for (size_t i = 0; i < n; ++i) buf_.push_back(s[i]);
    return *this;
  }
};

inline string operator+(const string& a, const string& b) {
  string r = a;
  r += b;
  return r;
}
inline string operator+(const string& a, const char* b) {
  string r = a;
  r += b;
  return r;
}
inline string operator+(const char* a, const string& b) {
  string r(a);
  r += b;
  return r;
}

namespace detail {
inline string u64_to_string(uint64_t v) {
  char tmp[24];
  size_t n = 0;
  do {
    tmp[n++] = static_cast<char>('0' + (v % 10ULL));
    v /= 10ULL;
  } while (v != 0ULL);
  string out;
  out.reserve(n);
  while (n > 0) out.push_back(tmp[--n]);
  return out;
}

inline string i64_to_string(int64_t v) {
  if (v < 0) {
    const uint64_t mag = static_cast<uint64_t>(-(v + 1LL)) + 1ULL;
    return string("-") + u64_to_string(mag);
  }
  return u64_to_string(static_cast<uint64_t>(v));
}
}  // namespace detail

inline string to_string(int v) { return detail::i64_to_string(v); }
inline string to_string(long v) { return detail::i64_to_string(v); }
inline string to_string(long long v) { return detail::i64_to_string(v); }
inline string to_string(unsigned int v) { return detail::u64_to_string(v); }
inline string to_string(unsigned long v) { return detail::u64_to_string(v); }
inline string to_string(unsigned long long v) { return detail::u64_to_string(v); }

// ---------------------------------------------------------------------------
// deque (ring buffer) & priority_queue (binary max-heap)
// ---------------------------------------------------------------------------
template <class T>
class deque {
  T* data_{nullptr};
  size_t head_{0};
  size_t size_{0};
  size_t cap_{0};

  void grow(size_t min_cap) {
    size_t next = cap_ == 0 ? 8 : cap_ * 2;
    while (next < min_cap) next *= 2;
    T* nd = static_cast<T*>(::operator new(next * sizeof(T)));
    for (size_t i = 0; i < size_; ++i) {
      ::new (static_cast<void*>(nd + i)) T(move(data_[(head_ + i) & (cap_ - 1)]));
      if constexpr (!is_trivially_destructible_v<T>) data_[(head_ + i) & (cap_ - 1)].~T();
    }
    if (data_) ::operator delete(static_cast<void*>(data_));
    data_ = nd;
    head_ = 0;
    cap_ = next;
  }

 public:
  deque() noexcept = default;

  template <class It, enable_if_t<!is_integral_v<It>, int> = 0>
  deque(It first, It last) {
    for (It it = first; it != last; ++it) push_back(*it);
  }

  ~deque() {
    if constexpr (!is_trivially_destructible_v<T>) {
      for (size_t i = 0; i < size_; ++i) data_[(head_ + i) & (cap_ - 1)].~T();
    }
    if (data_) ::operator delete(static_cast<void*>(data_));
  }

  deque(const deque&) = delete;
  deque& operator=(const deque&) = delete;

  bool empty() const noexcept { return size_ == 0; }
  size_t size() const noexcept { return size_; }

  T& front() noexcept { return data_[head_]; }
  const T& front() const noexcept { return data_[head_]; }

  void push_back(const T& v) {
    if (size_ == cap_) grow(size_ + 1);
    const size_t slot = (head_ + size_) & (cap_ - 1);
    ::new (static_cast<void*>(data_ + slot)) T(v);
    ++size_;
  }

  void push_back(T&& v) {
    if (size_ == cap_) grow(size_ + 1);
    const size_t slot = (head_ + size_) & (cap_ - 1);
    ::new (static_cast<void*>(data_ + slot)) T(move(v));
    ++size_;
  }

  void pop_front() noexcept {
    if constexpr (!is_trivially_destructible_v<T>) data_[head_].~T();
    head_ = (head_ + 1) & (cap_ - 1);
    --size_;
  }
};

template <class T, class Container = vector<T>>
class priority_queue {
  Container c_;

 public:
  bool empty() const noexcept { return c_.empty(); }
  size_t size() const noexcept { return c_.size(); }
  const T& top() const noexcept { return c_[0]; }

  void push(const T& val) {
    c_.push_back(val);
    size_t i = c_.size() - 1;
    while (i > 0) {
      const size_t p = (i - 1) / 2;
      if (c_[p] < c_[i]) {
        swap(c_[p], c_[i]);
        i = p;
      } else {
        break;
      }
    }
  }

  void push(T&& val) {
    c_.push_back(move(val));
    size_t i = c_.size() - 1;
    while (i > 0) {
      const size_t p = (i - 1) / 2;
      if (c_[p] < c_[i]) {
        swap(c_[p], c_[i]);
        i = p;
      } else {
        break;
      }
    }
  }

  void pop() {
    if (c_.size() <= 1) {
      c_.clear();
      return;
    }
    c_[0] = move(c_.back());
    c_.pop_back();
    size_t i = 0;
    const size_t n = c_.size();
    for (;;) {
      size_t largest = i;
      const size_t l = 2 * i + 1;
      const size_t r = 2 * i + 2;
      if (l < n && c_[largest] < c_[l]) largest = l;
      if (r < n && c_[largest] < c_[r]) largest = r;
      if (largest == i) break;
      swap(c_[i], c_[largest]);
      i = largest;
    }
  }
};

// ---------------------------------------------------------------------------
// shared_ptr (non-virtual control block -> 0 vtables, 0 call_indirect!)
// ---------------------------------------------------------------------------
template <class T>
class shared_ptr {
  using RawT = remove_const_t<T>;
  struct Ctrl {
    size_t refs;
    RawT obj;
  };
  Ctrl* ctrl_{nullptr};

  explicit shared_ptr(Ctrl* c) noexcept : ctrl_(c) {}

  template <class U, class... Args>
  friend shared_ptr<U> make_shared(Args&&... args);

  void release() noexcept {
    if (ctrl_) {
      if (--ctrl_->refs == 0) delete ctrl_;
      ctrl_ = nullptr;
    }
  }

 public:
  shared_ptr() noexcept = default;
  shared_ptr(const shared_ptr& o) noexcept : ctrl_(o.ctrl_) {
    if (ctrl_) ++ctrl_->refs;
  }
  shared_ptr(shared_ptr&& o) noexcept : ctrl_(o.ctrl_) { o.ctrl_ = nullptr; }
  ~shared_ptr() { release(); }

  shared_ptr& operator=(const shared_ptr& o) noexcept {
    if (this == &o) return *this;
    release();
    ctrl_ = o.ctrl_;
    if (ctrl_) ++ctrl_->refs;
    return *this;
  }
  shared_ptr& operator=(shared_ptr&& o) noexcept {
    if (this == &o) return *this;
    release();
    ctrl_ = o.ctrl_;
    o.ctrl_ = nullptr;
    return *this;
  }

  T* get() const noexcept { return ctrl_ ? &ctrl_->obj : nullptr; }
  T* operator->() const noexcept { return &ctrl_->obj; }
  T& operator*() const noexcept { return ctrl_->obj; }
  explicit operator bool() const noexcept { return ctrl_ != nullptr; }
};

template <class T, class... Args>
inline shared_ptr<T> make_shared(Args&&... args) {
  using Ctrl = typename shared_ptr<T>::Ctrl;
  return shared_ptr<T>(new Ctrl{1, remove_const_t<T>(forward<Args>(args)...)});
}

// ---------------------------------------------------------------------------
// AVL tree backing map<K, V> and set<K> (O(log n), sorted, zero vtables)
// ---------------------------------------------------------------------------
namespace detail {

template <class Node>
struct AvlIter {
  Node* cur{nullptr};

  auto& operator*() const noexcept { return cur->val; }
  auto* operator->() const noexcept { return &cur->val; }

  AvlIter& operator++() noexcept {
    if (!cur) return *this;
    if (cur->right) {
      cur = cur->right;
      while (cur->left) cur = cur->left;
    } else {
      Node* p = cur->parent;
      while (p && cur == p->right) {
        cur = p;
        p = p->parent;
      }
      cur = p;
    }
    return *this;
  }

  bool operator==(const AvlIter& o) const noexcept { return cur == o.cur; }
  bool operator!=(const AvlIter& o) const noexcept { return cur != o.cur; }
};

template <class Node>
inline int avl_h(const Node* n) noexcept {
  return n ? n->height : 0;
}

template <class Node>
inline void avl_update(Node* n) noexcept {
  const int hl = avl_h(n->left);
  const int hr = avl_h(n->right);
  n->height = 1 + (hl > hr ? hl : hr);
}

template <class Node>
inline Node* avl_rot_left(Node* x, Node*& root) noexcept {
  Node* y = x->right;
  x->right = y->left;
  if (y->left) y->left->parent = x;
  y->parent = x->parent;
  if (!x->parent) {
    root = y;
  } else if (x == x->parent->left) {
    x->parent->left = y;
  } else {
    x->parent->right = y;
  }
  y->left = x;
  x->parent = y;
  avl_update(x);
  avl_update(y);
  return y;
}

template <class Node>
inline Node* avl_rot_right(Node* y, Node*& root) noexcept {
  Node* x = y->left;
  y->left = x->right;
  if (x->right) x->right->parent = y;
  x->parent = y->parent;
  if (!y->parent) {
    root = x;
  } else if (y == y->parent->left) {
    y->parent->left = x;
  } else {
    y->parent->right = x;
  }
  x->right = y;
  y->parent = x;
  avl_update(y);
  avl_update(x);
  return x;
}

template <class Node>
inline void avl_rebalance_up(Node* p, Node*& root) noexcept {
  while (p) {
    avl_update(p);
    const int bf = avl_h(p->left) - avl_h(p->right);
    if (bf > 1) {
      if (avl_h(p->left->left) < avl_h(p->left->right)) {
        avl_rot_left(p->left, root);
      }
      p = avl_rot_right(p, root);
    } else if (bf < -1) {
      if (avl_h(p->right->right) < avl_h(p->right->left)) {
        avl_rot_right(p->right, root);
      }
      p = avl_rot_left(p, root);
    }
    p = p->parent;
  }
}

template <class Node>
inline void avl_destroy_iterative(Node* root) noexcept {
  Node* cur = root;
  while (cur) {
    if (cur->left) {
      cur = cur->left;
    } else if (cur->right) {
      cur = cur->right;
    } else {
      Node* p = cur->parent;
      if (p) {
        if (p->left == cur) p->left = nullptr;
        else p->right = nullptr;
      }
      delete cur;
      cur = p;
    }
  }
}

template <class Node>
inline Node* avl_leftmost(Node* n) noexcept {
  while (n && n->left) n = n->left;
  return n;
}

}  // namespace detail

template <class K, class V>
class map {
  struct Node {
    pair<const K, V> val;
    Node* left{nullptr};
    Node* right{nullptr};
    Node* parent{nullptr};
    int height{1};

    template <class... Args>
    explicit Node(const K& k, Args&&... args) : val(k, V(forward<Args>(args)...)) {}
    template <class... Args>
    explicit Node(K&& k, Args&&... args) : val(move(k), V(forward<Args>(args)...)) {}
  };

  Node* root_{nullptr};
  size_t size_{0};

  Node* find_node(const K& k) const noexcept {
    Node* cur = root_;
    while (cur) {
      if (k < cur->val.first) {
        cur = cur->left;
      } else if (cur->val.first < k) {
        cur = cur->right;
      } else {
        return cur;
      }
    }
    return nullptr;
  }

  template <class KArg, class... VArgs>
  pair<Node*, bool> insert_impl(KArg&& k, VArgs&&... vargs) {
    Node* parent = nullptr;
    Node* cur = root_;
    bool go_left = false;
    while (cur) {
      parent = cur;
      if (k < cur->val.first) {
        cur = cur->left;
        go_left = true;
      } else if (cur->val.first < k) {
        cur = cur->right;
        go_left = false;
      } else {
        return {cur, false};
      }
    }
    Node* nn = new Node(forward<KArg>(k), forward<VArgs>(vargs)...);
    nn->parent = parent;
    if (!parent) {
      root_ = nn;
    } else if (go_left) {
      parent->left = nn;
    } else {
      parent->right = nn;
    }
    ++size_;
    detail::avl_rebalance_up(parent, root_);
    return {nn, true};
  }

 public:
  using iterator = detail::AvlIter<Node>;
  using const_iterator = detail::AvlIter<const Node>;

  map() noexcept = default;
  ~map() { detail::avl_destroy_iterative(root_); }

  map(const map& o) {
    for (const auto& kv : o) emplace(kv.first, kv.second);
  }
  map(map&& o) noexcept : root_(o.root_), size_(o.size_) {
    o.root_ = nullptr;
    o.size_ = 0;
  }
  map& operator=(const map& o) {
    if (this == &o) return *this;
    detail::avl_destroy_iterative(root_);
    root_ = nullptr;
    size_ = 0;
    for (const auto& kv : o) emplace(kv.first, kv.second);
    return *this;
  }
  map& operator=(map&& o) noexcept {
    if (this == &o) return *this;
    detail::avl_destroy_iterative(root_);
    root_ = o.root_;
    size_ = o.size_;
    o.root_ = nullptr;
    o.size_ = 0;
    return *this;
  }

  size_t size() const noexcept { return size_; }
  bool empty() const noexcept { return size_ == 0; }

  iterator begin() noexcept { return iterator{detail::avl_leftmost(root_)}; }
  const_iterator begin() const noexcept { return const_iterator{detail::avl_leftmost(root_)}; }
  iterator end() noexcept { return iterator{nullptr}; }
  const_iterator end() const noexcept { return const_iterator{nullptr}; }

  iterator find(const K& k) noexcept { return iterator{find_node(k)}; }
  const_iterator find(const K& k) const noexcept { return const_iterator{find_node(k)}; }
  bool contains(const K& k) const noexcept { return find_node(k) != nullptr; }

  V& at(const K& k) {
    Node* n = find_node(k);
    if (!n) __builtin_trap();
    return n->val.second;
  }
  const V& at(const K& k) const {
    const Node* n = find_node(k);
    if (!n) __builtin_trap();
    return n->val.second;
  }

  V& operator[](const K& k) { return insert_impl(k).first->val.second; }

  template <class KArg, class... VArgs>
  pair<iterator, bool> emplace(KArg&& k, VArgs&&... vargs) {
    auto r = insert_impl(forward<KArg>(k), forward<VArgs>(vargs)...);
    return {iterator{r.first}, r.second};
  }

  template <class M>
  pair<iterator, bool> insert_or_assign(const K& k, M&& obj) {
    auto r = insert_impl(k, forward<M>(obj));
    if (!r.second) {
      r.first->val.second = forward<M>(obj);
    }
    return {iterator{r.first}, r.second};
  }
};

template <class K>
class set {
  struct Node {
    const K val;
    Node* left{nullptr};
    Node* right{nullptr};
    Node* parent{nullptr};
    int height{1};

    explicit Node(const K& k) : val(k) {}
    explicit Node(K&& k) : val(move(k)) {}
  };

  Node* root_{nullptr};
  size_t size_{0};

  Node* find_node(const K& k) const noexcept {
    Node* cur = root_;
    while (cur) {
      if (k < cur->val) {
        cur = cur->left;
      } else if (cur->val < k) {
        cur = cur->right;
      } else {
        return cur;
      }
    }
    return nullptr;
  }

 public:
  using iterator = detail::AvlIter<const Node>;
  using const_iterator = detail::AvlIter<const Node>;

  set() noexcept = default;
  ~set() { detail::avl_destroy_iterative(root_); }

  set(const set& o) {
    for (const auto& k : o) insert(k);
  }
  set(set&& o) noexcept : root_(o.root_), size_(o.size_) {
    o.root_ = nullptr;
    o.size_ = 0;
  }

  size_t size() const noexcept { return size_; }
  bool empty() const noexcept { return size_ == 0; }

  const_iterator begin() const noexcept { return const_iterator{detail::avl_leftmost(root_)}; }
  const_iterator end() const noexcept { return const_iterator{nullptr}; }

  const_iterator find(const K& k) const noexcept { return const_iterator{find_node(k)}; }
  bool contains(const K& k) const noexcept { return find_node(k) != nullptr; }

  pair<const_iterator, bool> insert(const K& k) {
    Node* parent = nullptr;
    Node* cur = root_;
    bool go_left = false;
    while (cur) {
      parent = cur;
      if (k < cur->val) {
        cur = cur->left;
        go_left = true;
      } else if (cur->val < k) {
        cur = cur->right;
        go_left = false;
      } else {
        return {const_iterator{cur}, false};
      }
    }
    Node* nn = new Node(k);
    nn->parent = parent;
    if (!parent) {
      root_ = nn;
    } else if (go_left) {
      parent->left = nn;
    } else {
      parent->right = nn;
    }
    ++size_;
    detail::avl_rebalance_up(parent, root_);
    return {const_iterator{nn}, true};
  }
};

// ---------------------------------------------------------------------------
// algorithm
// ---------------------------------------------------------------------------
template <class T>
constexpr const T& min(const T& a, const T& b) {
  return (b < a) ? b : a;
}

template <class T>
constexpr const T& max(const T& a, const T& b) {
  return (a < b) ? b : a;
}

template <class It, class Comp>
It min_element(It first, It last, Comp comp) {
  if (first == last) return last;
  It best = first;
  for (It it = first + 1; it != last; ++it) {
    if (comp(*it, *best)) best = it;
  }
  return best;
}

template <class It, class T>
void fill(It first, It last, const T& val) {
  for (; first != last; ++first) *first = val;
}

template <class It, class T>
It find(It first, It last, const T& val) {
  for (; first != last; ++first) {
    if (*first == val) return first;
  }
  return last;
}

template <class It, class Pred>
bool any_of(It first, It last, Pred pred) {
  for (; first != last; ++first) {
    if (pred(*first)) return true;
  }
  return false;
}

template <class It, class Pred>
bool all_of(It first, It last, Pred pred) {
  for (; first != last; ++first) {
    if (!pred(*first)) return false;
  }
  return true;
}

template <class It1, class It2>
bool equal(It1 first1, It1 last1, It2 first2) {
  for (; first1 != last1; ++first1, ++first2) {
    if (!(*first1 == *first2)) return false;
  }
  return true;
}

template <class It1, class It2>
bool lexicographical_compare(It1 first1, It1 last1, It2 first2, It2 last2) {
  for (; first1 != last1 && first2 != last2; ++first1, ++first2) {
    if (*first1 < *first2) return true;
    if (*first2 < *first1) return false;
  }
  return (first1 == last1) && (first2 != last2);
}

template <class It>
void reverse(It first, It last) {
  while (first < last) {
    --last;
    if (first < last) {
      swap(*first, *last);
      ++first;
    }
  }
}

template <class It>
It unique(It first, It last) {
  if (first == last) return last;
  It res = first;
  while (++first != last) {
    if (!(*res == *first)) {
      if (++res != first) *res = move(*first);
    }
  }
  return ++res;
}

template <class It, class Pred>
It remove_if(It first, It last, Pred pred) {
  It w = first;
  for (It it = first; it != last; ++it) {
    if (!pred(*it)) {
      if (w != it) *w = move(*it);
      ++w;
    }
  }
  return w;
}

template <class It, class T>
bool binary_search(It first, It last, const T& val) {
  size_t lo = 0;
  size_t hi = static_cast<size_t>(last - first);
  while (lo < hi) {
    const size_t mid = lo + (hi - lo) / 2;
    if (first[mid] < val) {
      lo = mid + 1;
    } else if (val < first[mid]) {
      hi = mid;
    } else {
      return true;
    }
  }
  return false;
}

namespace detail {

template <class It, class Comp>
void insertion_sort(It first, It last, Comp& comp) {
  const size_t n = static_cast<size_t>(last - first);
  for (size_t i = 1; i < n; ++i) {
    auto key = move(first[i]);
    size_t j = i;
    while (j > 0 && comp(key, first[j - 1])) {
      first[j] = move(first[j - 1]);
      --j;
    }
    first[j] = move(key);
  }
}

template <class It, class Comp>
void sift_down(It first, size_t start, size_t n, Comp& comp) {
  size_t root = start;
  for (;;) {
    size_t child = 2 * root + 1;
    if (child >= n) break;
    size_t best = root;
    if (comp(first[best], first[child])) best = child;
    if (child + 1 < n && comp(first[best], first[child + 1])) best = child + 1;
    if (best == root) break;
    swap(first[root], first[best]);
    root = best;
  }
}

template <class It, class Comp>
void heapsort(It first, It last, Comp& comp) {
  const size_t n = static_cast<size_t>(last - first);
  if (n < 2) return;
  for (size_t i = n / 2; i > 0; --i) sift_down(first, i - 1, n, comp);
  for (size_t end = n; end > 1; --end) {
    swap(first[0], first[end - 1]);
    sift_down(first, 0, end - 1, comp);
  }
}

template <class It, class Comp>
void introsort_impl(It first, It last, size_t depth_lim, Comp& comp) {
  struct Range {
    size_t lo;
    size_t hi;
    size_t depth;
  };
  Range stk[128]{};
  size_t sp = 0;
  const size_t total = static_cast<size_t>(last - first);
  stk[sp++] = Range{0, total, depth_lim};

  while (sp > 0) {
    Range cur = stk[--sp];
    size_t lo = cur.lo;
    size_t hi = cur.hi;
    size_t d = cur.depth;
    while (hi - lo > 16) {
      const size_t n = hi - lo;
      if (d == 0) {
        heapsort(first + lo, first + hi, comp);
        lo = hi;
        break;
      }
      --d;
      const size_t mid = n / 2;
      It base = first + lo;
      if (comp(base[mid], base[0])) swap(base[0], base[mid]);
      if (comp(base[n - 1], base[mid])) swap(base[mid], base[n - 1]);
      if (comp(base[mid], base[0])) swap(base[0], base[mid]);
      auto pivot = base[mid];
      size_t i = 0;
      size_t j = n;
      for (;;) {
        while (comp(base[i], pivot)) ++i;
        do {
          --j;
        } while (comp(pivot, base[j]));
        if (i >= j) break;
        swap(base[i], base[j]);
        ++i;
      }
      const size_t split = j + 1;
      if (split < n - split) {
        stk[sp++] = Range{lo + split, hi, d};
        hi = lo + split;
      } else {
        stk[sp++] = Range{lo, lo + split, d};
        lo = lo + split;
      }
    }
    if (hi - lo > 1) {
      insertion_sort(first + lo, first + hi, comp);
    }
  }
}

template <class T, class Comp>
void mergesort_impl(T* a, T* tmp, size_t lo_init, size_t hi_init, Comp& comp) {
  struct Frame {
    size_t lo;
    size_t hi;
    bool merged;
  };
  Frame stk[192]{};
  size_t sp = 0;
  stk[sp++] = Frame{lo_init, hi_init, false};

  while (sp > 0) {
    const Frame f = stk[--sp];
    const size_t lo = f.lo;
    const size_t hi = f.hi;
    const size_t n = hi - lo;
    if (n <= 16) {
      insertion_sort(a + lo, a + hi, comp);
      continue;
    }
    const size_t mid = lo + n / 2;
    if (!f.merged) {
      stk[sp++] = Frame{lo, hi, true};
      stk[sp++] = Frame{mid, hi, false};
      stk[sp++] = Frame{lo, mid, false};
      continue;
    }
    size_t i = lo;
    size_t j = mid;
    size_t k = lo;
    while (i < mid && j < hi) {
      if (comp(a[j], a[i])) {
        tmp[k++] = move(a[j++]);
      } else {
        tmp[k++] = move(a[i++]);
      }
    }
    while (i < mid) tmp[k++] = move(a[i++]);
    while (j < hi) tmp[k++] = move(a[j++]);
    for (size_t p = lo; p < hi; ++p) a[p] = move(tmp[p]);
  }
}

}  // namespace detail

template <class It, class Comp>
void sort(It first, It last, Comp comp) {
  const size_t n = static_cast<size_t>(last - first);
  if (n < 2) return;
  size_t depth = 0;
  for (size_t x = n; x > 1; x >>= 1) ++depth;
  detail::introsort_impl(first, last, depth * 2, comp);
}

template <class It>
void sort(It first, It last) {
  sort(first, last, [](const auto& a, const auto& b) { return a < b; });
}

template <class It, class Comp>
void stable_sort(It first, It last, Comp comp) {
  const size_t n = static_cast<size_t>(last - first);
  if (n < 2) return;
  using T = remove_cvref_t<decltype(*first)>;
  vector<T> tmp(n);
  detail::mergesort_impl(first, tmp.data(), 0, n, comp);
}

}  // namespace std

#if defined(__clang__)
#pragma clang unsafe_buffer_usage end
#endif
