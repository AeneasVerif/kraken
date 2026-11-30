#pragma once

// Minimal freestanding C++20 STL core for 0-WASI wasm32-unknown-unknown.
// Zero OS calls, zero exceptions, zero RTTI, zero floats, zero virtuals/tables.

#include <stddef.h>
#include <stdint.h>

#if defined(__clang__)
#pragma clang unsafe_buffer_usage begin
#endif

#define ARISCA_STL_INLINE [[gnu::always_inline]] inline

extern "C" {
void* memcpy(void* dst, const void* src, size_t n);
void* memmove(void* dst, const void* src, size_t n);
void* memset(void* dst, int ch, size_t n);
int memcmp(const void* a, const void* b, size_t n);
#if defined(__wasm32__)
void* arisca_wasm_realloc(void* p, size_t new_bytes) noexcept;
#endif
}

namespace std {
using ::int16_t; using ::int32_t; using ::int64_t; using ::int8_t;
using ::ptrdiff_t; using ::size_t; using ::uintptr_t;
using ::uint16_t; using ::uint32_t; using ::uint64_t; using ::uint8_t;
using nullptr_t = decltype(nullptr);
enum class align_val_t : size_t {};
}  // namespace std

ARISCA_STL_INLINE void* operator new(std::size_t, void* p) noexcept { return p; }
ARISCA_STL_INLINE void operator delete(void*, void*) noexcept {}
void* operator new(std::size_t n);
void* operator new(std::size_t n, std::align_val_t al);
void operator delete(void* p) noexcept;
void operator delete(void* p, std::size_t) noexcept;
void operator delete(void* p, std::align_val_t) noexcept;
void operator delete(void* p, std::size_t, std::align_val_t) noexcept;

namespace std {

// initializer_list (exact compiler-recognized layout: begin_, size_)
template <class T>
class initializer_list {
  const T* begin_;
  size_t size_;
  constexpr initializer_list(const T* b, size_t s) noexcept : begin_(b), size_(s) {}
 public:
  using value_type = T;
  using iterator = const T*;
  using const_iterator = const T*;
  ARISCA_STL_INLINE constexpr initializer_list() noexcept : begin_(nullptr), size_(0) {}
  ARISCA_STL_INLINE constexpr size_t size() const noexcept { return size_; }
  ARISCA_STL_INLINE constexpr const T* begin() const noexcept { return begin_; }
  ARISCA_STL_INLINE constexpr const T* end() const noexcept { return begin_ + size_; }
};

// type_traits
template <bool B, class T = void> struct enable_if {};
template <class T> struct enable_if<true, T> { using type = T; };
template <bool B, class T = void> using enable_if_t = typename enable_if<B, T>::type;
template <class T, class U> inline constexpr bool is_same_v = false;
template <class T> inline constexpr bool is_same_v<T, T> = true;
template <class T> struct remove_reference { using type = T; };
template <class T> struct remove_reference<T&> { using type = T; };
template <class T> struct remove_reference<T&&> { using type = T; };
template <class T> using remove_reference_t = typename remove_reference<T>::type;
template <class T> struct remove_const { using type = T; };
template <class T> struct remove_const<const T> { using type = T; };
template <class T> using remove_cv_t = typename remove_const<T>::type;
template <class T> using remove_cvref_t = remove_cv_t<remove_reference_t<T>>;
template <class T> using decay_t = remove_cvref_t<T>;
template <class T> inline constexpr bool is_pointer_v = false;
template <class T> inline constexpr bool is_pointer_v<T*> = true;
template <class T> inline constexpr bool is_trivially_copyable_v = __is_trivially_copyable(T);
template <class T> inline constexpr bool is_trivially_destructible_v = __is_trivially_destructible(T);
template <class From, class To> inline constexpr bool is_convertible_v = __is_convertible_to(From, To);

// utility & pair
template <class T>
ARISCA_STL_INLINE constexpr remove_reference_t<T>&& move(T&& t) noexcept {
  return static_cast<remove_reference_t<T>&&>(t);
}
template <class T>
ARISCA_STL_INLINE constexpr T&& forward(remove_reference_t<T>& t) noexcept { return static_cast<T&&>(t); }
template <class T>
ARISCA_STL_INLINE constexpr T&& forward(remove_reference_t<T>&& t) noexcept { return static_cast<T&&>(t); }
template <class T>
ARISCA_STL_INLINE constexpr void swap(T& a, T& b) noexcept { T tmp = move(a); a = move(b); b = move(tmp); }
template <class T, class U = T>
ARISCA_STL_INLINE constexpr T exchange(T& obj, U&& nv) { T old = move(obj); obj = forward<U>(nv); return old; }

template <class T1, class T2>
struct pair {
  using first_type = T1;
  using second_type = T2;
  T1 first;
  T2 second;

  ARISCA_STL_INLINE constexpr pair() : first(), second() {}
  ARISCA_STL_INLINE constexpr pair(const T1& a, const T2& b) : first(a), second(b) {}
  template <class U1, class U2,
            enable_if_t<is_convertible_v<U1&&, T1> && is_convertible_v<U2&&, T2>, int> = 0>
  ARISCA_STL_INLINE constexpr pair(U1&& a, U2&& b) : first(forward<U1>(a)), second(forward<U2>(b)) {}
  constexpr pair(const pair&) = default;
  constexpr pair(pair&&) = default;
  constexpr pair& operator=(const pair&) = default;
  constexpr pair& operator=(pair&&) = default;
};

template <class T1, class T2>
ARISCA_STL_INLINE constexpr bool operator==(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return a.first == b.first && a.second == b.second;
}
template <class T1, class T2>
ARISCA_STL_INLINE constexpr bool operator<(const pair<T1, T2>& a, const pair<T1, T2>& b) {
  return a.first < b.first || (!(b.first < a.first) && a.second < b.second);
}

// numeric_limits
template <class T>
struct numeric_limits {
  ARISCA_STL_INLINE static constexpr T min() noexcept { return T{0}; }
  ARISCA_STL_INLINE static constexpr T max() noexcept { return static_cast<T>(~T{0}); }
};

// array (aggregate)
template <class T, size_t N>
struct array {
  T elems_[N];
  using value_type = T;
  using size_type = size_t;
  ARISCA_STL_INLINE constexpr T* data() noexcept { return elems_; }
  ARISCA_STL_INLINE constexpr const T* data() const noexcept { return elems_; }
  ARISCA_STL_INLINE constexpr size_t size() const noexcept { return N; }
  ARISCA_STL_INLINE constexpr T* begin() noexcept { return elems_; }
  ARISCA_STL_INLINE constexpr const T* begin() const noexcept { return elems_; }
  ARISCA_STL_INLINE constexpr T* end() noexcept { return elems_ + N; }
  ARISCA_STL_INLINE constexpr const T* end() const noexcept { return elems_ + N; }
  ARISCA_STL_INLINE constexpr T& operator[](size_t i) noexcept { return elems_[i]; }
  ARISCA_STL_INLINE constexpr const T& operator[](size_t i) const noexcept { return elems_[i]; }
};

template <class T, size_t N>
constexpr bool operator==(const array<T, N>& a, const array<T, N>& b) {
  for (size_t i = 0; i < N; ++i) if (!(a[i] == b[i])) return false;
  return true;
}

// optional
struct nullopt_t { explicit constexpr nullopt_t(int) noexcept {} };
inline constexpr nullopt_t nullopt{0};

template <class T>
class optional {
  struct Tag {};
  union Storage {
    unsigned char dummy_;
    T val_;
    ARISCA_STL_INLINE constexpr Storage() noexcept : dummy_(0) {}
    constexpr ~Storage() requires is_trivially_destructible_v<T> = default;
    ARISCA_STL_INLINE constexpr ~Storage() {}
    template <class... Args>
    ARISCA_STL_INLINE constexpr explicit Storage(Tag, Args&&... args) : val_(forward<Args>(args)...) {}
  };
  Storage st_;
  bool has_{false};

 public:
  using value_type = T;
  ARISCA_STL_INLINE constexpr optional() noexcept : st_(), has_(false) {}
  ARISCA_STL_INLINE constexpr optional(nullopt_t) noexcept : st_(), has_(false) {}
  ARISCA_STL_INLINE constexpr optional(const T& v) : st_(Tag{}, v), has_(true) {}
  ARISCA_STL_INLINE constexpr optional(T&& v) : st_(Tag{}, move(v)), has_(true) {}
  template <class U,
            enable_if_t<!is_same_v<remove_cvref_t<U>, optional<T>> &&
                            !is_same_v<remove_cvref_t<U>, nullopt_t> && is_convertible_v<U&&, T>,
                        int> = 0>
  ARISCA_STL_INLINE constexpr optional(U&& v) : st_(Tag{}, forward<U>(v)), has_(true) {}
  constexpr optional(const optional& o) : st_(), has_(o.has_) {
    if (has_) ::new (static_cast<void*>(&st_.val_)) T(o.st_.val_);
  }
  constexpr optional(optional&& o) noexcept : st_(), has_(o.has_) {
    if (has_) ::new (static_cast<void*>(&st_.val_)) T(move(o.st_.val_));
  }
  constexpr ~optional() requires is_trivially_destructible_v<T> = default;
  constexpr ~optional() { reset(); }

  constexpr void reset() noexcept {
    if (has_) {
      if constexpr (!is_trivially_destructible_v<T>) st_.val_.~T();
      has_ = false;
    }
  }
  ARISCA_STL_INLINE constexpr optional& operator=(nullopt_t) noexcept { reset(); return *this; }
  constexpr optional& operator=(const optional& o) {
    if (this != &o) {
      if (o.has_) {
        if (has_) st_.val_ = o.st_.val_;
        else { ::new (static_cast<void*>(&st_.val_)) T(o.st_.val_); has_ = true; }
      } else reset();
    }
    return *this;
  }
  constexpr optional& operator=(optional&& o) noexcept {
    if (this != &o) {
      if (o.has_) {
        if (has_) st_.val_ = move(o.st_.val_);
        else { ::new (static_cast<void*>(&st_.val_)) T(move(o.st_.val_)); has_ = true; }
      } else reset();
    }
    return *this;
  }
  template <class... Args>
  constexpr T& emplace(Args&&... args) {
    reset();
    ::new (static_cast<void*>(&st_.val_)) T(forward<Args>(args)...);
    has_ = true;
    return st_.val_;
  }
  ARISCA_STL_INLINE constexpr bool has_value() const noexcept { return has_; }
  ARISCA_STL_INLINE constexpr explicit operator bool() const noexcept { return has_; }
  ARISCA_STL_INLINE constexpr T& operator*() noexcept { return st_.val_; }
  ARISCA_STL_INLINE constexpr const T& operator*() const noexcept { return st_.val_; }
  ARISCA_STL_INLINE constexpr T* operator->() noexcept { return &st_.val_; }
  ARISCA_STL_INLINE constexpr const T* operator->() const noexcept { return &st_.val_; }
  ARISCA_STL_INLINE constexpr T& value() { if (!has_) __builtin_trap(); return st_.val_; }
  ARISCA_STL_INLINE constexpr const T& value() const { if (!has_) __builtin_trap(); return st_.val_; }
  template <class U>
  ARISCA_STL_INLINE constexpr T value_or(U&& def) const {
    return has_ ? st_.val_ : static_cast<T>(forward<U>(def));
  }
};

// vector
template <class T>
class vector {
  T* b_{nullptr};
  T* e_{nullptr};
  T* c_{nullptr};

  ARISCA_STL_INLINE static T* alloc_raw(size_t n) {
    if (n == 0) return nullptr;
    if constexpr (alignof(T) > __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
      return static_cast<T*>(::operator new(n * sizeof(T), align_val_t{alignof(T)}));
    }
    return static_cast<T*>(::operator new(n * sizeof(T)));
  }
  ARISCA_STL_INLINE static void free_raw(T* p) noexcept {
    if (!p) return;
    if constexpr (alignof(T) > __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
      ::operator delete(static_cast<void*>(p), align_val_t{alignof(T)});
    } else ::operator delete(static_cast<void*>(p));
  }
  ARISCA_STL_INLINE static void destroy_range(T* first, T* last) noexcept {
    if constexpr (!is_trivially_destructible_v<T>) {
      for (T* p = first; p != last; ++p) p->~T();
    }
  }
  void reallocate(size_t new_cap) {
    const size_t sz = static_cast<size_t>(e_ - b_);
#if defined(__wasm32__)
    if constexpr (is_trivially_copyable_v<T> && alignof(T) <= 16) {
      if (new_cap == 0) {
        free_raw(b_);
        b_ = e_ = c_ = nullptr;
        return;
      }
      T* nd = static_cast<T*>(arisca_wasm_realloc(static_cast<void*>(b_), new_cap * sizeof(T)));
      b_ = nd;
      e_ = nd + sz;
      c_ = nd + new_cap;
      return;
    }
#endif
    T* nd = alloc_raw(new_cap);
    if constexpr (is_trivially_copyable_v<T>) {
      if (sz > 0) ::memcpy(nd, b_, sz * sizeof(T));
    } else {
      for (size_t i = 0; i < sz; ++i) ::new (static_cast<void*>(nd + i)) T(move(b_[i]));
      destroy_range(b_, e_);
    }
    free_raw(b_);
    b_ = nd;
    e_ = nd + sz;
    c_ = nd + new_cap;
  }
  void ensure_grow(size_t min_cap) {
    const size_t cap = static_cast<size_t>(c_ - b_);
    if (min_cap <= cap) return;
    size_t next = (cap == 0) ? 4 : ((cap * sizeof(T) >= 65536) ? (cap + (cap >> 1)) : (cap * 2));
    if (next < min_cap) next = min_cap;
    reallocate(next);
  }

 public:
  using value_type = T;
  using size_type = size_t;
  using iterator = T*;
  using const_iterator = const T*;

  ARISCA_STL_INLINE vector() noexcept = default;
  explicit vector(size_t n) { resize(n); }
  vector(size_t n, const T& val) { assign(n, val); }
  vector(initializer_list<T> il) { assign(il.begin(), il.end()); }
  template <class It, enable_if_t<is_pointer_v<It>, int> = 0>
  vector(It first, It last) { assign(first, last); }
  vector(const vector& o) { assign(o.b_, o.e_); }
  ARISCA_STL_INLINE vector(vector&& o) noexcept : b_(o.b_), e_(o.e_), c_(o.c_) {
    o.b_ = o.e_ = o.c_ = nullptr;
  }
  ~vector() { destroy_range(b_, e_); free_raw(b_); }

  vector& operator=(const vector& o) {
    if (this != &o) assign(o.b_, o.e_);
    return *this;
  }
  vector& operator=(vector&& o) noexcept {
    if (this != &o) {
      destroy_range(b_, e_);
      free_raw(b_);
      b_ = o.b_; e_ = o.e_; c_ = o.c_;
      o.b_ = o.e_ = o.c_ = nullptr;
    }
    return *this;
  }

  ARISCA_STL_INLINE T* data() noexcept { return b_; }
  ARISCA_STL_INLINE const T* data() const noexcept { return b_; }
  ARISCA_STL_INLINE size_t size() const noexcept { return static_cast<size_t>(e_ - b_); }
  ARISCA_STL_INLINE size_t capacity() const noexcept { return static_cast<size_t>(c_ - b_); }
  ARISCA_STL_INLINE bool empty() const noexcept { return b_ == e_; }
  ARISCA_STL_INLINE T* begin() noexcept { return b_; }
  ARISCA_STL_INLINE const T* begin() const noexcept { return b_; }
  ARISCA_STL_INLINE T* end() noexcept { return e_; }
  ARISCA_STL_INLINE const T* end() const noexcept { return e_; }
  ARISCA_STL_INLINE T& operator[](size_t i) noexcept { return b_[i]; }
  ARISCA_STL_INLINE const T& operator[](size_t i) const noexcept { return b_[i]; }
  ARISCA_STL_INLINE T& back() noexcept { return e_[-1]; }
  ARISCA_STL_INLINE const T& back() const noexcept { return e_[-1]; }

  void reserve(size_t n) {
    if (n > static_cast<size_t>(c_ - b_)) reallocate(n);
  }
  void shrink_to_fit() {
    const size_t sz = static_cast<size_t>(e_ - b_);
    const size_t cap = static_cast<size_t>(c_ - b_);
    if (sz < cap) {
      if (sz == 0) {
        free_raw(b_);
        b_ = e_ = c_ = nullptr;
      } else {
        reallocate(sz);
      }
    }
  }
  ARISCA_STL_INLINE void clear() noexcept { destroy_range(b_, e_); e_ = b_; }
  void resize(size_t n) {
    const size_t sz = static_cast<size_t>(e_ - b_);
    if (n < sz) {
      destroy_range(b_ + n, e_);
      e_ = b_ + n;
    } else if (n > sz) {
      ensure_grow(n);
      T* target = b_ + n;
      for (T* p = e_; p != target; ++p) ::new (static_cast<void*>(p)) T();
      e_ = target;
    }
  }
  void resize(size_t n, const T& val) {
    const size_t sz = static_cast<size_t>(e_ - b_);
    if (n < sz) {
      destroy_range(b_ + n, e_);
      e_ = b_ + n;
    } else if (n > sz) {
      ensure_grow(n);
      T* target = b_ + n;
      for (T* p = e_; p != target; ++p) ::new (static_cast<void*>(p)) T(val);
      e_ = target;
    }
  }
  void assign(size_t n, const T& val) {
    clear();
    if (n > static_cast<size_t>(c_ - b_)) {
      free_raw(b_);
      b_ = alloc_raw(n);
      e_ = b_;
      c_ = b_ + n;
    }
    if (n > 0) {
      for (size_t i = 0; i < n; ++i) ::new (static_cast<void*>(b_ + i)) T(val);
      e_ = b_ + n;
    }
  }
  template <class It, enable_if_t<is_pointer_v<It>, int> = 0>
  void assign(It first, It last) {
    clear();
    const size_t n = static_cast<size_t>(last - first);
    if (n > static_cast<size_t>(c_ - b_)) {
      free_raw(b_);
      b_ = alloc_raw(n);
      e_ = b_;
      c_ = b_ + n;
    }
    if (n > 0) {
      if constexpr (is_trivially_copyable_v<T> && is_same_v<remove_cvref_t<decltype(*first)>, T>) {
        ::memcpy(b_, first, n * sizeof(T));
      } else {
        for (size_t i = 0; i < n; ++i) ::new (static_cast<void*>(b_ + i)) T(first[i]);
      }
      e_ = b_ + n;
    }
  }
  void push_back(const T& v) {
    if (e_ == c_) {
      T tmp(v);
      ensure_grow(static_cast<size_t>(e_ - b_) + 1);
      ::new (static_cast<void*>(e_)) T(move(tmp));
      ++e_;
    } else {
      ::new (static_cast<void*>(e_)) T(v);
      ++e_;
    }
  }
  void push_back(T&& v) {
    if (e_ == c_) {
      T tmp(move(v));
      ensure_grow(static_cast<size_t>(e_ - b_) + 1);
      ::new (static_cast<void*>(e_)) T(move(tmp));
      ++e_;
    } else {
      ::new (static_cast<void*>(e_)) T(move(v));
      ++e_;
    }
  }
  template <class... Args>
  T& emplace_back(Args&&... args) {
    if (e_ == c_) ensure_grow(static_cast<size_t>(e_ - b_) + 1);
    T* p = ::new (static_cast<void*>(e_)) T(forward<Args>(args)...);
    ++e_;
    return *p;
  }
  ARISCA_STL_INLINE void pop_back() noexcept {
    --e_;
    if constexpr (!is_trivially_destructible_v<T>) e_->~T();
  }
  template <class It, enable_if_t<is_pointer_v<It>, int> = 0>
  T* insert(const T* pos, It first, It last) {
    const size_t idx = static_cast<size_t>(pos - b_);
    const size_t cnt = static_cast<size_t>(last - first);
    if (cnt == 0) return b_ ? b_ + idx : nullptr;
    const size_t sz = static_cast<size_t>(e_ - b_);
    ensure_grow(sz + cnt);
    if (idx < sz) {
      for (size_t i = sz; i > idx; --i) {
        ::new (static_cast<void*>(b_ + i + cnt - 1)) T(move(b_[i - 1]));
        if constexpr (!is_trivially_destructible_v<T>) b_[i - 1].~T();
      }
    }
    if constexpr (is_trivially_copyable_v<T> && is_same_v<remove_cvref_t<decltype(*first)>, T>) {
      ::memcpy(b_ + idx, first, cnt * sizeof(T));
    } else {
      for (size_t i = 0; i < cnt; ++i) ::new (static_cast<void*>(b_ + idx + i)) T(first[i]);
    }
    e_ = b_ + sz + cnt;
    return b_ + idx;
  }
  T* erase(const T* first, const T* last) {
    const size_t idx = static_cast<size_t>(first - b_);
    const size_t cnt = static_cast<size_t>(last - first);
    if (cnt == 0) return b_ ? b_ + idx : nullptr;
    const size_t sz = static_cast<size_t>(e_ - b_);
    for (size_t i = idx; i + cnt < sz; ++i) b_[i] = move(b_[i + cnt]);
    destroy_range(b_ + (sz - cnt), e_);
    e_ -= cnt;
    return b_ + idx;
  }
};

template <class T, class Pred>
inline size_t erase_if(vector<T>& v, Pred pred) {
  size_t w = 0;
  for (size_t i = 0; i < v.size(); ++i) {
    if (!pred(v[i])) { if (w != i) v[w] = move(v[i]); ++w; }
  }
  const size_t removed = v.size() - w;
  v.resize(w);
  return removed;
}

// span
inline constexpr size_t dynamic_extent = static_cast<size_t>(-1);

template <class T, size_t Extent = dynamic_extent>
class span {
  T* ptr_{nullptr};
  size_t size_{0};

 public:
  using element_type = T;
  using value_type = remove_cv_t<T>;
  using size_type = size_t;
  ARISCA_STL_INLINE constexpr span() noexcept = default;
  ARISCA_STL_INLINE constexpr span(T* ptr, size_t count) noexcept : ptr_(ptr), size_(count) {}
  template <class U, size_t N, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  ARISCA_STL_INLINE constexpr span(array<U, N>& arr) noexcept : ptr_(arr.data()), size_(N) {}
  template <class U, size_t N, enable_if_t<is_convertible_v<const U (*)[], T (*)[]>, int> = 0>
  ARISCA_STL_INLINE constexpr span(const array<U, N>& arr) noexcept : ptr_(arr.data()), size_(N) {}
  template <class U, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  ARISCA_STL_INLINE span(vector<U>& v) noexcept : ptr_(v.data()), size_(v.size()) {}
  template <class U, enable_if_t<is_convertible_v<const U (*)[], T (*)[]>, int> = 0>
  ARISCA_STL_INLINE span(const vector<U>& v) noexcept : ptr_(v.data()), size_(v.size()) {}
  template <class U, enable_if_t<is_convertible_v<U (*)[], T (*)[]>, int> = 0>
  ARISCA_STL_INLINE constexpr span(span<U> other) noexcept : ptr_(other.data()), size_(other.size()) {}

  ARISCA_STL_INLINE constexpr T* data() const noexcept { return ptr_; }
  ARISCA_STL_INLINE constexpr size_t size() const noexcept { return size_; }
  ARISCA_STL_INLINE constexpr bool empty() const noexcept { return size_ == 0; }
  ARISCA_STL_INLINE constexpr T* begin() const noexcept { return ptr_; }
  ARISCA_STL_INLINE constexpr T* end() const noexcept { return ptr_ + size_; }
  ARISCA_STL_INLINE constexpr T& operator[](size_t i) const noexcept { return ptr_[i]; }
  ARISCA_STL_INLINE constexpr span<T> first(size_t count) const noexcept { return span<T>(ptr_, count); }
  ARISCA_STL_INLINE constexpr span<T> last(size_t count) const noexcept { return span<T>(ptr_ + (size_ - count), count); }
  ARISCA_STL_INLINE constexpr span<T> subspan(size_t offset, size_t count = dynamic_extent) const noexcept {
    return span<T>(ptr_ + offset, (count == dynamic_extent) ? (size_ - offset) : count);
  }
};

// algorithm (iterative heapsort)
template <class T> ARISCA_STL_INLINE constexpr const T& min(const T& a, const T& b) { return (b < a) ? b : a; }
template <class T> ARISCA_STL_INLINE constexpr const T& max(const T& a, const T& b) { return (a < b) ? b : a; }
template <class It, class T> void fill(It f, It l, const T& v) { for (; f != l; ++f) *f = v; }
template <class It, class T> It find(It f, It l, const T& v) {
  for (; f != l; ++f) if (*f == v) return f;
  return l;
}
template <class It, class Pred> bool any_of(It f, It l, Pred p) {
  for (; f != l; ++f) if (p(*f)) return true;
  return false;
}
template <class It1, class It2> bool equal(It1 f1, It1 l1, It2 f2) {
  for (; f1 != l1; ++f1, ++f2) if (!(*f1 == *f2)) return false;
  return true;
}
template <class It1, class It2> bool lexicographical_compare(It1 f1, It1 l1, It2 f2, It2 l2) {
  for (; f1 != l1 && f2 != l2; ++f1, ++f2) {
    if (*f1 < *f2) return true;
    if (*f2 < *f1) return false;
  }
  return (f1 == l1) && (f2 != l2);
}
template <class It> void reverse(It f, It l) {
  while (f < l) { --l; if (f < l) { swap(*f, *l); ++f; } }
}
template <class It> It unique(It f, It l) {
  if (f == l) return l;
  It res = f;
  while (++f != l) if (!(*res == *f)) { if (++res != f) *res = move(*f); }
  return ++res;
}
template <class It, class T> bool binary_search(It f, It l, const T& v) {
  size_t lo = 0, hi = static_cast<size_t>(l - f);
  while (lo < hi) {
    const size_t mid = lo + (hi - lo) / 2;
    if (f[mid] < v) lo = mid + 1;
    else if (v < f[mid]) hi = mid;
    else return true;
  }
  return false;
}

namespace detail {
template <class It, class Comp>
[[gnu::noinline]] void sift_down(It f, size_t root, size_t n, Comp& comp) {
  for (;;) {
    const size_t child = 2 * root + 1;
    if (child >= n) break;
    size_t best = root;
    if (comp(f[best], f[child])) best = child;
    if (child + 1 < n && comp(f[best], f[child + 1])) best = child + 1;
    if (best == root) break;
    swap(f[root], f[best]);
    root = best;
  }
}
}  // namespace detail

template <class It, class Comp>
void sort(It first, It last, Comp comp) {
  const size_t n = static_cast<size_t>(last - first);
  if (n < 2) return;
  for (size_t i = n / 2; i > 0; --i) detail::sift_down(first, i - 1, n, comp);
  for (size_t end = n; end > 1; --end) {
    swap(first[0], first[end - 1]);
    detail::sift_down(first, 0, end - 1, comp);
  }
}
template <class It>
void sort(It first, It last) {
  sort(first, last, [](const auto& a, const auto& b) { return a < b; });
}

}  // namespace std

#undef ARISCA_STL_INLINE

#if defined(__clang__)
#pragma clang unsafe_buffer_usage end
#endif
