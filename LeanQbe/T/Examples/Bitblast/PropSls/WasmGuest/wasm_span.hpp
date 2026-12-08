// Freestanding C++20 Safe-Buffers span and linear-memory view wrapper for BvProp SLS.
// Shared identically by the 0-WASI wasm32 guest and native clang++ -O2 benchmarks.
#pragma once

#include <stddef.h>
#include <stdint.h>

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunsafe-buffer-usage"

namespace bvprop {

template <typename T, uint32_t N> struct Array {
  T elems[N];
  constexpr uint32_t size() const noexcept { return N; }
  constexpr T& operator[](uint32_t idx) noexcept { return elems[idx]; }
  constexpr const T& operator[](uint32_t idx) const noexcept {
    return elems[idx];
  }
};

template <typename T> class Span {
 public:
  constexpr Span() noexcept : ptr_(nullptr), len_(0) {}
  constexpr Span(T* ptr, uint32_t len) noexcept : ptr_(ptr), len_(len) {}

  constexpr uint32_t size() const noexcept { return len_; }
  constexpr bool empty() const noexcept { return len_ == 0u; }

  constexpr T& operator[](uint32_t idx) const noexcept { return ptr_[idx]; }

  constexpr Span<T> subspan(uint32_t off, uint32_t count) const noexcept {
    if (off > len_ || count > len_ - off) {
      return Span<T>{};
    }
    return Span<T>{ptr_ + off, count};
  }

  constexpr Span<const T> as_const() const noexcept {
    return Span<const T>{ptr_, len_};
  }

 private:
  T* ptr_;
  uint32_t len_;
};

class MemView {
 public:
  constexpr MemView() noexcept : base_(nullptr), total_bytes_(0u) {}
  constexpr MemView(uint8_t* base, uint32_t total_bytes) noexcept
      : base_(base), total_bytes_(total_bytes) {}

  constexpr uint32_t bytes() const noexcept { return total_bytes_; }

  template <typename T>
  Span<T> mut_span(uint32_t byte_off, uint32_t count) const noexcept {
    const uint32_t elem_sz = static_cast<uint32_t>(sizeof(T));
    const uint32_t elem_al = static_cast<uint32_t>(alignof(T));
    if ((byte_off & (elem_al - 1u)) != 0u) {
      return Span<T>{};
    }
    if (byte_off > total_bytes_ || count > (total_bytes_ - byte_off) / elem_sz) {
      return Span<T>{};
    }
    const uintptr_t addr =
        reinterpret_cast<uintptr_t>(base_) + static_cast<uintptr_t>(byte_off);
    return Span<T>{reinterpret_cast<T*>(addr), count};
  }

  template <typename T>
  Span<const T> span(uint32_t byte_off, uint32_t count) const noexcept {
    return mut_span<T>(byte_off, count).as_const();
  }

 private:
  uint8_t* base_;
  uint32_t total_bytes_;
};

#ifdef __wasm__
inline MemView wasm_linear_mem() noexcept {
  const uint32_t pages = static_cast<uint32_t>(__builtin_wasm_memory_size(0));
  const uint32_t total = (pages >= 65536u) ? 0xFFFFFFFFu : (pages << 16);
  return MemView{nullptr, total};
}
#endif

}  // namespace bvprop

#pragma clang diagnostic pop
