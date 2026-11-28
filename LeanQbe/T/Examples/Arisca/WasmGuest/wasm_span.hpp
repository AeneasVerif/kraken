// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Freestanding minimal `std::span` & Safe-Buffers linear-memory bridge for
// `clang++ --target=wasm32-unknown-unknown -std=c++20 -Werror=unsafe-buffer-usage -nostdlib`.

#pragma once

#include <stddef.h>
#include <stdint.h>

namespace std {

#pragma clang unsafe_buffer_usage begin

inline constexpr size_t dynamic_extent = static_cast<size_t>(-1);

template <typename T, size_t Extent = dynamic_extent>
class span {
  static_assert(Extent == dynamic_extent, "only dynamic_extent supported");

public:
  using element_type = T;
  using size_type = size_t;
  using pointer = T *;

  constexpr span() noexcept : data_(nullptr), size_(0) {}

  template <size_t N>
  constexpr span(T (&arr)[N]) noexcept : data_(arr), size_(N) {}

  constexpr span(pointer ptr, size_type count) noexcept
      : data_(ptr), size_(count) {}

  [[gnu::always_inline]] constexpr pointer data() const noexcept { return data_; }
  [[gnu::always_inline]] constexpr size_type size() const noexcept { return size_; }
  [[gnu::always_inline]] constexpr bool empty() const noexcept { return size_ == 0; }

  [[gnu::always_inline]] constexpr T &operator[](size_type idx) const noexcept {
    if (idx >= size_) {
      __builtin_trap();
    }
    return data_[idx];
  }

  [[gnu::always_inline]] constexpr span<T> subspan(
      size_type offset, size_type count = dynamic_extent) const noexcept {
    if (offset > size_) {
      return {};
    }
    const size_type avail = size_ - offset;
    const size_type n = (count == dynamic_extent || count > avail) ? avail : count;
    return span<T>(data_ + offset, n);
  }

  [[gnu::always_inline]] constexpr span<T> first(size_type count) const noexcept {
    return subspan(0, count);
  }

private:
  pointer data_;
  size_type size_;
};

#pragma clang unsafe_buffer_usage end

} // namespace std

namespace wasm_mem {

#pragma clang unsafe_buffer_usage begin

[[gnu::always_inline]] inline std::span<uint8_t> linear_mem() noexcept {
  const size_t pages = static_cast<size_t>(__builtin_wasm_memory_size(0));
  return std::span<uint8_t>(reinterpret_cast<uint8_t *>(0), pages * 65536u);
}

[[gnu::always_inline]] inline void trap_oob_u32(uint32_t addr, uint32_t val) noexcept {
  *reinterpret_cast<volatile uint32_t *>(static_cast<uintptr_t>(addr)) = val;
}

#pragma clang unsafe_buffer_usage end

[[gnu::always_inline]] inline uint32_t read_u32(std::span<const uint8_t> buf,
                                                size_t byte_off) noexcept {
  if (byte_off + 4u > buf.size()) {
    return 0u;
  }
  return static_cast<uint32_t>(buf[byte_off]) |
         (static_cast<uint32_t>(buf[byte_off + 1u]) << 8) |
         (static_cast<uint32_t>(buf[byte_off + 2u]) << 16) |
         (static_cast<uint32_t>(buf[byte_off + 3u]) << 24);
}

[[gnu::always_inline]] inline uint64_t read_u64(std::span<const uint8_t> buf,
                                                size_t byte_off) noexcept {
  const uint64_t lo = static_cast<uint64_t>(read_u32(buf, byte_off));
  const uint64_t hi = static_cast<uint64_t>(read_u32(buf, byte_off + 4u));
  return lo | (hi << 32);
}

[[gnu::always_inline]] inline void write_u32(std::span<uint8_t> buf, size_t byte_off,
                                             uint32_t val) noexcept {
  if (byte_off + 4u > buf.size()) {
    return;
  }
  buf[byte_off] = static_cast<uint8_t>(val & 0xFFu);
  buf[byte_off + 1u] = static_cast<uint8_t>((val >> 8) & 0xFFu);
  buf[byte_off + 2u] = static_cast<uint8_t>((val >> 16) & 0xFFu);
  buf[byte_off + 3u] = static_cast<uint8_t>((val >> 24) & 0xFFu);
}

[[gnu::always_inline]] inline std::span<const uint8_t> as_const(
    std::span<uint8_t> s) noexcept {
#pragma clang unsafe_buffer_usage begin
  return std::span<const uint8_t>(s.data(), s.size());
#pragma clang unsafe_buffer_usage end
}

} // namespace wasm_mem
