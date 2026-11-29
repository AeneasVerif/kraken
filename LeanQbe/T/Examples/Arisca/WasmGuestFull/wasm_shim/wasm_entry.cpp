// Freestanding 0-WASI wasm32-unknown-unknown runtime + pure in-memory entry point
// for real Safe-Buffers C++20 arisca_certgen_cpp.

#include "io.hpp"
#include "reduce.hpp"
#include "safe_annotations.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <utility>
#include <vector>

#if defined(__clang__)
#pragma clang unsafe_buffer_usage begin
#endif

extern "C" unsigned char __heap_base;

namespace {

inline constexpr uint32_t kPageBytes = 65536U;
inline constexpr uint32_t kHdrBytes = 16U;
inline constexpr std::size_t kNumClasses = 26U;  // 16 B .. 512 MiB

struct BlockHdr {
  uint32_t cls;
  uint32_t next_off;  // linear-memory offset of next free block in class (0 = end)
  uint64_t pad;
};
static_assert(sizeof(BlockHdr) == kHdrBytes, "BlockHdr must be 16 bytes for u128 alignment");

uint32_t g_heap_cur = 0U;
uint32_t g_heap_end = 0U;
uint32_t g_free_heads[kNumClasses] = {};

inline uint32_t align16(uint32_t x) noexcept { return (x + 15U) & ~15U; }

inline uint32_t wasm_mem_bytes() noexcept {
  return static_cast<uint32_t>(__builtin_wasm_memory_size(0)) * kPageBytes;
}

inline void wasm_heap_reset(uint32_t min_base) noexcept {
  const uint32_t hb = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(&__heap_base));
  g_heap_cur = align16(min_base > hb ? min_base : hb);
  g_heap_end = wasm_mem_bytes();
  for (std::size_t i = 0; i < kNumClasses; ++i) {
    g_free_heads[i] = 0U;
  }
}

inline uint32_t size_to_class(std::size_t n) noexcept {
  uint32_t cls = 0U;
  std::size_t cap = 16U;
  while (cap < n && cls + 1U < kNumClasses) {
    cap <<= 1U;
    ++cls;
  }
  return cls;
}

void* wasm_alloc(std::size_t n) noexcept {
  if (n == 0U) n = 16U;
  const uint32_t cls = size_to_class(n);
  const uint32_t payload = 16U << cls;
  if (payload < n) {
    __builtin_trap();
  }
  if (g_free_heads[cls] != 0U) {
    const uint32_t blk_off = g_free_heads[cls];
    auto* hdr = reinterpret_cast<BlockHdr*>(static_cast<uintptr_t>(blk_off));
    g_free_heads[cls] = hdr->next_off;
    hdr->next_off = 0U;
    return reinterpret_cast<void*>(static_cast<uintptr_t>(blk_off + kHdrBytes));
  }

  if (g_heap_cur == 0U) {
    wasm_heap_reset(0U);
  }
  const uint32_t total = kHdrBytes + payload;
  if (total < payload || g_heap_cur > 0xFFFF0000U - total) {
    __builtin_trap();
  }
  const uint32_t need_end = g_heap_cur + total;
  if (need_end > g_heap_end) {
    const uint32_t deficit = need_end - g_heap_end;
    uint32_t pages = (deficit + kPageBytes - 1U) / kPageBytes;
    if (pages < 16U) pages = 16U;  // grow by at least 1 MiB to amortize memory.grow
    const int prev = __builtin_wasm_memory_grow(0, static_cast<int>(pages));
    if (prev < 0) {
      // Retry exact deficit if 1 MiB chunk exceeded max memory.
      pages = (deficit + kPageBytes - 1U) / kPageBytes;
      if (__builtin_wasm_memory_grow(0, static_cast<int>(pages)) < 0) {
        __builtin_trap();
      }
    }
    g_heap_end = wasm_mem_bytes();
  }
  const uint32_t blk_off = g_heap_cur;
  g_heap_cur = need_end;
  auto* hdr = reinterpret_cast<BlockHdr*>(static_cast<uintptr_t>(blk_off));
  hdr->cls = cls;
  hdr->next_off = 0U;
  hdr->pad = 0ULL;
  return reinterpret_cast<void*>(static_cast<uintptr_t>(blk_off + kHdrBytes));
}

void wasm_free(void* p) noexcept {
  if (!p) return;
  const uint32_t off = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(p));
  if (off < kHdrBytes) return;
  const uint32_t blk_off = off - kHdrBytes;
  auto* hdr = reinterpret_cast<BlockHdr*>(static_cast<uintptr_t>(blk_off));
  const uint32_t cls = hdr->cls;
  if (cls >= kNumClasses) return;
  hdr->next_off = g_free_heads[cls];
  g_free_heads[cls] = blk_off;
}

inline uint32_t rd_u32_mem(uint32_t off) noexcept {
  const auto* p = reinterpret_cast<const uint8_t*>(static_cast<uintptr_t>(off));
  return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8U) |
         (static_cast<uint32_t>(p[2]) << 16U) | (static_cast<uint32_t>(p[3]) << 24U);
}

inline uint64_t rd_u64_mem(uint32_t off) noexcept {
  return static_cast<uint64_t>(rd_u32_mem(off)) |
         (static_cast<uint64_t>(rd_u32_mem(off + 4U)) << 32U);
}

}  // namespace

// Global C++ allocation operators
void* operator new(std::size_t n) { return wasm_alloc(n); }
void* operator new[](std::size_t n) { return wasm_alloc(n); }
void* operator new(std::size_t n, std::align_val_t) { return wasm_alloc(n); }
void* operator new[](std::size_t n, std::align_val_t) { return wasm_alloc(n); }
void operator delete(void* p) noexcept { wasm_free(p); }
void operator delete[](void* p) noexcept { wasm_free(p); }
void operator delete(void* p, std::size_t) noexcept { wasm_free(p); }
void operator delete[](void* p, std::size_t) noexcept { wasm_free(p); }
void operator delete(void* p, std::align_val_t) noexcept { wasm_free(p); }
void operator delete[](void* p, std::align_val_t) noexcept { wasm_free(p); }
void operator delete(void* p, std::size_t, std::align_val_t) noexcept { wasm_free(p); }
void operator delete[](void* p, std::size_t, std::align_val_t) noexcept { wasm_free(p); }

// Freestanding libc & compiler-rt integer intrinsics
extern "C" {

void* memcpy(void* dst, const void* src, std::size_t n) {
  auto* d = static_cast<uint8_t*>(dst);
  const auto* s = static_cast<const uint8_t*>(src);
  for (std::size_t i = 0; i < n; ++i) d[i] = s[i];
  return dst;
}

void* memmove(void* dst, const void* src, std::size_t n) {
  auto* d = static_cast<uint8_t*>(dst);
  const auto* s = static_cast<const uint8_t*>(src);
  if (d < s) {
    for (std::size_t i = 0; i < n; ++i) d[i] = s[i];
  } else if (d > s) {
    for (std::size_t i = n; i > 0; --i) d[i - 1] = s[i - 1];
  }
  return dst;
}

void* memset(void* dst, int ch, std::size_t n) {
  auto* d = static_cast<uint8_t*>(dst);
  const auto v = static_cast<uint8_t>(ch);
  for (std::size_t i = 0; i < n; ++i) d[i] = v;
  return dst;
}

int memcmp(const void* a, const void* b, std::size_t n) {
  const auto* pa = static_cast<const uint8_t*>(a);
  const auto* pb = static_cast<const uint8_t*>(b);
  for (std::size_t i = 0; i < n; ++i) {
    if (pa[i] != pb[i]) return static_cast<int>(pa[i]) - static_cast<int>(pb[i]);
  }
  return 0;
}

std::size_t strlen(const char* s) {
  std::size_t n = 0;
  while (s && s[n] != '\0') ++n;
  return n;
}

__extension__ unsigned __int128 __ashlti3(unsigned __int128 a, int b) noexcept {
  const unsigned s = static_cast<unsigned>(b) & 127U;
  const uint64_t lo = static_cast<uint64_t>(a);
  const uint64_t hi = static_cast<uint64_t>(a >> 64U);
  if (s == 0U) return a;
  if (s >= 64U) {
    return static_cast<unsigned __int128>(lo << (s - 64U)) << 64U;
  }
  const uint64_t nlo = lo << s;
  const uint64_t nhi = (hi << s) | (lo >> (64U - s));
  return (static_cast<unsigned __int128>(nhi) << 64U) | static_cast<unsigned __int128>(nlo);
}

__extension__ unsigned __int128 __lshrti3(unsigned __int128 a, int b) noexcept {
  const unsigned s = static_cast<unsigned>(b) & 127U;
  const uint64_t lo = static_cast<uint64_t>(a);
  const uint64_t hi = static_cast<uint64_t>(a >> 64U);
  if (s == 0U) return a;
  if (s >= 64U) {
    return static_cast<unsigned __int128>(hi >> (s - 64U));
  }
  const uint64_t nlo = (lo >> s) | (hi << (64U - s));
  const uint64_t nhi = hi >> s;
  return (static_cast<unsigned __int128>(nhi) << 64U) | static_cast<unsigned __int128>(nlo);
}

__extension__ __int128 __ashrti3(__int128 a, int b) noexcept {
  const unsigned s = static_cast<unsigned>(b) & 127U;
  const uint64_t lo = static_cast<uint64_t>(static_cast<unsigned __int128>(a));
  const int64_t hi = static_cast<int64_t>(static_cast<unsigned __int128>(a) >> 64U);
  if (s == 0U) return a;
  if (s >= 64U) {
    const int64_t nlo = hi >> (s - 64U);
    const int64_t nhi = hi >> 63;
    return static_cast<__int128>(
        (static_cast<unsigned __int128>(static_cast<uint64_t>(nhi)) << 64U) |
        static_cast<unsigned __int128>(static_cast<uint64_t>(nlo)));
  }
  const uint64_t nlo = (lo >> s) | (static_cast<uint64_t>(hi) << (64U - s));
  const int64_t nhi = hi >> s;
  return static_cast<__int128>(
      (static_cast<unsigned __int128>(static_cast<uint64_t>(nhi)) << 64U) |
      static_cast<unsigned __int128>(nlo));
}

// 128-bit integer multiply intrinsic (4x 32x32->64 u64 ops, mirroring Arisca/Src/Header.lean).
__extension__ unsigned __int128 __multi3(
    unsigned __int128 a,
    unsigned __int128 b) noexcept {
  const uint64_t alo = static_cast<uint64_t>(a);
  const uint64_t ahi = static_cast<uint64_t>(a >> 64U);
  const uint64_t blo = static_cast<uint64_t>(b);
  const uint64_t bhi = static_cast<uint64_t>(b >> 64U);

  const uint64_t a0 = alo & 0xFFFFFFFFULL;
  const uint64_t a1 = alo >> 32U;
  const uint64_t b0 = blo & 0xFFFFFFFFULL;
  const uint64_t b1 = blo >> 32U;

  const uint64_t p00 = a0 * b0;
  const uint64_t p01 = a0 * b1;
  const uint64_t p10 = a1 * b0;
  const uint64_t p11 = a1 * b1;

  const uint64_t mid1 = (p00 >> 32U) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  const uint64_t lo = (p00 & 0xFFFFFFFFULL) | (mid1 << 32U);
  const uint64_t carry = (mid1 >> 32U) + (p01 >> 32U) + (p10 >> 32U);
  const uint64_t hi = p11 + carry + alo * bhi + ahi * blo;
  return (static_cast<unsigned __int128>(hi) << 64U) | static_cast<unsigned __int128>(lo);
}

// Return static linear-memory floor above .data / shadow stack.
// Exported via wasm-ld --export=arisca_wasm_heap_base (no export_name attr -> 0 Sec 4).
uint32_t arisca_wasm_heap_base() noexcept {
  return align16(static_cast<uint32_t>(reinterpret_cast<uintptr_t>(&__heap_base)));
}

// Pure in-memory 0-WASI entry point (3 i32 params -> i32 art_len, 0 on failure/reject).
// Supports three self-describing AoS u64 AIG headers at `aig_off`:
//   1. 0x30474941 ("AIG0"): Converged d65af4f2 ArCtx descriptor
//      [magic, spec, n_in, n_and, n_out, aig_u64_ptr, olit_u32_ptr]
//      where `aig_u64_ptr` points to `u64 aig[n_in + 1 + n_and]` and `olit_u32_ptr` to `u32[n_out]`.
//   2. 0x31474941 ("AIG1"): Contiguous raw-AIG stream (io.cpp `parse_raw_aig`, spec=Miter)
//      [magic, n_in, n_and, n_out] + u64 ands[n_and] + u32 olits[n_out].
//   3. 0x54494d41 ("AMIT"): Gate-1 AMIT benchmark stream (spec=Miter, n_out = 2*w)
//      [magic, n_in, n_and, w] + u64 ands[n_and] + u32 olits[2*w].
// Exported via wasm-ld --export=arisca_wasm_solve_aig (no export_name attr -> 0 Sec 4).
uint32_t arisca_wasm_solve_aig(uint32_t aig_off, uint32_t art_off, uint32_t max_art) {
  const uint32_t mem_bytes = wasm_mem_bytes();
  if (aig_off > mem_bytes || mem_bytes - aig_off < 16U) return 0U;
  if (art_off > mem_bytes || max_art > mem_bytes - art_off) return 0U;

  const uint32_t magic = rd_u32_mem(aig_off);
  constexpr uint32_t kAig0Magic = 0x30474941U;  // "AIG0" (converged ArCtx descriptor)
  constexpr uint32_t kAmitMagic = 0x54494d41U;  // "AMIT" (Gate-1 AMIT)

  arisca::SpecKind spec = arisca::SpecKind::Miter;
  uint32_t n_in = 0U;
  uint32_t n_and = 0U;
  uint32_t n_out = 0U;
  uint32_t ands_off = 0U;
  uint32_t olit_off = 0U;
  uint32_t safe_end = art_off + max_art;

  auto bump_safe = [&](uint32_t end_off) {
    if (end_off > safe_end) safe_end = end_off;
  };

  if (magic == kAig0Magic) {
    if (mem_bytes - aig_off < 28U) return 0U;
    const uint32_t spec_u32 = rd_u32_mem(aig_off + 4U);
    if (spec_u32 == 0U) spec = arisca::SpecKind::UnsignedMul;
    else if (spec_u32 == 1U) spec = arisca::SpecKind::SignedMul;
    else if (spec_u32 == 2U) spec = arisca::SpecKind::Miter;
    else return 0U;
    n_in = rd_u32_mem(aig_off + 8U);
    n_and = rd_u32_mem(aig_off + 12U);
    n_out = rd_u32_mem(aig_off + 16U);
    const uint32_t aig_ptr = rd_u32_mem(aig_off + 20U);
    olit_off = rd_u32_mem(aig_off + 24U);
    const uint64_t total_nodes = static_cast<uint64_t>(n_in) + 1ULL + static_cast<uint64_t>(n_and);
    const uint64_t aig_bytes = total_nodes * 8ULL;
    const uint64_t olit_bytes = static_cast<uint64_t>(n_out) * 4ULL;
    if (aig_ptr > mem_bytes || aig_bytes > static_cast<uint64_t>(mem_bytes - aig_ptr)) return 0U;
    if (olit_off > mem_bytes || olit_bytes > static_cast<uint64_t>(mem_bytes - olit_off)) return 0U;
    ands_off = aig_ptr + (n_in + 1U) * 8U;
    bump_safe(aig_off + 28U);
    bump_safe(aig_ptr + static_cast<uint32_t>(aig_bytes));
    bump_safe(olit_off + static_cast<uint32_t>(olit_bytes));
  } else if (magic == arisca::RAW_AIG_MAGIC || magic == kAmitMagic) {
    n_in = rd_u32_mem(aig_off + 4U);
    n_and = rd_u32_mem(aig_off + 8U);
    const uint32_t w3 = rd_u32_mem(aig_off + 12U);
    if (magic == kAmitMagic) {
      if (w3 > 128U) return 0U;
      n_out = 2U * w3;
    } else {
      n_out = w3;
    }
    const uint64_t and_bytes = static_cast<uint64_t>(n_and) * 8ULL;
    const uint64_t out_bytes = static_cast<uint64_t>(n_out) * 4ULL;
    const uint64_t total = 16ULL + and_bytes + out_bytes;
    if (total > static_cast<uint64_t>(mem_bytes - aig_off)) return 0U;
    ands_off = aig_off + 16U;
    olit_off = ands_off + static_cast<uint32_t>(and_bytes);
    bump_safe(aig_off + static_cast<uint32_t>(total));
  } else {
    return 0U;
  }

  const uint64_t maxvar_u64 = static_cast<uint64_t>(n_in) + static_cast<uint64_t>(n_and);
  if (maxvar_u64 > 0x3FFFFFF0ULL) return 0U;
  const uint32_t maxlit = 2U * static_cast<uint32_t>(maxvar_u64) + 1U;

  // Reset freestanding heap strictly above caller's input and output buffers.
  wasm_heap_reset(safe_end);

  uint32_t written_len = 0U;
  {
    arisca::RawAig aig;
    aig.n_in = n_in;
    aig.ands.reserve(static_cast<std::size_t>(n_and));
    for (uint32_t k = 0U; k < n_and; ++k) {
      const uint32_t nd = n_in + 1U + k;
      const uint64_t entry = rd_u64_mem(ands_off + k * 8U);
      const uint32_t r0 = static_cast<uint32_t>(entry & 0xFFFFFFFFULL);
      const uint32_t r1 = static_cast<uint32_t>(entry >> 32U);
      if ((r0 >> 1U) >= nd || (r1 >> 1U) >= nd) return 0U;
      aig.ands.push_back(arisca::AndGate{r0, r1});
    }
    aig.outs.reserve(static_cast<std::size_t>(n_out));
    for (uint32_t j = 0U; j < n_out; ++j) {
      const uint32_t lit = rd_u32_mem(olit_off + j * 4U);
      if (lit > maxlit) return 0U;
      aig.outs.push_back(lit);
    }

    arisca::SolveConfig cfg;
    cfg.spec = spec;
    cfg.max_terms = 1'000'000U;
    cfg.max_steps = 2'000'000U;
    cfg.threads = 1U;

    const arisca::SolveOutcome outcome = arisca::solve_aig(aig, cfg);
    if (outcome.status == arisca::SolveStatus::Ok &&
        !outcome.art_bytes.empty() &&
        outcome.art_bytes.size() <= static_cast<std::size_t>(max_art)) {
      auto* dst = reinterpret_cast<uint8_t*>(static_cast<uintptr_t>(art_off));
      ::memcpy(dst, outcome.art_bytes.data(), outcome.art_bytes.size());
      written_len = static_cast<uint32_t>(outcome.art_bytes.size());
    }
  }
  wasm_heap_reset(safe_end);
  return written_len;
}

}  // extern "C"

#if defined(__clang__)
#pragma clang unsafe_buffer_usage end
#endif
