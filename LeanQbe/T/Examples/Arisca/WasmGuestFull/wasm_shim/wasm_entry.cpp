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
inline constexpr uint32_t kSmallChunkBytes = 65536U;
inline constexpr uint32_t kHdrBytes = 8U;
inline constexpr uint32_t kFtrBytes = 8U;
inline constexpr uint32_t kMetaBytes = kHdrBytes + kFtrBytes;
inline constexpr uint32_t kMinBlock = 32U;  // 8B hdr + 16B min payload + 8B ftr
inline constexpr uint32_t kAllocBit = 1U;
inline constexpr uint32_t kSmallTagBit = 0x80000000U;
inline constexpr uint32_t kSmallFlags = kSmallTagBit | kAllocBit;
inline constexpr uint32_t kSmallMaxBytes = 256U;
inline constexpr std::size_t kNumSmallClasses = 16U;
inline constexpr uint32_t kSizeMask = ~15U;
inline constexpr std::size_t kNumBins = 32U;

struct BlockTag {
  uint32_t sz_flags;
  uint32_t tag;
};
static_assert(sizeof(BlockTag) == kHdrBytes, "BlockTag must be 8 bytes");

struct FreeLinks {
  uint32_t prev;
  uint32_t next;
};
static_assert(sizeof(FreeLinks) <= kMinBlock - kMetaBytes, "FreeLinks fits in min payload");

struct SlabHeader {
  uint32_t prev;
  uint32_t next;
  uint32_t free_head;
  uint32_t used_count;
  uint32_t total_slots;
  uint32_t cls;
  uint32_t pad0;
  uint32_t pad1;
};
static_assert(sizeof(SlabHeader) == 32U, "SlabHeader must be 32 bytes");

struct ArenaState {
  uint32_t heap_cur{0U};
  uint32_t region_floor{0U};
  uint32_t non_empty_mask{0U};
  uint32_t free_bins[kNumBins] = {};
  uint32_t small_slabs[kNumSmallClasses] = {};
};

uint32_t g_heap_base = 0U;
uint32_t g_safe_end = 0U;
uint32_t g_tier_reset_end = 0U;
uint32_t g_heap_cur = 0U;
uint32_t g_heap_end = 0U;
uint32_t g_region_floor = 0U;
uint32_t g_non_empty_mask = 0U;
uint32_t g_free_bins[kNumBins] = {};
uint32_t g_small_slabs[kNumSmallClasses] = {};
ArenaState g_saved_arena{};

#define ARISCA_WASM_INLINE [[gnu::always_inline]] inline

ARISCA_WASM_INLINE uint32_t align16(uint32_t x) noexcept { return (x + 15U) & ~15U; }

ARISCA_WASM_INLINE uint32_t wasm_mem_bytes() noexcept {
  return static_cast<uint32_t>(__builtin_wasm_memory_size(0)) * kPageBytes;
}

ARISCA_WASM_INLINE BlockTag* blk_hdr(uint32_t blk) noexcept {
  return reinterpret_cast<BlockTag*>(static_cast<uintptr_t>(blk));
}

ARISCA_WASM_INLINE BlockTag* blk_ftr(uint32_t blk, uint32_t sz) noexcept {
  return reinterpret_cast<BlockTag*>(static_cast<uintptr_t>(blk + sz - kFtrBytes));
}

ARISCA_WASM_INLINE FreeLinks* blk_links(uint32_t blk) noexcept {
  return reinterpret_cast<FreeLinks*>(static_cast<uintptr_t>(blk + kHdrBytes));
}

ARISCA_WASM_INLINE void write_blk_tags(uint32_t blk, uint32_t sz, bool alloc) noexcept {
  const uint32_t sf = sz | (alloc ? kAllocBit : 0U);
  blk_hdr(blk)->sz_flags = sf;
  blk_hdr(blk)->tag = 0U;
  blk_ftr(blk, sz)->sz_flags = sf;
  blk_ftr(blk, sz)->tag = 0U;
}

ARISCA_WASM_INLINE uint32_t size_to_bin(uint32_t sz) noexcept {
  if (sz <= 144U) {
    return (sz - kMinBlock) >> 4U;
  }
  const uint32_t lz = static_cast<uint32_t>(__builtin_clz(sz - 1U));
  const uint32_t bit = 31U - lz;
  const uint32_t b = 8U + (bit - 7U);
  return b < kNumBins ? b : static_cast<uint32_t>(kNumBins - 1U);
}

ARISCA_WASM_INLINE void bin_insert(uint32_t blk, uint32_t sz) noexcept {
  const uint32_t b = size_to_bin(sz);
  const uint32_t head = g_free_bins[b];
  FreeLinks* lnk = blk_links(blk);
  lnk->prev = 0U;
  lnk->next = head;
  if (head != 0U) {
    blk_links(head)->prev = blk;
  }
  g_free_bins[b] = blk;
  g_non_empty_mask |= (1U << b);
}

ARISCA_WASM_INLINE void bin_unlink(uint32_t blk, uint32_t sz) noexcept {
  const uint32_t b = size_to_bin(sz);
  const FreeLinks* lnk = blk_links(blk);
  const uint32_t prev = lnk->prev;
  const uint32_t next = lnk->next;
  if (prev != 0U) {
    blk_links(prev)->next = next;
  } else {
    g_free_bins[b] = next;
    if (next == 0U) {
      g_non_empty_mask &= ~(1U << b);
    }
  }
  if (next != 0U) {
    blk_links(next)->prev = prev;
  }
}

ARISCA_WASM_INLINE void clear_bins() noexcept {
  g_non_empty_mask = 0U;
  for (std::size_t i = 0; i < kNumBins; ++i) {
    g_free_bins[i] = 0U;
  }
}

ARISCA_WASM_INLINE void clear_small_bins() noexcept {
  for (std::size_t i = 0; i < kNumSmallClasses; ++i) {
    g_small_slabs[i] = 0U;
  }
}

ARISCA_WASM_INLINE SlabHeader* slab_hdr(uint32_t slab_off) noexcept {
  return reinterpret_cast<SlabHeader*>(static_cast<uintptr_t>(slab_off));
}

ARISCA_WASM_INLINE void slab_link(uint32_t cls, uint32_t slab_off) noexcept {
  const uint32_t head = g_small_slabs[cls];
  SlabHeader* sh = slab_hdr(slab_off);
  sh->prev = 0U;
  sh->next = head;
  if (head != 0U) {
    slab_hdr(head)->prev = slab_off;
  }
  g_small_slabs[cls] = slab_off;
}

ARISCA_WASM_INLINE void slab_unlink(uint32_t cls, uint32_t slab_off) noexcept {
  const SlabHeader* sh = slab_hdr(slab_off);
  const uint32_t prev = sh->prev;
  const uint32_t next = sh->next;
  if (prev != 0U) {
    slab_hdr(prev)->next = next;
  } else {
    g_small_slabs[cls] = next;
  }
  if (next != 0U) {
    slab_hdr(next)->prev = prev;
  }
}

#undef ARISCA_WASM_INLINE

inline void wasm_heap_reset(uint32_t min_base) noexcept {
  const uint32_t hb = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(&__heap_base));
  const uint32_t start = align16(min_base > hb ? min_base : hb) + kHdrBytes;
  g_heap_base = start;
  g_region_floor = start;
  g_heap_cur = start;
  g_heap_end = wasm_mem_bytes();
  clear_bins();
  clear_small_bins();
  g_saved_arena = ArenaState{};
}

inline void ensure_heap_capacity(uint32_t need_end) noexcept {
  if (need_end > g_heap_end) {
    const uint32_t deficit = need_end - g_heap_end;
    uint32_t pages = (deficit + kPageBytes - 1U) / kPageBytes;
    if (pages < 16U) pages = 16U;  // grow by at least 1 MiB to amortize memory.grow
    const int prev = __builtin_wasm_memory_grow(0, static_cast<int>(pages));
    if (prev < 0) {
      pages = (deficit + kPageBytes - 1U) / kPageBytes;
      if (__builtin_wasm_memory_grow(0, static_cast<int>(pages)) < 0) {
        __builtin_trap();
      }
    }
    g_heap_end = wasm_mem_bytes();
  }
}

[[gnu::noinline]] void* wasm_alloc_large(std::size_t n) noexcept {
  if (g_heap_cur == 0U) {
    wasm_heap_reset(0U);
  }
  if (n > 0x7FFF0000U) {
    __builtin_trap();
  }
  const uint32_t payload = align16(static_cast<uint32_t>(n < 16U ? 16U : n));
  const uint32_t need = payload + kMetaBytes;
  if (need < payload) {
    __builtin_trap();
  }

  const uint32_t target_bin = size_to_bin(need);
  uint32_t chosen = 0U;
  uint32_t chosen_sz = 0U;

  // 1. Check target bin (bounded best-fit scan within bin).
  if ((g_non_empty_mask & (1U << target_bin)) != 0U) {
    uint32_t cur = g_free_bins[target_bin];
    for (uint32_t steps = 0U; cur != 0U && steps < 64U; ++steps) {
      const uint32_t csz = blk_hdr(cur)->sz_flags & kSizeMask;
      if (csz >= need && (chosen == 0U || csz < chosen_sz)) {
        chosen = cur;
        chosen_sz = csz;
        if (csz == need) {
          break;
        }
      }
      cur = blk_links(cur)->next;
    }
  }

  // 2. Otherwise take head of smallest strictly larger non-empty bin in O(1).
  if (chosen == 0U && target_bin + 1U < kNumBins) {
    const uint32_t upper = g_non_empty_mask & (~0U << (target_bin + 1U));
    if (upper != 0U) {
      const uint32_t b = static_cast<uint32_t>(__builtin_ctz(upper));
      chosen = g_free_bins[b];
      chosen_sz = blk_hdr(chosen)->sz_flags & kSizeMask;
    }
  }

  if (chosen != 0U) {
    bin_unlink(chosen, chosen_sz);
    const uint32_t rem = chosen_sz - need;
    if (rem >= kMinBlock) {
      write_blk_tags(chosen, need, true);
      const uint32_t rem_blk = chosen + need;
      write_blk_tags(rem_blk, rem, false);
      bin_insert(rem_blk, rem);
    } else {
      write_blk_tags(chosen, chosen_sz, true);
    }
    return reinterpret_cast<void*>(static_cast<uintptr_t>(chosen + kHdrBytes));
  }

  // 3. Bump-allocate from top of linear memory.
  if (g_heap_cur > 0xFFFF0000U - need) {
    __builtin_trap();
  }
  const uint32_t need_end = g_heap_cur + need;
  ensure_heap_capacity(need_end);
  const uint32_t blk = g_heap_cur;
  g_heap_cur = need_end;
  write_blk_tags(blk, need, true);
  return reinterpret_cast<void*>(static_cast<uintptr_t>(blk + kHdrBytes));
}

[[gnu::noinline]] void wasm_free_large(uint32_t blk, uint32_t sf) noexcept {
  if ((sf & kAllocBit) == 0U) return;
  uint32_t sz = sf & kSizeMask;
  if (sz < kMinBlock) return;

  // Immediate backward coalescing.
  if (blk > g_region_floor) {
    const uint32_t psf = reinterpret_cast<const BlockTag*>(static_cast<uintptr_t>(blk - kFtrBytes))->sz_flags;
    if ((psf & kAllocBit) == 0U) {
      const uint32_t psz = psf & kSizeMask;
      const uint32_t pblk = blk - psz;
      if (pblk >= g_region_floor && psz >= kMinBlock) {
        bin_unlink(pblk, psz);
        blk = pblk;
        sz += psz;
      }
    }
  }

  // Immediate forward coalescing.
  const uint32_t nxt = blk + sz;
  if (nxt < g_heap_cur) {
    const uint32_t nsf = blk_hdr(nxt)->sz_flags;
    if ((nsf & kAllocBit) == 0U) {
      const uint32_t nsz = nsf & kSizeMask;
      if (nsz >= kMinBlock) {
        bin_unlink(nxt, nsz);
        sz += nsz;
      }
    }
  }

  // Shrink bump frontier in O(1) when freeing top block.
  if (blk + sz == g_heap_cur) {
    g_heap_cur = blk;
    return;
  }

  write_blk_tags(blk, sz, false);
  bin_insert(blk, sz);
}

[[gnu::noinline]] void* wasm_alloc_small_refill(uint32_t cls) noexcept {
  if (g_heap_cur == 0U) {
    wasm_heap_reset(0U);
  }
  const uint32_t stride = 32U + (cls << 4U);  // 16B hdr+pad + (cls+1)*16B aligned payload
  const uint32_t slab_payload_bytes = kSmallChunkBytes - kMetaBytes;
  void* raw_slab = wasm_alloc_large(slab_payload_bytes);
  const uint32_t slab_off = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(raw_slab));
  const uint32_t slab_end = slab_off + slab_payload_bytes;

  SlabHeader* sh = slab_hdr(slab_off);
  sh->prev = 0U;
  sh->next = 0U;
  sh->cls = cls;

  const uint32_t hdr_sf = kSmallFlags | (cls << 4U);
  uint32_t cur = slab_off + sizeof(SlabHeader);
  const uint32_t first_off = cur + 16U;
  blk_hdr(cur + kHdrBytes)->sz_flags = hdr_sf;
  blk_hdr(cur + kHdrBytes)->tag = (cur + kHdrBytes) - slab_off;
  cur += stride;

  uint32_t head = 0U;
  uint32_t total = 1U;
  while (cur + stride <= slab_end) {
    const uint32_t blk = cur + kHdrBytes;
    blk_hdr(blk)->sz_flags = hdr_sf;
    blk_hdr(blk)->tag = blk - slab_off;
    const uint32_t off = cur + 16U;
    *reinterpret_cast<uint32_t*>(static_cast<uintptr_t>(off)) = head;
    head = off;
    ++total;
    cur += stride;
  }
  sh->free_head = head;
  sh->used_count = 1U;
  sh->total_slots = total;
  if (head != 0U) {
    slab_link(cls, slab_off);
  }
  return reinterpret_cast<void*>(static_cast<uintptr_t>(first_off));
}

[[gnu::always_inline]] inline void* wasm_alloc_fast(std::size_t n) noexcept {
  if (n <= kSmallMaxBytes) {
    const uint32_t cls = (n <= 16U) ? 0U : ((static_cast<uint32_t>(n) - 1U) >> 4U);
    const uint32_t slab_off = g_small_slabs[cls];
    if (slab_off != 0U) {
      SlabHeader* sh = slab_hdr(slab_off);
      const uint32_t head = sh->free_head;
      const uint32_t next = *reinterpret_cast<const uint32_t*>(static_cast<uintptr_t>(head));
      sh->free_head = next;
      sh->used_count += 1U;
      if (next == 0U) {
        slab_unlink(cls, slab_off);
      }
      return reinterpret_cast<void*>(static_cast<uintptr_t>(head));
    }
    return wasm_alloc_small_refill(cls);
  }
  return wasm_alloc_large(n);
}

[[gnu::always_inline]] inline void wasm_free_fast(void* p) noexcept {
  if (!p) return;
  const uint32_t off = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(p));
  if (off < kHdrBytes) return;
  const uint32_t blk = off - kHdrBytes;
  if (blk < g_region_floor || blk >= g_heap_cur) return;
  const uint32_t sf = blk_hdr(blk)->sz_flags;
  if (static_cast<int32_t>(sf) < 0) {
    const uint32_t cls = (sf >> 4U) & 15U;
    const uint32_t slab_off = blk - blk_hdr(blk)->tag;
    if (slab_off < g_region_floor) return;
    SlabHeader* sh = slab_hdr(slab_off);
    const uint32_t old_head = sh->free_head;
    *reinterpret_cast<uint32_t*>(static_cast<uintptr_t>(off)) = old_head;
    sh->free_head = off;
    const uint32_t new_used = sh->used_count - 1U;
    sh->used_count = new_used;
    if (new_used == 0U) {
      if (old_head != 0U) {
        slab_unlink(cls, slab_off);
      }
      const uint32_t slab_blk = slab_off - kHdrBytes;
      wasm_free_large(slab_blk, blk_hdr(slab_blk)->sz_flags);
    } else if (old_head == 0U) {
      slab_link(cls, slab_off);
    }
    return;
  }
  wasm_free_large(blk, sf);
}

[[gnu::noinline]] void* wasm_alloc(std::size_t n) noexcept { return wasm_alloc_fast(n); }
[[gnu::noinline]] void wasm_free(void* p) noexcept { wasm_free_fast(p); }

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

// Global C++ allocation operators (`_Znwm` and `_ZdlPv` inline the fast path directly;
// secondary array/aligned/sized forms route through `wasm_alloc`/`wasm_free` so
// `-fmerge-functions` never turns `_Znwm`/`_ZdlPv` into call thunks).
[[gnu::always_inline]] void* operator new(std::size_t n) { return wasm_alloc_fast(n); }
[[gnu::always_inline]] void operator delete(void* p) noexcept { wasm_free_fast(p); }
[[gnu::always_inline]] void* operator new[](std::size_t n) { return wasm_alloc(n); }
[[gnu::always_inline]] void* operator new(std::size_t n, std::align_val_t) { return wasm_alloc(n); }
[[gnu::always_inline]] void* operator new[](std::size_t n, std::align_val_t) { return wasm_alloc(n); }
[[gnu::always_inline]] void operator delete[](void* p) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete(void* p, std::size_t) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete[](void* p, std::size_t) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete(void* p, std::align_val_t) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete[](void* p, std::align_val_t) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete(void* p, std::size_t, std::align_val_t) noexcept { wasm_free(p); }
[[gnu::always_inline]] void operator delete[](void* p, std::size_t, std::align_val_t) noexcept { wasm_free(p); }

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

[[gnu::noinline]] void* wasm_realloc_nonregion(void* p, uint32_t blk, std::size_t new_bytes) noexcept {
  void* np = wasm_alloc(new_bytes);
  const uint32_t sf = blk_hdr(blk)->sz_flags;
  const uint32_t old_payload = (static_cast<int32_t>(sf) < 0)
                                   ? (16U + (((sf >> 4U) & 15U) << 4U))
                                   : ((sf & kSizeMask) - kMetaBytes);
  const std::size_t copy_n = new_bytes < old_payload ? new_bytes : static_cast<std::size_t>(old_payload);
  ::memcpy(np, p, copy_n);
  return np;
}

[[gnu::noinline]] void* wasm_realloc_small_grow(void* p, uint32_t sf, std::size_t new_bytes) noexcept {
  const uint32_t cls = (sf >> 4U) & 15U;
  const uint32_t old_payload = 16U + (cls << 4U);
  if (new_bytes <= old_payload) {
    return p;
  }
  void* np = wasm_alloc(new_bytes);
  ::memcpy(np, p, old_payload);
  wasm_free(p);
  return np;
}

[[gnu::noinline]] bool wasm_realloc_coalesce_next(uint32_t blk, uint32_t sz, uint32_t need) noexcept {
  const uint32_t nxt = blk + sz;
  if (nxt >= g_heap_cur) {
    return false;
  }
  const uint32_t nsf = blk_hdr(nxt)->sz_flags;
  if ((nsf & kAllocBit) != 0U) {
    return false;
  }
  const uint32_t nsz = nsf & kSizeMask;
  if (nsz < kMinBlock || sz + nsz < need) {
    return false;
  }
  bin_unlink(nxt, nsz);
  const uint32_t comb = sz + nsz;
  const uint32_t rem = comb - need;
  if (rem >= kMinBlock) {
    write_blk_tags(blk, need, true);
    const uint32_t rem_blk = blk + need;
    write_blk_tags(rem_blk, rem, false);
    bin_insert(rem_blk, rem);
  } else {
    write_blk_tags(blk, comb, true);
  }
  return true;
}

[[gnu::noinline]] void* wasm_realloc_large_grow(void* p, uint32_t blk, uint32_t sf, std::size_t new_bytes) noexcept {
  const uint32_t sz = sf & kSizeMask;
  const uint32_t payload = align16(static_cast<uint32_t>(new_bytes < 16U ? 16U : new_bytes));
  const uint32_t need = payload + kMetaBytes;
  if (need <= sz) {
    return p;
  }
  if (blk + sz == g_heap_cur) {
    const uint32_t extra = need - sz;
    if (g_heap_cur > 0xFFFF0000U - extra) {
      __builtin_trap();
    }
    const uint32_t need_end = g_heap_cur + extra;
    ensure_heap_capacity(need_end);
    g_heap_cur = need_end;
    write_blk_tags(blk, need, true);
    return p;
  }
  if (wasm_realloc_coalesce_next(blk, sz, need)) {
    return p;
  }
  void* np = wasm_alloc_large(new_bytes);
  ::memcpy(np, p, sz - kMetaBytes);
  wasm_free_large(blk, sf);
  return np;
}

void* arisca_wasm_realloc(void* p, std::size_t new_bytes) noexcept {
  if (!p) {
    return wasm_alloc(new_bytes);
  }
  if (new_bytes == 0U) {
    wasm_free(p);
    return nullptr;
  }
  if (new_bytes > 0x7FFF0000U) {
    __builtin_trap();
  }
  const uint32_t off = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(p));
  if (off < kHdrBytes) {
    return wasm_alloc(new_bytes);
  }
  const uint32_t blk = off - kHdrBytes;
  if (blk < g_region_floor || blk >= g_heap_cur) {
    return wasm_realloc_nonregion(p, blk, new_bytes);
  }
  const uint32_t sf = blk_hdr(blk)->sz_flags;
  if (static_cast<int32_t>(sf) < 0) {
    return wasm_realloc_small_grow(p, sf, new_bytes);
  }
  return wasm_realloc_large_grow(p, blk, sf, new_bytes);
}

// Per-strategy O(1) arena mark/reset hook called by `reduce.cpp`
// (`0=mark, 1=rewind, 2=restore, 3=full_reset`).
void arisca_wasm_arena_ctl(uint32_t op) noexcept {
  if (op == 0U) {
    if (g_heap_cur == 0U) {
      wasm_heap_reset(0U);
    }
    g_saved_arena.heap_cur = g_heap_cur;
    g_saved_arena.region_floor = g_region_floor;
    g_saved_arena.non_empty_mask = g_non_empty_mask;
    for (std::size_t i = 0; i < kNumBins; ++i) {
      g_saved_arena.free_bins[i] = g_free_bins[i];
    }
    for (std::size_t i = 0; i < kNumSmallClasses; ++i) {
      g_saved_arena.small_slabs[i] = g_small_slabs[i];
    }
    g_region_floor = g_heap_cur;
    clear_bins();
    clear_small_bins();
  } else if (op == 1U) {
    g_heap_cur = g_region_floor;
    clear_bins();
    clear_small_bins();
  } else if (op == 3U) {
    wasm_heap_reset(g_tier_reset_end > g_safe_end ? g_tier_reset_end : g_safe_end);
  } else {
    g_heap_cur = g_saved_arena.heap_cur;
    g_region_floor = g_saved_arena.region_floor;
    g_non_empty_mask = g_saved_arena.non_empty_mask;
    for (std::size_t i = 0; i < kNumBins; ++i) {
      g_free_bins[i] = g_saved_arena.free_bins[i];
    }
    for (std::size_t i = 0; i < kNumSmallClasses; ++i) {
      g_small_slabs[i] = g_saved_arena.small_slabs[i];
    }
  }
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
  // Do NOT pre-reserve `art_off + max_art` (up to 32 MiB) ahead of the heap; instead start the
  // heap right at `art_off` and overlap-safely `memmove` the final `.art` bytes at exit.
  uint32_t safe_end = art_off;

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

  // Reset freestanding heap strictly above caller's input buffers (and `art_off`).
  g_safe_end = safe_end;
  wasm_heap_reset(safe_end);

  uint32_t written_len = 0U;
  {
    arisca::RawAig aig;
    aig.n_in = n_in;
    aig.ands.reserve(static_cast<std::size_t>(n_and));
    for (uint32_t k = 0U; k < n_and; ++k) {
      const uint32_t nd = n_in + 1U + k;
      const uint64_t entry = rd_u64_mem(ands_off + k * 8U);
      uint32_t r0 = static_cast<uint32_t>(entry & 0xFFFFFFFFULL);
      uint32_t r1 = static_cast<uint32_t>(entry >> 32U);
      if ((r0 >> 1U) >= nd || (r1 >> 1U) >= nd) return 0U;
      if (r0 < r1) std::swap(r0, r1);
      aig.ands.push_back(arisca::AndGate{r0, r1});
    }
    aig.outs.reserve(static_cast<std::size_t>(n_out));
    for (uint32_t j = 0U; j < n_out; ++j) {
      const uint32_t lit = rd_u32_mem(olit_off + j * 4U);
      if (lit > maxlit) return 0U;
      aig.outs.push_back(lit);
    }
    // Preserve `aig.ands` and `aig.outs` across portfolio-tier heap resets (`op == 3U`).
    g_tier_reset_end = align16(g_heap_cur);

    arisca::SolveConfig cfg;
    cfg.spec = spec;
    cfg.max_terms = 1'000'000U;
    cfg.max_steps = 2'000'000U;
    cfg.threads = 1U;

    const arisca::SolveOutcome outcome = arisca::solve_aig(aig, cfg);
    const uint32_t cur_mem_bytes = wasm_mem_bytes();
    if (outcome.status == arisca::SolveStatus::Ok &&
        !outcome.art_bytes.empty() &&
        outcome.art_bytes.size() <= static_cast<std::size_t>(max_art) &&
        art_off <= cur_mem_bytes &&
        outcome.art_bytes.size() <= static_cast<std::size_t>(cur_mem_bytes - art_off)) {
      // Freeze allocator frees BEFORE `memmove` overwrites heap blocks starting at `art_off`,
      // so `~SolveOutcome()` / `~RawAig()` skip `wasm_free_fast` on `.art`-overwritten headers.
      g_region_floor = g_heap_cur;
      auto* dst = reinterpret_cast<uint8_t*>(static_cast<uintptr_t>(art_off));
      ::memmove(dst, outcome.art_bytes.data(), outcome.art_bytes.size());
      written_len = static_cast<uint32_t>(outcome.art_bytes.size());
    }
  }
  const uint32_t art_end = art_off + written_len;
  const uint32_t post_art_end = art_end > safe_end ? art_end : safe_end;
  wasm_heap_reset(post_art_end);
  return written_len;
}

}  // extern "C"

#if defined(__clang__)
#pragma clang unsafe_buffer_usage end
#endif
