/* kissat_work_sizing.h: Adaptive workspace sizing, OOM growth, and THP policy helpers
 * for the LeanQbe Kissat CLI/benchmark harnesses. */
#ifndef KISSAT_WORK_SIZING_H
#define KISSAT_WORK_SIZING_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>

#if defined(__linux__)
#ifndef MADV_NOHUGEPAGE
#include <linux/mman.h>
#endif
#if !defined(__USE_MISC)
#ifdef __cplusplus
extern "C" {
#endif
#ifdef __THROW
extern int madvise(void *addr, size_t length, int advice) __THROW;
#else
extern int madvise(void *addr, size_t length, int advice);
#endif
#ifdef __cplusplus
}
#endif
#endif
#endif

#define KISSAT_WORK_MIN_BYTES ((size_t)(16ULL << 20))
#define KISSAT_WORK_INIT_MAX_BYTES ((size_t)(64ULL << 20))
#define KISSAT_WORK_CNF_SCALE ((size_t)512ULL)
#define KISSAT_WORK_OOM_GROWTH ((size_t)4ULL)
#define KISSAT_WORK_THP_CROSSOVER_BYTES ((size_t)(64ULL << 20))

#define KISSAT_M6_HDR_MAGIC UINT64_C(0x4D36484452455831)
#define KISSAT_M6_EXT_WORDS ((size_t)288u)
#define KISSAT_HDR_VALUES_WORD ((size_t)8u)
#define KISSAT_HDR_OOM_WORD ((size_t)95u)
#define KISSAT_HDR_MIN_WORDS ((size_t)96u)

/* Returns the smallest power of 2 >= `x`, saturating at `SIZE_MAX` on overflow. */
static inline size_t kissat_pow2ceil_size(size_t x) {
  if (x <= 1u) return x;
  size_t p = 1u;
  size_t half_max = ((size_t)-1) >> 1;
  while (p < x) {
    if (p > half_max) return (size_t)-1;
    p <<= 1;
  }
  return p;
}

/* Computes initial workspace size: `clamp(pow2ceil(K * cnf_len), 16 MiB, 64 MiB)` capped by
 * `max_work_bytes` (returns 0 if `max_work_bytes == 0`). */
static inline size_t kissat_initial_work_bytes(size_t cnf_len, size_t max_work_bytes) {
  if (max_work_bytes == 0u) return 0u;
  size_t cap = (max_work_bytes < KISSAT_WORK_INIT_MAX_BYTES)
                   ? max_work_bytes
                   : KISSAT_WORK_INIT_MAX_BYTES;
  size_t scaled = (cnf_len > ((size_t)-1) / KISSAT_WORK_CNF_SCALE)
                      ? (size_t)-1
                      : (cnf_len * KISSAT_WORK_CNF_SCALE);
  size_t w = kissat_pow2ceil_size(scaled);
  if (w < KISSAT_WORK_MIN_BYTES) w = KISSAT_WORK_MIN_BYTES;
  if (w > cap) w = cap;
  return w;
}

/* Computes the next OOM retry workspace size (`x4` growth, capped at `max_work_bytes`).
 * Returns 0 when `cur_work_bytes >= max_work_bytes` or `max_work_bytes == 0`. */
static inline size_t kissat_next_work_bytes(size_t cur_work_bytes, size_t max_work_bytes) {
  if (cur_work_bytes >= max_work_bytes || max_work_bytes == 0u) return 0u;
  if (cur_work_bytes == 0u) {
    return (max_work_bytes < KISSAT_WORK_MIN_BYTES) ? max_work_bytes : KISSAT_WORK_MIN_BYTES;
  }
  size_t grown = (cur_work_bytes > ((size_t)-1) / KISSAT_WORK_OOM_GROWTH)
                     ? max_work_bytes
                     : (cur_work_bytes * KISSAT_WORK_OOM_GROWTH);
  return (grown > max_work_bytes) ? max_work_bytes : grown;
}

/* Returns 1 iff `MADV_NOHUGEPAGE` should be applied for `work_bytes` (below the 64 MiB THP
 * crossover threshold, avoiding 2 MiB huge-page zero-fill on small CNFs without regressing
 * large solves). */
static inline int kissat_should_disable_thp(size_t work_bytes) {
  return (work_bytes > 0u && work_bytes < KISSAT_WORK_THP_CROSSOVER_BYTES) ? 1 : 0;
}

/* Applies the THP policy (`MADV_NOHUGEPAGE` only when `work_bytes < 64 MiB`) to `[addr, addr+len)`.
 * Returns 0 on success or no-op, or -1 if `madvise` fails. */
static inline int kissat_apply_work_thp_policy(void *addr, size_t len, size_t work_bytes) {
  if (!addr || len == 0u) return 0;
#if defined(__linux__) && defined(MADV_NOHUGEPAGE)
  if (kissat_should_disable_thp(work_bytes)) {
    return (madvise(addr, len, MADV_NOHUGEPAGE) == 0) ? 0 : -1;
  }
#else
  (void)work_bytes;
#endif
  return 0;
}

static inline uint64_t kissat_read_hdr_u64(const uint8_t *base, size_t word_idx) {
  uint64_t v = 0;
  memcpy(&v, base + word_idx * 8u, sizeof(v));
  return v;
}

static inline int kissat_hdr_failed_oom(const uint8_t *hdr) {
  if (kissat_read_hdr_u64(hdr, KISSAT_HDR_OOM_WORD) != 0ULL) return 1;
  if (kissat_read_hdr_u64(hdr, KISSAT_HDR_VALUES_WORD) == 0ULL &&
      (kissat_read_hdr_u64(hdr, 0u) != 0ULL || kissat_read_hdr_u64(hdr, 1u) != 0ULL)) {
    return 1;
  }
  return 0;
}

/* Returns 1 if `kissat_solve_bytes` returned UNKNOWN (`solve_ret == 0`) because the workspace was
 * exhausted (either runtime `h->oom != 0` or init-time rejection after valid header parse in
 * `FullM6Hdr` or `PlainHdr` layout). */
static inline int kissat_work_failed_oom(const void *work, size_t work_len, uint64_t solve_ret) {
  if (solve_ret != 0ULL || !work) return 0;
  uintptr_t wp = (uintptr_t)work;
  size_t pad = (wp & 7u) ? (size_t)(8u - (wp & 7u)) : 0u;
  if (work_len < pad) return 0;
  const uint8_t *p = (const uint8_t *)work + pad;
  size_t avail = work_len - pad;
  size_t ext_bytes = KISSAT_M6_EXT_WORDS * 8u;
  size_t min_hdr_bytes = KISSAT_HDR_MIN_WORDS * 8u;
  if (avail >= 8u && kissat_read_hdr_u64(p, 0u) == KISSAT_M6_HDR_MAGIC) {
    return (avail >= ext_bytes + min_hdr_bytes) ? kissat_hdr_failed_oom(p + ext_bytes) : 0;
  }
  if (avail < min_hdr_bytes) return 0;
  if (kissat_hdr_failed_oom(p)) return 1;
  if (kissat_read_hdr_u64(p, KISSAT_HDR_VALUES_WORD) != 0ULL) return 0;
  return (avail >= ext_bytes + min_hdr_bytes) ? kissat_hdr_failed_oom(p + ext_bytes) : 0;
}

#endif /* KISSAT_WORK_SIZING_H */
