#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "work_sizing.h"

#define KiB ((size_t)1024u)
#define MiB ((size_t)(1024u * 1024u))

static void wr_u64(uint8_t *base, size_t word_idx, uint64_t v) {
  memcpy(base + word_idx * 8u, &v, sizeof(v));
}

static void test_pow2ceil(void) {
  assert(kissat_pow2ceil_size(0u) == 0u);
  assert(kissat_pow2ceil_size(1u) == 1u);
  assert(kissat_pow2ceil_size(2u) == 2u);
  assert(kissat_pow2ceil_size(3u) == 4u);
  assert(kissat_pow2ceil_size(4u) == 4u);
  assert(kissat_pow2ceil_size(5u) == 8u);
  assert(kissat_pow2ceil_size(4u * MiB) == 4u * MiB);
  assert(kissat_pow2ceil_size(4u * MiB + 1u) == 8u * MiB);
  size_t hi_pow2 = ((size_t)1u) << (sizeof(size_t) * 8u - 1u);
  assert(kissat_pow2ceil_size(hi_pow2) == hi_pow2);
  assert(kissat_pow2ceil_size(hi_pow2 + 1u) == (size_t)-1);
  assert(kissat_pow2ceil_size((size_t)-1) == (size_t)-1);
}

static void test_initial_work_bytes(void) {
  assert(kissat_initial_work_bytes(1024u, 0u) == 0u);

  /* Below 4 MiB floor (<= 8 KiB * 512) -> clamped up to 4 MiB. */
  assert(kissat_initial_work_bytes(0u, 64u * MiB) == 4u * MiB);
  assert(kissat_initial_work_bytes(741u, 64u * MiB) == 4u * MiB);
  assert(kissat_initial_work_bytes(8u * KiB, 64u * MiB) == 4u * MiB);

  /* Smooth power-of-2 steps above 8 KiB * 512 = 4 MiB up to 64 MiB cap. */
  assert(kissat_initial_work_bytes(8u * KiB + 1u, 64u * MiB) == 8u * MiB);
  assert(kissat_initial_work_bytes(15u * KiB, 64u * MiB) == 8u * MiB);
  assert(kissat_initial_work_bytes(16u * KiB, 64u * MiB) == 8u * MiB);
  assert(kissat_initial_work_bytes(16u * KiB + 1u, 64u * MiB) == 16u * MiB);
  assert(kissat_initial_work_bytes(24u * KiB, 64u * MiB) == 16u * MiB);
  assert(kissat_initial_work_bytes(48u * KiB, 64u * MiB) == 32u * MiB);
  assert(kissat_initial_work_bytes(64u * KiB, 64u * MiB) == 32u * MiB);
  assert(kissat_initial_work_bytes(64u * KiB + 1u, 64u * MiB) == 64u * MiB);
  assert(kissat_initial_work_bytes(1u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_initial_work_bytes(32u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_initial_work_bytes((size_t)-1, 64u * MiB) == 64u * MiB);

  /* Respect explicit max_work_bytes < 4 MiB (e.g. --work-mb 1) and > 64 MiB. */
  assert(kissat_initial_work_bytes(100u, 1u * MiB) == 1u * MiB);
  assert(kissat_initial_work_bytes(12u * KiB, 16u * MiB) == 8u * MiB);
  assert(kissat_initial_work_bytes(48u * KiB, 16u * MiB) == 16u * MiB);
  assert(kissat_initial_work_bytes(100u, 512u * MiB) == 4u * MiB);
  assert(kissat_initial_work_bytes(32u * MiB, 512u * MiB) == 64u * MiB);
}

static void test_next_work_bytes(void) {
  assert(kissat_next_work_bytes(4u * MiB, 64u * MiB) == 16u * MiB);
  assert(kissat_next_work_bytes(16u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_next_work_bytes(64u * MiB, 64u * MiB) == 0u);
  assert(kissat_next_work_bytes(32u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_next_work_bytes(1u * MiB, 1u * MiB) == 0u);
  assert(kissat_next_work_bytes(4u * MiB, 0u) == 0u);
  assert(kissat_next_work_bytes(0u, 16u * MiB) == 4u * MiB);
  assert(kissat_next_work_bytes(0u, 2u * MiB) == 2u * MiB);
  assert(kissat_next_work_bytes(((size_t)-1) / 2u, (size_t)-1) == (size_t)-1);
}

#if defined(__linux__)
static int vma_has_nh_flag(void *p) {
  FILE *f = fopen("/proc/self/smaps", "r");
  if (!f) return -1;
  char line[512];
  uintptr_t addr = (uintptr_t)p;
  int in_vma = 0;
  int found_nh = -1;
  while (fgets(line, sizeof(line), f)) {
    unsigned long lo = 0, hi = 0;
    if (sscanf(line, "%lx-%lx", &lo, &hi) == 2) {
      in_vma = (addr >= lo && addr < hi);
      if (in_vma) found_nh = 0;
    } else if (in_vma && strncmp(line, "VmFlags:", 8) == 0) {
      found_nh = (strstr(line, " nh") != NULL) ? 1 : 0;
      break;
    }
  }
  fclose(f);
  return found_nh;
}
#endif

static void test_thp_policy(void) {
  assert(kissat_should_disable_thp(0u) == 0);
  assert(kissat_should_disable_thp(1u * MiB) == 1);
  assert(kissat_should_disable_thp(4u * MiB) == 1);
  assert(kissat_should_disable_thp(8u * MiB) == 1);
  assert(kissat_should_disable_thp(16u * MiB - 1u) == 1);
  assert(kissat_should_disable_thp(16u * MiB) == 0);
  assert(kissat_should_disable_thp(32u * MiB) == 0);
  assert(kissat_should_disable_thp(64u * MiB) == 0);

  assert(kissat_apply_work_thp_policy(NULL, 4u * MiB, 4u * MiB) == 0);

  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t sz = 4u * MiB;
  uint8_t *small_map = mmap(NULL, sz + 2u * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(small_map != MAP_FAILED);
  assert(kissat_apply_work_thp_policy(small_map + pg, sz, 4u * MiB) == 0);
  assert(mprotect(small_map + pg, sz, PROT_READ | PROT_WRITE) == 0);
  small_map[pg] = 1;
#if defined(__linux__)
  int nh_small = vma_has_nh_flag(small_map + pg);
  if (nh_small >= 0) assert(nh_small == 1);
#endif
  assert(munmap(small_map, sz + 2u * pg) == 0);

  size_t lsz = 16u * MiB;
  uint8_t *large_map = mmap(NULL, lsz + 2u * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(large_map != MAP_FAILED);
  assert(kissat_apply_work_thp_policy(large_map + pg, lsz, 16u * MiB) == 0);
  assert(mprotect(large_map + pg, lsz, PROT_READ | PROT_WRITE) == 0);
  large_map[pg] = 1;
#if defined(__linux__)
  int nh_large = vma_has_nh_flag(large_map + pg);
  if (nh_large >= 0) assert(nh_large == 0);
#endif
  assert(munmap(large_map, lsz + 2u * pg) == 0);
}

static void test_oom_detection(void) {
  size_t buf_sz = 4096u;
  uint8_t *buf = calloc(1u, buf_sz + 16u);
  assert(buf != NULL);

  /* Nonzero solve_ret never triggers OOM retry. */
  assert(kissat_work_failed_oom(buf, buf_sz, 10ULL) == 0);
  assert(kissat_work_failed_oom(buf, buf_sz, 20ULL) == 0);
  assert(kissat_work_failed_oom(NULL, buf_sz, 0ULL) == 0);
  assert(kissat_work_failed_oom(buf, 64u, 0ULL) == 0);

  /* Unaligned pointer + M6 header layout. */
  uint8_t *unaligned = buf + 3u;
  uintptr_t wp = (uintptr_t)unaligned;
  size_t pad = (wp & 7u) ? (size_t)(8u - (wp & 7u)) : 0u;
  uint8_t *m6 = unaligned + pad;
  uint8_t *hdr = m6 + KISSAT_M6_EXT_WORDS * 8u;
  wr_u64(m6, 0u, KISSAT_M6_HDR_MAGIC);

  /* 1. Malformed header / fuel=0: values=0, mv=0, nc=0, oom=0 -> no retry. */
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 0);

  /* 2a. Init-time OOM before M6 magic is written (kissat_init_state fails after parse_header):
   * m6_magic=0, values=0, mv>0 at hdr -> retry. */
  wr_u64(m6, 0u, 0ULL);
  wr_u64(hdr, 0u, 1000000ULL);
  wr_u64(hdr, 1u, 1ULL);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 1);

  /* 2b. Init-time OOM with M6 magic already present: values=0, mv>0 -> retry. */
  wr_u64(m6, 0u, KISSAT_M6_HDR_MAGIC);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 1);

  /* 3. Mid-search fuel exhaustion: values!=0, oom=0 -> no retry. */
  wr_u64(hdr, KISSAT_HDR_VALUES_WORD, 0x100000ULL);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 0);

  /* 4. Runtime OOM during parse/search: values!=0, oom=1 -> retry. */
  wr_u64(hdr, KISSAT_HDR_OOM_WORD, 1ULL);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 1);

  /* 5. PlainHdr layout (no M6 magic). */
  memset(buf, 0, buf_sz + 16u);
  wr_u64(m6, KISSAT_HDR_VALUES_WORD, 0x100000ULL);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 0);
  wr_u64(m6, KISSAT_HDR_OOM_WORD, 1ULL);
  assert(kissat_work_failed_oom(unaligned, buf_sz, 0ULL) == 1);

  free(buf);
}

int main(void) {
  test_pow2ceil();
  test_initial_work_bytes();
  test_next_work_bytes();
  test_thp_policy();
  test_oom_detection();
  puts("PASS: test_work_sizing");
  return 0;
}
