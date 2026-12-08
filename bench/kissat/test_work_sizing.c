#define _DEFAULT_SOURCE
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
  assert(KISSAT_WORK_DEFAULT_MB == 512ULL);
  assert(KISSAT_WORK_CNF_SCALE == 64u);
  assert(kissat_initial_work_bytes(1024u, 0u) == 0u);

  /* Below 16 MiB floor (<= 256 KiB * 64) -> clamped up to 16 MiB. */
  size_t def_max = (size_t)KISSAT_WORK_DEFAULT_MB * MiB;
  assert(kissat_initial_work_bytes(0u, def_max) == 16u * MiB);
  assert(kissat_initial_work_bytes(741u, def_max) == 16u * MiB);
  assert(kissat_initial_work_bytes(8u * KiB, def_max) == 16u * MiB);
  assert(kissat_initial_work_bytes(64u * KiB, def_max) == 16u * MiB);
  assert(kissat_initial_work_bytes(128u * KiB, def_max) == 16u * MiB);
  assert(kissat_initial_work_bytes(256u * KiB, def_max) == 16u * MiB);

  /* Smooth power-of-2 steps above 256 KiB * 64 = 16 MiB all the way to max_work_bytes. */
  assert(kissat_initial_work_bytes(256u * KiB + 1u, def_max) == 32u * MiB);
  assert(kissat_initial_work_bytes(384u * KiB, def_max) == 32u * MiB);
  assert(kissat_initial_work_bytes(512u * KiB, def_max) == 32u * MiB);
  assert(kissat_initial_work_bytes(512u * KiB + 1u, def_max) == 64u * MiB);
  assert(kissat_initial_work_bytes(1u * MiB, def_max) == 64u * MiB);
  assert(kissat_initial_work_bytes(1u * MiB + 1u, def_max) == 128u * MiB);
  assert(kissat_initial_work_bytes(2u * MiB, def_max) == 128u * MiB);
  assert(kissat_initial_work_bytes(2u * MiB + 1u, def_max) == 256u * MiB);
  assert(kissat_initial_work_bytes(4u * MiB, def_max) == 256u * MiB);
  assert(kissat_initial_work_bytes(4u * MiB + 1u, def_max) == 512u * MiB);
  assert(kissat_initial_work_bytes(8u * MiB, def_max) == 512u * MiB);
  assert(kissat_initial_work_bytes(16u * MiB, def_max) == 512u * MiB);
  assert(kissat_initial_work_bytes(32u * MiB, def_max) == 512u * MiB);
  assert(kissat_initial_work_bytes((size_t)-1, def_max) == 512u * MiB);

  /* Higher --work-mb (e.g. 1024 / 2048 MiB) scales past 512 MiB without a 64 MiB ceiling. */
  assert(kissat_initial_work_bytes(8u * MiB + 1u, 2048u * MiB) == 1024u * MiB);
  assert(kissat_initial_work_bytes(15u * MiB, 2048u * MiB) == 1024u * MiB);
  assert(kissat_initial_work_bytes(16u * MiB + 1u, 2048u * MiB) == 2048u * MiB);
  assert(kissat_initial_work_bytes(32u * MiB, 2048u * MiB) == 2048u * MiB);
  assert(kissat_initial_work_bytes((size_t)-1, 64u * MiB) == 64u * MiB);

  /* Respect explicit max_work_bytes < 16 MiB (e.g. --work-mb 1) and intermediate caps. */
  assert(kissat_initial_work_bytes(100u, 1u * MiB) == 1u * MiB);
  assert(kissat_initial_work_bytes(100u, 4u * MiB) == 4u * MiB);
  assert(kissat_initial_work_bytes(12u * KiB, 8u * MiB) == 8u * MiB);
  assert(kissat_initial_work_bytes(12u * KiB, 16u * MiB) == 16u * MiB);
  assert(kissat_initial_work_bytes(512u * KiB, 16u * MiB) == 16u * MiB);
  assert(kissat_initial_work_bytes(12u * MiB, 64u * MiB) == 64u * MiB);
}

static void test_next_work_bytes(void) {
  assert(kissat_next_work_bytes(4u * MiB, 64u * MiB) == 16u * MiB);
  assert(kissat_next_work_bytes(16u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_next_work_bytes(64u * MiB, 64u * MiB) == 0u);
  assert(kissat_next_work_bytes(32u * MiB, 64u * MiB) == 64u * MiB);
  assert(kissat_next_work_bytes(64u * MiB, 512u * MiB) == 256u * MiB);
  assert(kissat_next_work_bytes(256u * MiB, 512u * MiB) == 512u * MiB);
  assert(kissat_next_work_bytes(512u * MiB, 512u * MiB) == 0u);
  assert(kissat_next_work_bytes(256u * MiB, 2048u * MiB) == 1024u * MiB);
  assert(kissat_next_work_bytes(1024u * MiB, 2048u * MiB) == 2048u * MiB);
  assert(kissat_next_work_bytes(1u * MiB, 1u * MiB) == 0u);
  assert(kissat_next_work_bytes(4u * MiB, 0u) == 0u);
  assert(kissat_next_work_bytes(0u, 32u * MiB) == 16u * MiB);
  assert(kissat_next_work_bytes(0u, 16u * MiB) == 16u * MiB);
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
  assert(kissat_should_disable_thp(16u * MiB) == 1);
  assert(kissat_should_disable_thp(32u * MiB) == 1);
  assert(kissat_should_disable_thp(64u * MiB - 1u) == 1);
  assert(kissat_should_disable_thp(64u * MiB) == 0);
  assert(kissat_should_disable_thp(128u * MiB) == 0);

  assert(kissat_apply_work_thp_policy(NULL, 16u * MiB, 16u * MiB) == 0);

  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t sz = 16u * MiB;
  uint8_t *small_map = mmap(NULL, sz + 2u * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(small_map != MAP_FAILED);
  assert(kissat_apply_work_thp_policy(small_map + pg, sz, 16u * MiB) == 0);
  assert(mprotect(small_map + pg, sz, PROT_READ | PROT_WRITE) == 0);
  small_map[pg] = 1;
#if defined(__linux__)
  int nh_small = vma_has_nh_flag(small_map + pg);
  if (nh_small >= 0) assert(nh_small == 1);
#endif
  assert(munmap(small_map, sz + 2u * pg) == 0);

  size_t lsz = 64u * MiB;
  uint8_t *large_map = mmap(NULL, lsz + 2u * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(large_map != MAP_FAILED);
  assert(kissat_apply_work_thp_policy(large_map + pg, lsz, 64u * MiB) == 0);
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

typedef enum {
  MOCK_OOM_INIT_M6 = 0,
  MOCK_OOM_RUNTIME_M6 = 1,
  MOCK_OOM_RUNTIME_PLAIN = 2
} mock_oom_mode_t;

typedef struct {
  size_t threshold_bytes;
  uint64_t ok_verdict;
  mock_oom_mode_t oom_mode;
  size_t attempts[8];
  int nh_flags[8];
  size_t n_attempts;
  size_t active_bytes;
  size_t peak_bytes;
} mock_solver_ctx_t;

static uint64_t mock_solve_bytes(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    uint8_t *work_ptr, uint64_t work_len, uint64_t fuel,
    mock_solver_ctx_t *ctx) {
  (void)cnf_ptr;
  (void)cnf_len;
  assert(work_ptr != NULL);
  assert(ctx->n_attempts < 8u);

  /* Touch workspace to materialize VMA page flags for /proc/self/smaps inspection. */
  work_ptr[0] = 0u;
#if defined(__linux__)
  ctx->nh_flags[ctx->n_attempts] = vma_has_nh_flag(work_ptr);
#else
  ctx->nh_flags[ctx->n_attempts] = -1;
#endif
  ctx->attempts[ctx->n_attempts] = (size_t)work_len;
  ctx->n_attempts++;

  if (fuel == 0ULL) {
    return 0ULL;
  }
  uintptr_t wp = (uintptr_t)work_ptr;
  size_t pad = (wp & 7u) ? (size_t)(8u - (wp & 7u)) : 0u;
  assert((size_t)work_len >= pad + (KISSAT_M6_EXT_WORDS + KISSAT_HDR_MIN_WORDS) * 8u);
  uint8_t *p = work_ptr + pad;
  uint8_t *m6_hdr = p + KISSAT_M6_EXT_WORDS * 8u;

  if ((size_t)work_len < ctx->threshold_bytes) {
    if (ctx->oom_mode == MOCK_OOM_INIT_M6) {
      wr_u64(m6_hdr, 0u, 30000ULL);
      wr_u64(m6_hdr, 1u, 1ULL);
    } else if (ctx->oom_mode == MOCK_OOM_RUNTIME_M6) {
      wr_u64(p, 0u, KISSAT_M6_HDR_MAGIC);
      wr_u64(m6_hdr, KISSAT_HDR_VALUES_WORD, (uint64_t)(uintptr_t)(m6_hdr + 1152u));
      wr_u64(m6_hdr, KISSAT_HDR_OOM_WORD, 1ULL);
    } else {
      wr_u64(p, KISSAT_HDR_VALUES_WORD, (uint64_t)(uintptr_t)(p + 768u));
      wr_u64(p, KISSAT_HDR_OOM_WORD, 1ULL);
    }
    return 0ULL;
  }

  if (ctx->oom_mode != MOCK_OOM_RUNTIME_PLAIN) {
    wr_u64(p, 0u, KISSAT_M6_HDR_MAGIC);
    wr_u64(m6_hdr, KISSAT_HDR_VALUES_WORD, (uint64_t)(uintptr_t)(m6_hdr + 1152u));
    wr_u64(m6_hdr, KISSAT_HDR_OOM_WORD, 0ULL);
  } else {
    wr_u64(p, KISSAT_HDR_VALUES_WORD, (uint64_t)(uintptr_t)(p + 768u));
    wr_u64(p, KISSAT_HDR_OOM_WORD, 0ULL);
  }
  return ctx->ok_verdict;
}

static uint64_t run_adaptive_retry_sim(
    size_t cnf_len, size_t max_work_bytes, uint64_t fuel, mock_solver_ctx_t *ctx) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t work_len = kissat_initial_work_bytes(cnf_len, max_work_bytes);
  uint64_t r = 0ULL;
  const uint8_t dummy_cnf = 0u;

  for (;;) {
    assert(work_len > 0u);
    assert(work_len <= max_work_bytes);
    size_t data = ((work_len + pg - 1u) / pg) * pg;
    size_t total = data + 2u * pg;
    uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED);
    assert(kissat_apply_work_thp_policy(base + pg, data, work_len) == 0);
    assert(mprotect(base + pg, data, PROT_READ | PROT_WRITE) == 0);
    uint8_t *work_ptr = base + pg + data - work_len;

    ctx->active_bytes += work_len;
    if (ctx->active_bytes > ctx->peak_bytes) ctx->peak_bytes = ctx->active_bytes;
    assert(ctx->active_bytes <= max_work_bytes);

    r = mock_solve_bytes(&dummy_cnf, (uint64_t)cnf_len, work_ptr, (uint64_t)work_len, fuel, ctx);
    int oom_retry = kissat_work_failed_oom(work_ptr, work_len, r);
    size_t next_len = oom_retry ? kissat_next_work_bytes(work_len, max_work_bytes) : 0u;

    assert(munmap(base, total) == 0);
    ctx->active_bytes -= work_len;

    if (!oom_retry || next_len == 0u) break;
    work_len = next_len;
  }
  assert(ctx->active_bytes == 0u);
  return r;
}

static void test_adaptive_retry_loop(void) {
  /* 1. Small CNF starts at 16 MiB with MADV_NOHUGEPAGE and 4x-grows to 64 MiB (no nh). */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 40u * MiB;
    ctx.ok_verdict = 20ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_M6;
    uint64_t got = run_adaptive_retry_sim(512u, 64u * MiB, 1000ULL, &ctx);
    assert(got == 20ULL);
    assert(ctx.n_attempts == 2u);
    assert(ctx.attempts[0] == 16u * MiB);
    assert(ctx.attempts[1] == 64u * MiB);
    assert(ctx.peak_bytes == 64u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 1);
    if (ctx.nh_flags[1] >= 0) assert(ctx.nh_flags[1] == 0);
#endif
  }

  /* 2. Init-time OOM retries 16 MiB -> 64 MiB -> 256 MiB and matches direct verdict. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 128u * MiB;
    ctx.ok_verdict = 10ULL;
    ctx.oom_mode = MOCK_OOM_INIT_M6;
    uint64_t got = run_adaptive_retry_sim(1024u, 256u * MiB, 1000ULL, &ctx);
    assert(got == 10ULL);
    assert(ctx.n_attempts == 3u);
    assert(ctx.attempts[0] == 16u * MiB);
    assert(ctx.attempts[1] == 64u * MiB);
    assert(ctx.attempts[2] == 256u * MiB);
    assert(ctx.peak_bytes == 256u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 1);
    if (ctx.nh_flags[1] >= 0) assert(ctx.nh_flags[1] == 0);
    if (ctx.nh_flags[2] >= 0) assert(ctx.nh_flags[2] == 0);
#endif
  }

  /* 3. PlainHdr runtime OOM retries cleanly to 64 MiB and succeeds. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 40u * MiB;
    ctx.ok_verdict = 10ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_PLAIN;
    uint64_t got = run_adaptive_retry_sim(256u, 64u * MiB, 1000ULL, &ctx);
    assert(got == 10ULL);
    assert(ctx.n_attempts == 2u);
    assert(ctx.attempts[0] == 16u * MiB);
    assert(ctx.attempts[1] == 64u * MiB);
  }

  /* 4. Strict --work-mb 32 cap: 16 MiB -> 32 MiB (both <64 MiB -> nh=1), never exceeds 32 MiB. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 48u * MiB;
    ctx.ok_verdict = 20ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_M6;
    uint64_t got = run_adaptive_retry_sim(512u, 32u * MiB, 1000ULL, &ctx);
    assert(got == 0ULL);
    assert(ctx.n_attempts == 2u);
    assert(ctx.attempts[0] == 16u * MiB);
    assert(ctx.attempts[1] == 32u * MiB);
    assert(ctx.peak_bytes == 32u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 1);
    if (ctx.nh_flags[1] >= 0) assert(ctx.nh_flags[1] == 1);
#endif
  }

  /* 5. Strict --work-mb 1 cap: starts at 1 MiB (nh=1), stops at 1 MiB without retry. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 2u * MiB;
    ctx.ok_verdict = 10ULL;
    ctx.oom_mode = MOCK_OOM_INIT_M6;
    uint64_t got = run_adaptive_retry_sim(512u, 1u * MiB, 1000ULL, &ctx);
    assert(got == 0ULL);
    assert(ctx.n_attempts == 1u);
    assert(ctx.attempts[0] == 1u * MiB);
    assert(ctx.peak_bytes == 1u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 1);
#endif
  }

  /* 6. 1 MiB CNF starts at 64 MiB (K=64) and 4x-grows to 256 MiB on OOM. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 128u * MiB;
    ctx.ok_verdict = 20ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_M6;
    uint64_t got = run_adaptive_retry_sim(1u * MiB, 512u * MiB, 1000ULL, &ctx);
    assert(got == 20ULL);
    assert(ctx.n_attempts == 2u);
    assert(ctx.attempts[0] == 64u * MiB);
    assert(ctx.attempts[1] == 256u * MiB);
    assert(ctx.peak_bytes == 256u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 0);
    if (ctx.nh_flags[1] >= 0) assert(ctx.nh_flags[1] == 0);
#endif
  }

  /* 6b. Large 12 MiB CNF starts directly at 512 MiB (no 64 MiB starvation ceiling). */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 512u * MiB;
    ctx.ok_verdict = 20ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_M6;
    uint64_t got = run_adaptive_retry_sim(12u * MiB, 512u * MiB, 1000ULL, &ctx);
    assert(got == 20ULL);
    assert(ctx.n_attempts == 1u);
    assert(ctx.attempts[0] == 512u * MiB);
    assert(ctx.peak_bytes == 512u * MiB);
#if defined(__linux__)
    if (ctx.nh_flags[0] >= 0) assert(ctx.nh_flags[0] == 0);
#endif
  }

  /* 7. Non-OOM UNKNOWN (fuel=0) must NOT retry. */
  {
    mock_solver_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.threshold_bytes = 1u * MiB;
    ctx.ok_verdict = 10ULL;
    ctx.oom_mode = MOCK_OOM_RUNTIME_M6;
    uint64_t got = run_adaptive_retry_sim(512u, 64u * MiB, 0ULL, &ctx);
    assert(got == 0ULL);
    assert(ctx.n_attempts == 1u);
    assert(ctx.attempts[0] == 16u * MiB);
  }
}

int main(void) {
  test_pow2ceil();
  test_initial_work_bytes();
  test_next_work_bytes();
  test_thp_policy();
  test_oom_detection();
  test_adaptive_retry_loop();
  puts("PASS: test_work_sizing");
  return 0;
}
