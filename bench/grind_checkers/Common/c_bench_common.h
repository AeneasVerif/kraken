/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Shared C99 benchmark harness for extracted verified C0 `grind` checkers:
 * - 64-byte aligned buffer allocation & binary file I/O
 * - `CLOCK_MONOTONIC` nanosecond timing & best-of-R runner
 * - Standard 4-arg single-case CLI (`ac_bench.c`, `cc_bench.c`)
 * - Standard `manifest.txt` directory CLI (`cutsat_clang_driver.c`)
 */
#ifndef LEANQBE_C_BENCH_COMMON_H
#define LEANQBE_C_BENCH_COMMON_H

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__GNUC__) || defined(__clang__)
#define CB_NOINLINE __attribute__((noinline))
#else
#define CB_NOINLINE
#endif

typedef uint64_t (*cb_entry6_fn)(const uint8_t *prob, uint64_t plen,
                                 const uint8_t *cert, uint64_t clen,
                                 uint8_t *work, uint64_t wlen);

static inline uint64_t cb_mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline double cb_elapsed_ms(uint64_t t0, uint64_t t1) {
  return (double)(t1 - t0) / 1e6;
}

static inline uint8_t *cb_alloc_aligned64(size_t sz) {
  void *p = NULL;
  size_t cap = (sz < 64u) ? 64u : ((sz + 63u) & ~(size_t)63u);
  if (posix_memalign(&p, 64u, cap) != 0 || !p) {
    fprintf(stderr, "ERROR: posix_memalign(%zu) failed\n", cap);
    exit(2);
  }
  memset(p, 0, cap);
  return (uint8_t *)p;
}

static inline uint8_t *cb_read_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    perror(path);
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) {
    perror("fseek");
    exit(2);
  }
  long sz = ftell(f);
  if (sz < 0) {
    perror("ftell");
    exit(2);
  }
  rewind(f);
  size_t n = (size_t)sz;
  uint8_t *buf = cb_alloc_aligned64(n);
  if (n > 0u && fread(buf, 1u, n, f) != n) {
    perror("fread");
    exit(2);
  }
  fclose(f);
  *out_len = n;
  return buf;
}

static inline double cb_bench_best_ms(cb_entry6_fn fn,
                                      const uint8_t *prob, size_t plen,
                                      const uint8_t *cert, size_t clen,
                                      uint8_t *work, size_t wlen,
                                      uint64_t reps, uint64_t iters,
                                      int zero_each_iter,
                                      uint64_t *out_rc) {
  if (reps == 0ULL) reps = 1ULL;
  if (iters == 0ULL) iters = 1ULL;
  volatile uint64_t sink = 0ULL;
  uint64_t last_rc = fn(prob, (uint64_t)plen, cert, (uint64_t)clen, work, (uint64_t)wlen);
  double best_ms = 1e30;
  for (uint64_t r = 0ULL; r < reps; r++) {
    uint64_t t0 = cb_mono_ns();
    uint64_t acc = 0ULL;
    for (uint64_t it = 0ULL; it < iters; it++) {
      if (zero_each_iter && wlen > 0u) {
        memset(work, 0, wlen);
      }
      uint64_t rc = fn(prob, (uint64_t)plen, cert, (uint64_t)clen, work, (uint64_t)wlen);
      last_rc = rc;
      acc += rc;
    }
    uint64_t t1 = cb_mono_ns();
    sink ^= acc;
    double ms = cb_elapsed_ms(t0, t1) / (double)iters;
    if (ms < best_ms) best_ms = ms;
  }
  (void)sink;
  if (out_rc) *out_rc = last_rc;
  return best_ms;
}

static inline int cb_run_cli_4arg(int argc, char **argv, cb_entry6_fn fn, const char *tag) {
  if (argc != 5) {
    fprintf(stderr, "Usage: %s <prob.bin> <cert.bin> <work_len> <inner_iters>\n", argv[0]);
    return 2;
  }
  size_t plen = 0u, clen = 0u;
  uint8_t *prob = cb_read_file(argv[1], &plen);
  uint8_t *cert = cb_read_file(argv[2], &clen);
  size_t wlen = (size_t)strtoull(argv[3], NULL, 10);
  uint64_t iters = (uint64_t)strtoull(argv[4], NULL, 10);
  uint8_t *work = cb_alloc_aligned64(wlen);
  uint64_t rc = 0ULL;
  double best_ms = cb_bench_best_ms(fn, prob, plen, cert, clen, work, wlen, 5ULL, iters, 1, &rc);
  free(work);
  free(cert);
  free(prob);
  if (rc != 1ULL) {
    fprintf(stderr, "%s: unexpected rc=%" PRIu64 "\n", tag, rc);
    return 1;
  }
  printf("%.6f\n", best_ms);
  return 0;
}

static inline int cb_run_manifest_dir(const char *dir, cb_entry6_fn fn, uint64_t reps) {
  char mpath[512];
  snprintf(mpath, sizeof(mpath), "%s/manifest.txt", dir);
  FILE *mf = fopen(mpath, "r");
  if (!mf) {
    fprintf(stderr, "cannot open %s\n", mpath);
    return 2;
  }
  printf("CASE\tCLANG_MS\n");
  char name[128];
  size_t work_bytes = 0u;
  while (fscanf(mf, "%127s %zu", name, &work_bytes) == 2) {
    char ppath[512], cpath[512];
    snprintf(ppath, sizeof(ppath), "%s/%s.prob", dir, name);
    snprintf(cpath, sizeof(cpath), "%s/%s.cert", dir, name);
    size_t plen = 0u, clen = 0u;
    uint8_t *prob = cb_read_file(ppath, &plen);
    uint8_t *cert = cb_read_file(cpath, &clen);
    uint8_t *work = cb_alloc_aligned64(work_bytes);
    uint64_t rc = 0ULL;
    double best_ms =
        cb_bench_best_ms(fn, prob, plen, cert, clen, work, work_bytes, reps, 1ULL, 1, &rc);
    free(work);
    free(cert);
    free(prob);
    if (rc != 1ULL) {
      fprintf(stderr, "clang -O3 rejected %s: rc=%" PRIu64 "\n", name, rc);
      fclose(mf);
      return 3;
    }
    printf("%s\t%.6f\n", name, best_ms);
  }
  fclose(mf);
  return 0;
}

#endif /* LEANQBE_C_BENCH_COMMON_H */
