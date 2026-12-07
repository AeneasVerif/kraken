/*
 * Standalone C99 (-O3) benchmark driver for extracted `field_rat_eq_bytes`.
 *
 * Reads binary `.frat` payloads dumped by `FieldBench.lean`, places `[prob | work]`
 * in a 64-byte-aligned buffer matching `FastInterp` / `LeanQbeNative` ABI, verifies
 * `rc == 1`, and prints best-of-R `CLOCK_MONOTONIC` milliseconds per call.
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern uint64_t field_rat_eq_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                   uint64_t cert_ptr, uint64_t cert_len,
                                   uint64_t work_ptr, uint64_t work_len);

static double elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
         (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

static uint8_t *alloc_aligned64(size_t sz) {
  void *p = NULL;
  size_t cap = (sz == 0u) ? 64u : ((sz + 63u) & ~63u);
  if (posix_memalign(&p, 64u, cap) != 0 || !p) {
    fprintf(stderr, "ERROR: posix_memalign(%zu) failed\n", cap);
    exit(2);
  }
  memset(p, 0, cap);
  return (uint8_t *)p;
}

static uint8_t *read_bin_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open '%s'\n", path);
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  size_t n = (size_t)sz;
  uint8_t *buf = (uint8_t *)malloc(n == 0u ? 1u : n);
  if (!buf) exit(2);
  if (n > 0u && fread(buf, 1u, n, f) != n) exit(2);
  fclose(f);
  *out_len = n;
  return buf;
}

int main(int argc, char **argv) {
  uint64_t reps = 5ULL;
  uint64_t iters = 500ULL;
  size_t work_bytes = 65536u;
  int idx = 1;

  while (idx < argc && strncmp(argv[idx], "--", 2) == 0) {
    if (strcmp(argv[idx], "--reps") == 0 && idx + 1 < argc) {
      reps = (uint64_t)strtoull(argv[idx + 1], NULL, 10);
      idx += 2;
    } else if (strcmp(argv[idx], "--iters") == 0 && idx + 1 < argc) {
      iters = (uint64_t)strtoull(argv[idx + 1], NULL, 10);
      idx += 2;
    } else if (strcmp(argv[idx], "--work-bytes") == 0 && idx + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[idx + 1], NULL, 10);
      idx += 2;
    } else {
      fprintf(stderr, "ERROR: unknown option '%s'\n", argv[idx]);
      return 2;
    }
  }
  if (reps == 0ULL) reps = 1ULL;
  if (iters == 0ULL) iters = 1ULL;

  for (; idx < argc; idx++) {
    const char *spec = argv[idx];
    const char *colon = strchr(spec, ':');
    if (!colon) {
      fprintf(stderr, "ERROR: expected <label>:<path>, got '%s'\n", spec);
      return 2;
    }
    size_t lbl_len = (size_t)(colon - spec);
    char label[128];
    if (lbl_len >= sizeof(label)) lbl_len = sizeof(label) - 1u;
    memcpy(label, spec, lbl_len);
    label[lbl_len] = '\0';

    size_t prob_len = 0u;
    uint8_t *prob = read_bin_file(colon + 1, &prob_len);
    size_t aligned_prob = (prob_len + 63u) & ~63u;
    uint8_t *slab = alloc_aligned64(aligned_prob + work_bytes);
    if (prob_len > 0u) memcpy(slab, prob, prob_len);

    uint64_t p_prob = (uint64_t)(uintptr_t)slab;
    uint64_t p_cert = p_prob + (uint64_t)prob_len;
    uint64_t p_work = p_prob + (uint64_t)aligned_prob;

    uint64_t warm_rc = field_rat_eq_bytes(
        p_prob, (uint64_t)prob_len, p_cert, 0ULL, p_work, (uint64_t)work_bytes);
    if (warm_rc != 1ULL) {
      fprintf(stderr, "ERROR: %s warmup rc=%" PRIu64 " (expected 1)\n", label, warm_rc);
      return 1;
    }

    double best_ms = 1e30;
    volatile uint64_t sink = 0ULL;
    for (uint64_t r = 0ULL; r < reps; r++) {
      struct timespec t0, t1;
      uint64_t acc = 0ULL;
      clock_gettime(CLOCK_MONOTONIC, &t0);
      for (uint64_t it = 0ULL; it < iters; it++) {
        acc += field_rat_eq_bytes(
            p_prob, (uint64_t)prob_len, p_cert, 0ULL, p_work, (uint64_t)work_bytes);
      }
      clock_gettime(CLOCK_MONOTONIC, &t1);
      if (acc != iters) {
        fprintf(stderr, "ERROR: %s non-1 rc sum %" PRIu64 "/%" PRIu64 "\n",
                label, acc, iters);
        return 1;
      }
      sink += acc;
      double per_call_ms = elapsed_ms(t0, t1) / (double)iters;
      if (per_call_ms < best_ms) best_ms = per_call_ms;
    }
    (void)sink;
    printf("C_ROW\t%s\t%zu\t1\t%.6f\n", label, prob_len, best_ms);
    fflush(stdout);
    free(slab);
    free(prob);
  }
  return 0;
}
