/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Standalone C99 (-O3) benchmark driver for extracted `field_rat_eq_bytes`.
 */
#include "../Common/c_bench_common.h"

extern uint64_t field_rat_eq_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                   uint64_t cert_ptr, uint64_t cert_len,
                                   uint64_t work_ptr, uint64_t work_len);

static uint64_t field_entry6(const uint8_t *prob, uint64_t plen,
                             const uint8_t *cert, uint64_t clen,
                             uint8_t *work, uint64_t wlen) {
  return field_rat_eq_bytes((uint64_t)(uintptr_t)prob, plen,
                            (uint64_t)(uintptr_t)cert, clen,
                            (uint64_t)(uintptr_t)work, wlen);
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
    uint8_t *prob = cb_read_file(colon + 1, &prob_len);
    size_t aligned_prob = (prob_len + 63u) & ~(size_t)63u;
    uint8_t *slab = cb_alloc_aligned64(aligned_prob + work_bytes);
    if (prob_len > 0u) memcpy(slab, prob, prob_len);

    uint64_t rc = 0ULL;
    double best_ms = cb_bench_best_ms(
        field_entry6, slab, prob_len, slab + prob_len, 0u,
        slab + aligned_prob, work_bytes, reps, iters, 0, &rc);
    free(slab);
    free(prob);
    if (rc != 1ULL) {
      fprintf(stderr, "ERROR: %s rc=%" PRIu64 " (expected 1)\n", label, rc);
      return 1;
    }
    printf("C_ROW\t%s\t%zu\t%" PRIu64 "\t%.6f\n", label, prob_len, rc, best_ms);
    fflush(stdout);
  }
  return 0;
}
