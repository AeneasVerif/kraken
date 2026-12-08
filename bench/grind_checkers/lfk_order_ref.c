/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Thin C99 benchmark driver linking against verified extracted C0
 * `lfk_check_bytes` and `order_check_unsat_bytes`.
 */
#include "Common/c_bench_common.h"

extern uint64_t lfk_check_bytes(uint64_t *prob, uint64_t prob_len,
                                uint64_t *cert, uint64_t cert_len,
                                uint64_t *work, uint64_t work_len);
extern uint64_t order_check_unsat_bytes(uint64_t *prob, uint64_t prob_len,
                                        uint64_t *aux, uint64_t aux_len,
                                        uint64_t *work, uint64_t work_len);

static uint64_t lfk_entry6(const uint8_t *prob, uint64_t plen,
                           const uint8_t *cert, uint64_t clen,
                           uint8_t *work, uint64_t wlen) {
  return lfk_check_bytes((uint64_t *)(uintptr_t)prob, plen,
                         (uint64_t *)(uintptr_t)cert, clen,
                         (uint64_t *)(void *)work, wlen);
}

static uint64_t ord_entry6(const uint8_t *prob, uint64_t plen,
                           const uint8_t *cert, uint64_t clen,
                           uint8_t *work, uint64_t wlen) {
  return order_check_unsat_bytes((uint64_t *)(uintptr_t)prob, plen,
                                 (uint64_t *)(uintptr_t)cert, clen,
                                 (uint64_t *)(void *)work, wlen);
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr,
            "usage: %s lfk <prob> <cert> <work_bytes> <iters> | ord <prob> <work_bytes> <iters>\n",
            argv[0]);
    return 1;
  }
  if (strcmp(argv[1], "lfk") == 0 && argc >= 6) {
    size_t plen = 0u, clen = 0u;
    uint8_t *prob = cb_read_file(argv[2], &plen);
    uint8_t *cert = cb_read_file(argv[3], &clen);
    size_t wlen = (size_t)strtoull(argv[4], NULL, 10);
    uint64_t iters = (uint64_t)strtoull(argv[5], NULL, 10);
    uint8_t *work = cb_alloc_aligned64(wlen);
    uint64_t rc = 0ULL;
    double best_ms = cb_bench_best_ms(lfk_entry6, prob, plen, cert, clen, work, wlen,
                                      5ULL, iters, 0, &rc);
    free(work);
    free(cert);
    free(prob);
    printf("rc=%" PRIu64 " best_ms=%.6f\n", rc, best_ms);
    return 0;
  }
  if (strcmp(argv[1], "ord") == 0 && argc >= 5) {
    size_t plen = 0u;
    uint8_t *prob = cb_read_file(argv[2], &plen);
    size_t wlen = (size_t)strtoull(argv[3], NULL, 10);
    uint64_t iters = (uint64_t)strtoull(argv[4], NULL, 10);
    uint8_t *work = cb_alloc_aligned64(wlen);
    uint64_t rc = 0ULL;
    double best_ms = cb_bench_best_ms(ord_entry6, prob, plen, NULL, 0u, work, wlen,
                                      5ULL, iters, 0, &rc);
    free(work);
    free(prob);
    printf("rc=%" PRIu64 " best_ms=%.6f\n", rc, best_ms);
    return 0;
  }
  return 1;
}
