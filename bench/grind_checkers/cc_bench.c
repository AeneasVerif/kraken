/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Thin C99 benchmark driver linking against verified extracted C0 `cc_solve_bytes`.
 */
#include "Common/c_bench_common.h"

extern uint64_t cc_solve_bytes(const uint32_t *prob, uint64_t prob_len,
                               const uint32_t *cert, uint64_t cert_len,
                               uint32_t *work, uint64_t work_len);

static uint64_t cc_entry6(const uint8_t *prob, uint64_t plen,
                          const uint8_t *cert, uint64_t clen,
                          uint8_t *work, uint64_t wlen) {
  return cc_solve_bytes((const uint32_t *)(const void *)prob, plen,
                        (const uint32_t *)(const void *)cert, clen,
                        (uint32_t *)(void *)work, wlen);
}

int main(int argc, char **argv) {
  return cb_run_cli_4arg(argc, argv, cc_entry6, "cc_bench_c");
}
