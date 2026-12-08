/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Thin C99 benchmark driver linking against verified extracted C0 `lia_check_bytes`.
 */
#include "Common/c_bench_common.h"

extern uint64_t lia_check_bytes(uint64_t prob, uint64_t plen,
                                uint64_t cert, uint64_t clen,
                                uint64_t work, uint64_t wlen);

static uint64_t lia_entry6(const uint8_t *prob, uint64_t plen,
                           const uint8_t *cert, uint64_t clen,
                           uint8_t *work, uint64_t wlen) {
  return lia_check_bytes((uint64_t)(uintptr_t)prob, plen,
                         (uint64_t)(uintptr_t)cert, clen,
                         (uint64_t)(uintptr_t)work, wlen);
}

int main(int argc, char **argv) {
  const char *dir = argc > 1 ? argv[1] : "/tmp/cutsat_bench";
  return cb_run_manifest_dir(dir, lia_entry6, 50ULL);
}
