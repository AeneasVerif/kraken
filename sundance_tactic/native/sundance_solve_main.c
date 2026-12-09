/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * `sundance-solve [out_cap [work_cap]]`: reads solver input bytes (CPC1 PROB or SMT-LIB2) from
 * stdin, runs `sundance_solve_smt2_bytes(in, in_len, out, out_cap, work, work_cap)` from the
 * C99 rendering of `sundanceSolverMod`, and writes the "SUND" bundle (64-byte header plus the
 * prob/cert/model payloads it references) to stdout. Untrusted: the caller re-checks.
 * Exit status: 0 = bundle written (any verdict), 2 = usage/IO error, 3 = out of memory.
 */
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "sundance_solver_decls.h"

static uint32_t rd32(const uint8_t *p, size_t o) {
  return (uint32_t)p[o] | ((uint32_t)p[o + 1] << 8) | ((uint32_t)p[o + 2] << 16) |
         ((uint32_t)p[o + 3] << 24);
}

/* Zero-filled, page-aligned buffer (matches the interpreter's zero-initialized scratch). */
static uint8_t *zalloc(size_t n) {
  void *m = mmap(NULL, n ? n : 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) {
    perror("sundance-solve: mmap");
    exit(3);
  }
  return (uint8_t *)m;
}

static size_t parse_size(const char *s, size_t dflt) {
  if (s == NULL) return dflt;
  char *end = NULL;
  unsigned long long v = strtoull(s, &end, 10);
  if (end == s || *end != '\0' || v == 0) {
    fprintf(stderr, "sundance-solve: bad size '%s'\n", s);
    exit(2);
  }
  return (size_t)v;
}

int main(int argc, char **argv) {
  if (argc > 3) {
    fprintf(stderr, "usage: sundance-solve [out_cap [work_cap]] < input > bundle\n");
    return 2;
  }
  size_t out_cap = parse_size(argc > 1 ? argv[1] : NULL, (size_t)1 << 20);
  size_t work_cap = parse_size(argc > 2 ? argv[2] : NULL, (size_t)1 << 24);

  size_t in_cap = 1 << 16, in_len = 0;
  uint8_t *in = (uint8_t *)malloc(in_cap);
  if (!in) return 3;
  for (;;) {
    if (in_len == in_cap) {
      in_cap *= 2;
      in = (uint8_t *)realloc(in, in_cap);
      if (!in) return 3;
    }
    size_t k = fread(in + in_len, 1, in_cap - in_len, stdin);
    in_len += k;
    if (k == 0) break;
  }
  if (ferror(stdin)) {
    perror("sundance-solve: read");
    return 2;
  }

  uint8_t *out = zalloc(out_cap);
  uint8_t *work = zalloc(work_cap);
  uint64_t rc = sundance_solve_smt2_bytes((uint64_t)(uintptr_t)in, (uint64_t)in_len,
                                          (uint64_t)(uintptr_t)out, (uint64_t)out_cap,
                                          (uint64_t)(uintptr_t)work, (uint64_t)work_cap);
  (void)rc;

  size_t end = 64;
  if (out_cap < end) end = out_cap;
  if (out_cap >= 64) {
    const size_t offs[3][2] = {{36, 40}, {44, 48}, {52, 56}};
    for (int i = 0; i < 3; i++) {
      size_t e = (size_t)rd32(out, offs[i][0]) + (size_t)rd32(out, offs[i][1]);
      if (e > end && e <= out_cap) end = e;
    }
  }
  if (fwrite(out, 1, end, stdout) != end || fflush(stdout) != 0) {
    perror("sundance-solve: write");
    return 2;
  }
  return 0;
}
