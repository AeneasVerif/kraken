/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * `sundance-solve [--serve] [out_cap [work_cap]]`: reads solver input bytes (CPC1 PROB or
 * SMT-LIB2) from stdin, runs `sundance_solve_smt2_bytes(in, in_len, out, out_cap, work, work_cap)`
 * from the C99 rendering of `sundanceSolverMod`, and writes the "SUND" bundle (64-byte header
 * plus the prob/cert/model payloads it references) to stdout. In `--serve` mode, loops over
 * length-prefixed requests (`u32 in_len` + payload -> `u32 out_len` + bundle) until clean EOF.
 * Untrusted: the caller re-checks.
 * Exit status: 0 = done, 2 = usage/IO error, 3 = out of memory.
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

static void wr32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xffu);
  p[1] = (uint8_t)((v >> 8) & 0xffu);
  p[2] = (uint8_t)((v >> 16) & 0xffu);
  p[3] = (uint8_t)((v >> 24) & 0xffu);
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

/* Reset anonymous buffer back to zero-filled state between `--serve` requests. */
static void reset_buf(uint8_t *buf, size_t cap) {
  if (cap == 0) return;
#ifdef __linux__
  if (madvise(buf, cap, MADV_DONTNEED) == 0) return;
#endif
  memset(buf, 0, cap);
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

static int ensure_cap(uint8_t **buf, size_t *cap, size_t need) {
  if (need <= *cap) return 0;
  size_t new_cap = *cap ? *cap : (1 << 16);
  while (new_cap < need) {
    if (new_cap > SIZE_MAX / 2) {
      new_cap = need;
      break;
    }
    new_cap *= 2;
  }
  uint8_t *nb = (uint8_t *)realloc(*buf, new_cap);
  if (!nb) return -1;
  *buf = nb;
  *cap = new_cap;
  return 0;
}

/* Returns 0 on exact read of `n` bytes, 1 on clean EOF at byte 0 (`eof_ok != 0`), -1 on error. */
static int read_exact(FILE *f, uint8_t *buf, size_t n, int eof_ok) {
  size_t off = 0;
  while (off < n) {
    size_t k = fread(buf + off, 1, n - off, f);
    if (k == 0) {
      if (eof_ok && off == 0 && feof(f) && !ferror(f)) return 1;
      return -1;
    }
    off += k;
  }
  return 0;
}

static int write_exact(FILE *f, const uint8_t *buf, size_t n) {
  size_t off = 0;
  while (off < n) {
    size_t k = fwrite(buf + off, 1, n - off, f);
    if (k == 0) return -1;
    off += k;
  }
  return 0;
}

static size_t solve_once(const uint8_t *in, size_t in_len, uint8_t *out, size_t out_cap,
                         uint8_t *work, size_t work_cap) {
  uint64_t rc = sundance_solve_smt2_bytes((uint64_t)(uintptr_t)in, (uint64_t)in_len,
                                          (uint64_t)(uintptr_t)out, (uint64_t)out_cap,
                                          (uint64_t)(uintptr_t)work, (uint64_t)work_cap);
  (void)rc;
  size_t end = 64;
  if (out_cap < end) end = out_cap;
  if (out_cap >= 64) {
    const size_t offs[3][2] = {{36, 40}, {44, 48}, {52, 56}};
    for (int i = 0; i < 3; i++) {
      uint64_t e = (uint64_t)rd32(out, offs[i][0]) + (uint64_t)rd32(out, offs[i][1]);
      if (e > end && e <= out_cap) end = (size_t)e;
    }
  }
  return end;
}

static int serve_loop(uint8_t *out, size_t out_cap, uint8_t *work, size_t work_cap,
                      uint8_t **in_p, size_t *in_cap_p) {
  for (;;) {
    uint8_t hdr[4];
    int rr = read_exact(stdin, hdr, 4, 1);
    if (rr > 0) return 0;
    if (rr < 0) {
      if (ferror(stdin)) perror("sundance-solve: read");
      else fprintf(stderr, "sundance-solve: truncated request header\n");
      return 2;
    }
    uint32_t in_len = rd32(hdr, 0);
    if (ensure_cap(in_p, in_cap_p, (size_t)in_len) != 0) return 3;
    if (in_len > 0 && read_exact(stdin, *in_p, (size_t)in_len, 0) != 0) {
      if (ferror(stdin)) perror("sundance-solve: read");
      else fprintf(stderr, "sundance-solve: truncated request body\n");
      return 2;
    }
    size_t end = solve_once(*in_p, (size_t)in_len, out, out_cap, work, work_cap);
    if (end > UINT32_MAX) {
      fprintf(stderr, "sundance-solve: response too large (%zu B)\n", end);
      return 2;
    }
    wr32(hdr, (uint32_t)end);
    if (write_exact(stdout, hdr, 4) != 0 || write_exact(stdout, out, end) != 0 ||
        fflush(stdout) != 0) {
      perror("sundance-solve: write");
      return 2;
    }
    reset_buf(out, out_cap);
    reset_buf(work, work_cap);
  }
}

int main(int argc, char **argv) {
  int serve = 0;
  const char *pos[2] = {NULL, NULL};
  int npos = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--serve") == 0) {
      serve = 1;
    } else if (argv[i][0] == '-' || npos >= 2) {
      fprintf(stderr, "usage: sundance-solve [--serve] [out_cap [work_cap]]\n");
      return 2;
    } else {
      pos[npos++] = argv[i];
    }
  }
  size_t out_cap = parse_size(pos[0], (size_t)1 << 20);
  size_t work_cap = parse_size(pos[1], (size_t)1 << 24);

  size_t in_cap = 1 << 16, in_len = 0;
  uint8_t *in = (uint8_t *)malloc(in_cap);
  if (!in) return 3;
  uint8_t *out = zalloc(out_cap);
  uint8_t *work = zalloc(work_cap);

  if (serve) {
    return serve_loop(out, out_cap, work, work_cap, &in, &in_cap);
  }

  for (;;) {
    if (in_len == in_cap && ensure_cap(&in, &in_cap, in_cap + 1) != 0) return 3;
    size_t k = fread(in + in_len, 1, in_cap - in_len, stdin);
    in_len += k;
    if (k == 0) break;
  }
  if (ferror(stdin)) {
    perror("sundance-solve: read");
    return 2;
  }
  size_t end = solve_once(in, in_len, out, out_cap, work, work_cap);
  if (write_exact(stdout, out, end) != 0 || fflush(stdout) != 0) {
    perror("sundance-solve: write");
    return 2;
  }
  return 0;
}
