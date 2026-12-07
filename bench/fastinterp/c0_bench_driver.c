/*
 * Unified C99 benchmark timing driver for non-Kissat C0/QBE suites:
 *   -DBENCH_COLLATZ [-DCOLLATZ_IN_C]
 *   -DBENCH_LRAT
 *   -DBENCH_UF      [-DUF_IN_C]
 *   -DBENCH_BIGNUM
 *   -DBENCH_ARISCA
 *   -DBENCH_BV
 *   -DBENCH_CEC
 *
 * Uses a 64-byte-aligned contiguous `[bs1 | bs2 | work]` buffer so `(po + 63) & ~63`
 * padding matches base-0 `FastInterp` (`initMemRawFast`) byte-for-byte, and reports
 * best-of-R (`--reps R`) `CLOCK_MONOTONIC` milliseconds alongside exact `rc` / `chk`.
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
         (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

#if !defined(BENCH_COLLATZ)
static uint8_t *alloc_aligned64(size_t sz) {
  void *p = NULL;
  size_t cap = (sz == 0) ? 64u : ((sz + 63u) & ~63u);
  if (posix_memalign(&p, 64u, cap) != 0 || !p) {
    fprintf(stderr, "ERROR: posix_memalign(%zu) failed\n", cap);
    exit(2);
  }
  memset(p, 0, cap);
  return (uint8_t *)p;
}
#endif

#if defined(BENCH_LRAT) || defined(BENCH_ARISCA) || defined(BENCH_BV) || defined(BENCH_CEC)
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
  uint8_t *buf = (uint8_t *)malloc(n == 0 ? 1u : n);
  if (!buf) exit(2);
  if (n > 0 && fread(buf, 1, n, f) != n) exit(2);
  fclose(f);
  *out_len = n;
  return buf;
}
#endif

#if defined(BENCH_BIGNUM) || defined(BENCH_ARISCA) || defined(BENCH_BV) || defined(BENCH_CEC)
static uint8_t *pack_fi_input1(uint64_t w0, uint64_t w1, const uint8_t *pay, size_t pay_len,
                               size_t *out_len) {
  size_t n = 16u + pay_len;
  uint8_t *b = (uint8_t *)malloc(n);
  if (!b) exit(2);
  memcpy(b + 0, &w0, 8);
  memcpy(b + 8, &w1, 8);
  if (pay_len > 0) memcpy(b + 16, pay, pay_len);
  *out_len = n;
  return b;
}

typedef uint64_t (*fi6_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static uint64_t run_fi6_best_of(
    fi6_fn_t fn, const uint8_t *bs1, size_t len1, const uint8_t *bs2, size_t len2,
    size_t work_bytes, uint64_t iters, uint64_t reps, uint8_t **final_slab_out, double *best_ms) {
  size_t total = len1 + len2 + work_bytes;
  uint8_t *slab = alloc_aligned64(total);
  uint64_t rc_ref = 0ULL;
  int have_ref = 0;
  double best = 1e30;
  if (iters == 0ULL) iters = 1ULL;
  if (reps == 0ULL) reps = 1ULL;

  for (uint64_t r = 0ULL; r < reps; r++) {
    if (len1 > 0) memcpy(slab, bs1, len1);
    if (len2 > 0) memcpy(slab + len1, bs2, len2);
    if (work_bytes > 0) memset(slab + len1 + len2, 0, work_bytes);
    uint64_t p1 = (uint64_t)(uintptr_t)slab;
    uint64_t p2 = p1 + (uint64_t)len1;
    uint64_t po = p2 + (uint64_t)len2;
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t i = 0ULL; i < iters; i++) {
      rc = fn(p1, (uint64_t)len1, p2, (uint64_t)len2, po, (uint64_t)work_bytes);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (!have_ref) {
      rc_ref = rc;
      have_ref = 1;
    } else if (rc != rc_ref) {
      fprintf(stderr, "ERROR: non-deterministic rc (got %" PRIu64 ", expected %" PRIu64 ")\n",
              rc, rc_ref);
      exit(1);
    }
    double ms = elapsed_ms(t0, t1);
    if (ms < best) best = ms;
  }
  *best_ms = best;
  if (final_slab_out) {
    *final_slab_out = slab;
  } else {
    free(slab);
  }
  return rc_ref;
}
#endif

/* ========================================================================= */
#if defined(BENCH_COLLATZ)

#ifdef COLLATZ_IN_C
static inline uint64_t collatz_check_inl(uint64_t x, uint64_t f) {
  for (;;) {
    if (x == 1ULL) return 1ULL;
    if (x == 0ULL) return 0ULL;
    if (f == 0ULL) return 0ULL;
    f -= 1ULL;
    if (x & 1ULL) {
      if (x > 6148914691236517204ULL) return 0ULL;
      x = x * 3ULL + 1ULL;
    } else {
      x >>= 1ULL;
    }
  }
}

__attribute__((noinline))
uint64_t collatz_check(uint64_t x, uint64_t f) {
  return collatz_check_inl(x, f);
}

__attribute__((noinline))
uint64_t collatz_sweep(uint64_t limit, uint64_t fuel) {
  for (uint64_t k = limit; k != 0ULL; k--) {
    if (collatz_check_inl(k, fuel) == 0ULL) return 0ULL;
  }
  return 1ULL;
}
#else
extern uint64_t collatz_check(uint64_t x, uint64_t f);
extern uint64_t collatz_sweep(uint64_t limit, uint64_t fuel);
#endif

int main(int argc, char **argv) {
  uint64_t reps = 1ULL;
  int sweep = 0;
  int argi = 1;
  while (argi < argc && argv[argi][0] == '-') {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--sweep") == 0) {
      sweep = 1;
      argi++;
    } else {
      fprintf(stderr, "ERROR: unknown flag '%s'\n", argv[argi]);
      return 2;
    }
  }
  if (argc - argi != 3) {
    fprintf(stderr, "usage: %s [--reps R] [--sweep] <n> <fuel> <iters>\n", argv[0]);
    return 2;
  }
  uint64_t n = strtoull(argv[argi], NULL, 10);
  uint64_t fuel = strtoull(argv[argi + 1], NULL, 10);
  uint64_t iters = strtoull(argv[argi + 2], NULL, 10);
  if (iters == 0ULL) iters = 1ULL;
  if (reps == 0ULL) reps = 1ULL;

  volatile uint64_t vn = n, vfuel = fuel;
  uint64_t rc_ref = 0ULL;
  int have_ref = 0;
  double best = 1e30;
  for (uint64_t r = 0ULL; r < reps; r++) {
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (sweep) {
      for (uint64_t i = 0ULL; i < iters; i++) rc = collatz_sweep(vn, vfuel);
    } else {
      for (uint64_t i = 0ULL; i < iters; i++) rc = collatz_check(vn, vfuel);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (!have_ref) {
      rc_ref = rc;
      have_ref = 1;
    } else if (rc != rc_ref) {
      return 1;
    }
    double ms = elapsed_ms(t0, t1);
    if (ms < best) best = ms;
  }
  printf("rc=%" PRIu64 " ms=%.3f\n", rc_ref, best);
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_LRAT)

extern uint64_t lrat_check_bytes(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    const uint8_t *prf_ptr, uint64_t prf_len,
    uint8_t *work_ptr, uint64_t work_len);

static const uint8_t NV_DIMACS_BYTES[] =
    "p cnf 1 2\n1 0\n-1 0\n";
static const uint8_t NV_LRAT_ACCEPT_BYTES[] = {
  'a', 6, 2, 0, 2, 0,
  'd', 2, 0,
  'a', 8, 0, 6, 4, 0
};

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_nv = 0;
  const char *cnf_path = NULL, *lrat_path = NULL;
  int argi = 1;
  while (argi < argc) {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--work-bytes") == 0 && argi + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--cnf") == 0 && argi + 1 < argc) {
      cnf_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--lrat") == 0 && argi + 1 < argc) {
      lrat_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--builtin-nv") == 0) {
      builtin_nv = 1;
      argi++;
    } else {
      fprintf(stderr, "ERROR: lrat driver: unexpected arg '%s'\n", argv[argi]);
      return 2;
    }
  }
  size_t cnf_len = 0u, prf_len = 0u;
  uint8_t *cnf = NULL, *prf = NULL;
  if (builtin_nv) {
    cnf_len = sizeof(NV_DIMACS_BYTES) - 1u;
    prf_len = sizeof(NV_LRAT_ACCEPT_BYTES);
    cnf = (uint8_t *)malloc(cnf_len);
    prf = (uint8_t *)malloc(prf_len);
    memcpy(cnf, NV_DIMACS_BYTES, cnf_len);
    memcpy(prf, NV_LRAT_ACCEPT_BYTES, prf_len);
    if (work_bytes == 0u) work_bytes = 512u;
  } else if (cnf_path && lrat_path) {
    cnf = read_bin_file(cnf_path, &cnf_len);
    prf = read_bin_file(lrat_path, &prf_len);
    if (work_bytes == 0u) {
      size_t s = 64u * (cnf_len + prf_len);
      work_bytes = (s < 65536u) ? 65536u : s;
    }
  } else {
    fprintf(stderr, "ERROR: lrat driver requires --builtin-nv or --cnf + --lrat\n");
    return 2;
  }

  uint8_t *slab = alloc_aligned64(cnf_len + prf_len + work_bytes);
  uint64_t rc_ref = 0ULL;
  int have_ref = 0;
  double best = 1e30;
  if (iters == 0ULL) iters = 1ULL;
  if (reps == 0ULL) reps = 1ULL;
  for (uint64_t r = 0ULL; r < reps; r++) {
    memcpy(slab, cnf, cnf_len);
    memcpy(slab + cnf_len, prf, prf_len);
    memset(slab + cnf_len + prf_len, 0, work_bytes);
    const uint8_t *cp = slab;
    const uint8_t *pp = slab + cnf_len;
    uint8_t *wp = slab + cnf_len + prf_len;
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t i = 0ULL; i < iters; i++) {
      rc = lrat_check_bytes(cp, (uint64_t)cnf_len, pp, (uint64_t)prf_len, wp, (uint64_t)work_bytes);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (!have_ref) {
      rc_ref = rc;
      have_ref = 1;
    } else if (rc != rc_ref) {
      return 1;
    }
    double ms = elapsed_ms(t0, t1);
    if (ms < best) best = ms;
  }
  printf("rc=%" PRIu64 " ms=%.3f\n", rc_ref, best);
  free(slab);
  free(cnf);
  free(prf);
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_UF)

#ifdef UF_IN_C
__attribute__((noinline))
uint64_t find(uint64_t *p, uint64_t x) {
  for (;;) {
    uint64_t px = p[x];
    if (px == x) return x;
    uint64_t gp = p[px];
    p[x] = gp;
    x = gp;
  }
}

__attribute__((noinline))
void uf_union_c(uint64_t *p, uint64_t x, uint64_t y) {
  uint64_t rx = find(p, x);
  uint64_t ry = find(p, y);
  if (rx != ry) p[rx] = ry;
}

__attribute__((noinline))
void unionInline(uint64_t *p, uint64_t x, uint64_t y) {
  for (;;) {
    uint64_t px = p[x];
    if (px == x) break;
    uint64_t gp = p[px];
    p[x] = gp;
    x = gp;
  }
  for (;;) {
    uint64_t py = p[y];
    if (py == y) break;
    uint64_t gp = p[py];
    p[y] = gp;
    y = gp;
  }
  if (x != y) p[x] = y;
}
static inline uint64_t uf_splitmix64(uint64_t *state) {
  uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

__attribute__((noinline))
uint64_t uf_bench_run(uint64_t *p, uint64_t n, uint64_t rounds, uint64_t use_inline) {
  if (n == 0ULL || (n & (n - 1ULL)) != 0ULL) return 0ULL;
  uint64_t mask = n - 1ULL;
  uint64_t seed = 0x123456789abcdef0ULL;
  uint64_t checksum = 0ULL;
  for (uint64_t r = 0ULL; r < rounds; r++) {
    for (uint64_t i = 0ULL; i < n; i++) p[i] = i;
    uint64_t pairs = n >> 1;
    for (uint64_t k = 0ULL; k < pairs; k++) {
      uint64_t a = uf_splitmix64(&seed) & mask;
      uint64_t b = uf_splitmix64(&seed) & mask;
      if (use_inline != 0ULL) unionInline(p, a, b);
      else uf_union_c(p, a, b);
    }
    uint64_t queries = n << 1;
    for (uint64_t q = 0ULL; q < queries; q++) {
      uint64_t x = uf_splitmix64(&seed) & mask;
      checksum = (checksum * 1315423911ULL) ^ find(p, x);
    }
  }
  return checksum;
}
#else
extern uint64_t uf_bench_run(uint64_t *p, uint64_t n, uint64_t rounds, uint64_t use_inline);
#endif

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  int argi = 1;
  while (argi < argc && argv[argi][0] == '-') {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else {
      fprintf(stderr, "ERROR: uf driver: unknown flag '%s'\n", argv[argi]);
      return 2;
    }
  }
  if (argc - argi != 3) {
    fprintf(stderr, "usage: %s [--reps R] [--iters K] <call|inline> <n> <rounds>\n", argv[0]);
    return 2;
  }
  int use_inline = (strcmp(argv[argi], "inline") == 0);
  uint64_t n = strtoull(argv[argi + 1], NULL, 10);
  uint64_t rounds = strtoull(argv[argi + 2], NULL, 10);
  uint64_t *p = (uint64_t *)(void *)alloc_aligned64((size_t)(n * sizeof(uint64_t)));
  if (iters == 0ULL) iters = 1ULL;
  if (reps == 0ULL) reps = 1ULL;

  uint64_t rc_ref = 0ULL;
  int have_ref = 0;
  double best = 1e30;
  for (uint64_t r = 0ULL; r < reps; r++) {
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t i = 0ULL; i < iters; i++) {
      rc = uf_bench_run(p, n, rounds, (uint64_t)use_inline);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (!have_ref) {
      rc_ref = rc;
      have_ref = 1;
    } else if (rc != rc_ref) {
      return 1;
    }
    double ms = elapsed_ms(t0, t1);
    if (ms < best) best = ms;
  }
  printf("rc=%" PRIu64 " chk=0x%016" PRIx64 " ms=%.3f\n", rc_ref, rc_ref, best);
  free(p);
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_BIGNUM)

extern uint64_t bignum_fi(
    uint64_t p1, uint64_t len1, uint64_t p2, uint64_t len2, uint64_t po, uint64_t n);

static uint8_t *mk_det_limbs_le(size_t n, uint64_t seed0, uint64_t mul_c) {
  uint8_t *out = (uint8_t *)malloc(8u * n);
  if (!out) exit(2);
  for (size_t i = 0u; i < n; i++) {
    uint64_t v = seed0 ^ ((uint64_t)i * mul_c);
    memcpy(out + 8u * i, &v, 8);
  }
  return out;
}

static void run_bn_case(
    const char *name, uint64_t op, size_t na, size_t nb, uint64_t iters, uint64_t reps) {
  uint8_t *a_bytes = mk_det_limbs_le(na, 0x123456789abcdef0ULL, 0x9e3779b97f4a7c15ULL);
  uint8_t *b_bytes = mk_det_limbs_le(nb, 0xfedcba9876543210ULL, 0xbf58476d1ce4e5b9ULL);
  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(op, 0ULL, a_bytes, 8u * na, &len1);
  size_t len2 = 8u * nb;
  size_t work_bytes = 64u + 8u * (na + nb + 2u);
  uint8_t *slab = NULL;
  double ms = 0.0;
  uint64_t rc = run_fi6_best_of(
      bignum_fi, bs1, len1, b_bytes, len2, work_bytes, iters, reps, &slab, &ms);
  size_t w_off = ((len1 + len2) + 63u) & ~63u;
  size_t out_cnt = (op == 2ULL) ? (na + nb) : (size_t)rc;
  uint64_t chk = 0ULL;
  for (size_t i = 0u; i < out_cnt; i++) {
    uint64_t limb = 0ULL;
    memcpy(&limb, slab + w_off + 8u * i, 8);
    chk ^= limb;
  }
  printf("case=%s rc=%" PRIu64 " chk=0x%016" PRIx64 " ms=%.3f\n", name, rc, chk, ms);
  free(slab);
  free(bs1);
  free(a_bytes);
  free(b_bytes);
}

int main(int argc, char **argv) {
  uint64_t reps = 1ULL;
  uint64_t iters_override = 0ULL;
  const char *filter = "all";
  int argi = 1;
  while (argi < argc) {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters_override = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--case") == 0 && argi + 1 < argc) {
      filter = argv[argi + 1];
      argi += 2;
    } else {
      fprintf(stderr, "ERROR: bignum driver: unknown arg '%s'\n", argv[argi]);
      return 2;
    }
  }
  struct {
    const char *name;
    uint64_t op;
    size_t na, nb;
    uint64_t def_iters;
  } cases[] = {
    { "bn_mul_16", 0ULL, 16u, 16u, 1000ULL },
    { "bn_mul_64", 0ULL, 64u, 64u, 100ULL },
    { "bn_add_64", 1ULL, 64u, 64u, 2000ULL },
    { "bn_divmod_64_32", 2ULL, 64u, 32u, 100ULL },
  };
  for (size_t i = 0u; i < 4u; i++) {
    if (strcmp(filter, "all") == 0 || strcmp(filter, cases[i].name) == 0) {
      uint64_t it = iters_override ? iters_override : cases[i].def_iters;
      run_bn_case(cases[i].name, cases[i].op, cases[i].na, cases[i].nb, it, reps);
    }
  }
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_ARISCA)

extern uint64_t arisca_check_fi(
    uint64_t p1, uint64_t len1, uint64_t p2, uint64_t len2, uint64_t po, uint64_t n);

static const uint8_t MUL2_AIG_BYTES[] = {
  97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10,
  49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10,
  4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2
};
static const uint32_t MUL2_ART_WORDS[] = {
  0x31545241u, 1u, 0u, 4u, 4u, 12u, 6u, 0u, 6u, 62u,
  2u, 4u, 6u, 8u, 10u, 12u, 14u, 16u, 18u, 22u, 24u, 28u,
  0u, 1u, 2u, 3u, 8u, 18u, 22u, 20u,
  1u, 4u, 0u, 4u, 1u, 5u, 0u, 6u, 1u, 6u, 2u, 4u, 1u, 7u, 2u, 6u,
  6u, 8u, 9u, 10u, 12u, 6u, 10u, 11u, 14u, 16u,
  22u, 18u, 14u, 12u, 10u, 8u
};

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_mul2 = 0;
  const char *aig_path = NULL, *art_path = NULL;
  int argi = 1;
  while (argi < argc) {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--work-bytes") == 0 && argi + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--aig") == 0 && argi + 1 < argc) {
      aig_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--art") == 0 && argi + 1 < argc) {
      art_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--builtin-mul2") == 0) {
      builtin_mul2 = 1;
      argi++;
    } else {
      fprintf(stderr, "ERROR: arisca driver: unknown arg '%s'\n", argv[argi]);
      return 2;
    }
  }
  size_t aig_len = 0u, art_len = 0u;
  uint8_t *aig = NULL, *art = NULL;
  if (builtin_mul2) {
    aig_len = sizeof(MUL2_AIG_BYTES);
    art_len = sizeof(MUL2_ART_WORDS);
    aig = (uint8_t *)malloc(aig_len);
    art = (uint8_t *)malloc(art_len);
    memcpy(aig, MUL2_AIG_BYTES, aig_len);
    for (size_t i = 0u; i < sizeof(MUL2_ART_WORDS) / 4u; i++) {
      uint32_t w = MUL2_ART_WORDS[i];
      art[4u * i + 0u] = (uint8_t)(w & 0xffu);
      art[4u * i + 1u] = (uint8_t)((w >> 8) & 0xffu);
      art[4u * i + 2u] = (uint8_t)((w >> 16) & 0xffu);
      art[4u * i + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    if (work_bytes == 0u) work_bytes = 16384u;
  } else if (aig_path && art_path) {
    aig = read_bin_file(aig_path, &aig_len);
    art = read_bin_file(art_path, &art_len);
    if (work_bytes == 0u) {
      size_t s = 64u * (aig_len + art_len);
      work_bytes = (s < 1048576u) ? 1048576u : s;
    }
  } else {
    fprintf(stderr, "ERROR: arisca driver requires --builtin-mul2 or --aig + --art\n");
    return 2;
  }
  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, aig, aig_len, &len1);
  double ms = 0.0;
  uint64_t rc = run_fi6_best_of(arisca_check_fi, bs1, len1, art, art_len, work_bytes, iters, reps,
                                NULL, &ms);
  printf("rc=%" PRIu64 " ms=%.3f\n", rc, ms);
  free(bs1);
  free(aig);
  free(art);
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_BV)

extern uint64_t bv_solve_fi(
    uint64_t p1, uint64_t len1, uint64_t p2, uint64_t len2, uint64_t po, uint64_t n);

static const uint32_t TRIV_UNSAT_WORDS[] = {
  0x31505642u, 1u, 0u, 1u, 0u, 0u, 0u, 0u, 25u, 1u, 0u, 0u, 0u
};

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL, fuel = 1000000ULL;
  size_t work_bytes = 0u;
  int builtin_triv = 0;
  const char *prog_path = NULL;
  int argi = 1;
  while (argi < argc) {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--fuel") == 0 && argi + 1 < argc) {
      fuel = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--work-bytes") == 0 && argi + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--prog") == 0 && argi + 1 < argc) {
      prog_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--builtin-triv") == 0) {
      builtin_triv = 1;
      argi++;
    } else {
      fprintf(stderr, "ERROR: bv driver: unknown arg '%s'\n", argv[argi]);
      return 2;
    }
  }
  size_t prog_len = 0u;
  uint8_t *prog = NULL;
  if (builtin_triv) {
    prog_len = sizeof(TRIV_UNSAT_WORDS);
    prog = (uint8_t *)malloc(prog_len);
    for (size_t i = 0u; i < sizeof(TRIV_UNSAT_WORDS) / 4u; i++) {
      uint32_t w = TRIV_UNSAT_WORDS[i];
      prog[4u * i + 0u] = (uint8_t)(w & 0xffu);
      prog[4u * i + 1u] = (uint8_t)((w >> 8) & 0xffu);
      prog[4u * i + 2u] = (uint8_t)((w >> 16) & 0xffu);
      prog[4u * i + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    if (work_bytes == 0u) work_bytes = 4096u;
  } else if (prog_path) {
    prog = read_bin_file(prog_path, &prog_len);
    if (work_bytes == 0u) work_bytes = 4u * 1024u * 1024u;
  } else {
    fprintf(stderr, "ERROR: bv driver requires --builtin-triv or --prog\n");
    return 2;
  }
  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(fuel, 0ULL, prog, prog_len, &len1);
  double ms = 0.0;
  uint64_t rc = run_fi6_best_of(bv_solve_fi, bs1, len1, NULL, 0u, work_bytes, iters, reps, NULL,
                                &ms);
  printf("rc=%" PRIu64 " ms=%.3f\n", rc, ms);
  free(bs1);
  free(prog);
  return 0;
}

/* ========================================================================= */
#elif defined(BENCH_CEC)

extern uint64_t cec_check_fi(
    uint64_t p1, uint64_t len1, uint64_t p2, uint64_t len2, uint64_t po, uint64_t n);

static const uint8_t NV_CEC_PROB[] = {
  0x43, 0x45, 0x43, 0x32,
  2, 0, 0, 0,
  1, 0, 0, 0,
  0, 0, 0, 0,
  1, 0, 0, 0,
  2, 0, 0, 0,
  2, 0, 0, 0
};

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_nv = 0;
  const char *prob_path = NULL, *hints_path = NULL;
  int argi = 1;
  while (argi < argc) {
    if (strcmp(argv[argi], "--reps") == 0 && argi + 1 < argc) {
      reps = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--iters") == 0 && argi + 1 < argc) {
      iters = strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--work-bytes") == 0 && argi + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[argi + 1], NULL, 10);
      argi += 2;
    } else if (strcmp(argv[argi], "--prob") == 0 && argi + 1 < argc) {
      prob_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--hints") == 0 && argi + 1 < argc) {
      hints_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--builtin-nv") == 0) {
      builtin_nv = 1;
      argi++;
    } else {
      fprintf(stderr, "ERROR: cec driver: unknown arg '%s'\n", argv[argi]);
      return 2;
    }
  }
  size_t prob_len = 0u, hints_len = 0u;
  uint8_t *prob = NULL, *hints = NULL;
  if (builtin_nv) {
    prob_len = sizeof(NV_CEC_PROB);
    prob = (uint8_t *)malloc(prob_len);
    memcpy(prob, NV_CEC_PROB, prob_len);
    if (work_bytes == 0u) work_bytes = 4096u;
  } else if (prob_path && hints_path) {
    prob = read_bin_file(prob_path, &prob_len);
    hints = read_bin_file(hints_path, &hints_len);
    if (work_bytes == 0u) work_bytes = 4u * 1024u * 1024u;
  } else {
    fprintf(stderr, "ERROR: cec driver requires --builtin-nv or --prob + --hints\n");
    return 2;
  }
  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, prob, prob_len, &len1);
  double ms = 0.0;
  uint64_t rc = run_fi6_best_of(cec_check_fi, bs1, len1, hints, hints_len, work_bytes, iters, reps,
                                NULL, &ms);
  printf("rc=%" PRIu64 " ms=%.3f\n", rc, ms);
  free(bs1);
  free(prob);
  free(hints);
  return 0;
}

#else
#error "Define one of BENCH_{COLLATZ,LRAT,UF,BIGNUM,ARISCA,BV,CEC}"
#endif
