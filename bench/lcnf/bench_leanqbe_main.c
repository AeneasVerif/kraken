/* Native x86-64 benchmark driver for Verified `LeanLCNF -> LeanQbe` (`kernels_leanqbe.o` +
 * verified 80-fn C0 runtime `rt_c0_x64.o` + 5-fn slab shim `lcnf_c0rt_shim.c`).
 *
 * Enforces `live == persistent` zero-leak verification after EVERY benchmark workload and emits
 * `ab_robust.py`-compatible `case=<name> rc=0 ms=<ms> chk=<result>` lines identical to
 * `bench_lean_main.lean`.
 */
#ifndef LCNF_C0RT
#define LCNF_C0RT 1
#endif
#include "lcnf_rt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern u64 l_LcnfBench_astEvalBench(u64 rt, u64 depth, u64 reps);
extern u64 l_LcnfBench_listPipeBench(u64 rt, u64 n, u64 reps);
extern u64 l_LcnfBench_arrayStencilBench(u64 rt, u64 n, u64 reps);
extern u64 l_LcnfBench_collatzSweepBench(u64 rt, u64 limit, u64 reps);
extern u64 l_LcnfBench_byteParserBench(u64 rt, u64 nRecords, u64 reps);
extern u64 l_LcnfBench_bignatLucasBench(u64 rt, u64 steps, u64 reps);

static LcnfC0RtBlock g_rtblock;
static u64 g_rt;

static u64 bx(u64 n) { return (n << 1) | 1ULL; }

static u64 ub(const char *name, u64 x) {
  if ((x & 1ULL) == 0) {
    fprintf(stderr, "FAIL %s: expected tagged scalar Nat, got heap ptr %#llx\n",
            name, (unsigned long long)x);
    exit(1);
  }
  return x >> 1;
}

static void check_zero_leaks(const char *name) {
  LcnfStats *st = &lcnf_state(g_rt)->st;
  if (st->live != st->persistent) {
    fprintf(stderr, "FAIL leak check after %s: live=%llu persistent=%llu\n",
            name, (unsigned long long)st->live, (unsigned long long)st->persistent);
    exit(2);
  }
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec / 1e6;
}

typedef u64 (*bench_fn2_t)(u64, u64, u64);

static void run_one(const char *name, bench_fn2_t fn, u64 a, u64 b) {
  LcnfStats *st = &lcnf_state(g_rt)->st;
  u64 allocs0 = st->allocs;
  u64 frees0 = st->frees;
  u64 reused0 = st->reused;
  double t0 = now_ms();
  u64 raw = fn(g_rt, bx(a), bx(b));
  double t1 = now_ms();
  u64 res = ub(name, raw);
  check_zero_leaks(name);
  printf("case=%s rc=0 ms=%.6f chk=%llu\n", name, t1 - t0, (unsigned long long)res);
  fprintf(stderr, "STAT %s allocs=%llu frees=%llu reused=%llu live=%llu persistent=%llu\n",
          name,
          (unsigned long long)(st->allocs - allocs0),
          (unsigned long long)(st->frees - frees0),
          (unsigned long long)(st->reused - reused0),
          (unsigned long long)st->live,
          (unsigned long long)st->persistent);
}

int main(int argc, char **argv) {
  int quick = 0;
  u64 k = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--quick") == 0) quick = 1;
    if (strcmp(argv[i], "--never") == 0) k++;
  }
  g_rt = (u64)(uintptr_t)&g_rtblock;
  lcnf_rt_init(g_rt);

  if (quick) {
    run_one("ast_eval",      l_LcnfBench_astEvalBench,      12 + k, 4);
    run_one("list_pipeline", l_LcnfBench_listPipeBench,     5000 + k, 4);
    run_one("array_stencil", l_LcnfBench_arrayStencilBench, 8192 + k, 4);
    run_one("collatz_sweep", l_LcnfBench_collatzSweepBench, 25000 + k, 2);
    run_one("byte_parser",   l_LcnfBench_byteParserBench,   4000 + k, 5);
    run_one("bignat_lucas",  l_LcnfBench_bignatLucasBench,  600 + k, 40);
  } else {
    run_one("ast_eval",      l_LcnfBench_astEvalBench,      16 + k, 10);
    run_one("list_pipeline", l_LcnfBench_listPipeBench,     40000 + k, 10);
    run_one("array_stencil", l_LcnfBench_arrayStencilBench, 65536 + k, 16);
    run_one("collatz_sweep", l_LcnfBench_collatzSweepBench, 200000 + k, 4);
    run_one("byte_parser",   l_LcnfBench_byteParserBench,   32768 + k, 20);
    run_one("bignat_lucas",  l_LcnfBench_bignatLucasBench,  2000 + k, 200);
  }

  fprintf(stderr, "LEAKCHECK ok (live == persistent == %llu)\n",
          (unsigned long long)lcnf_state(g_rt)->st.live);
  lcnf_rt_free(g_rt);
  return 0;
}
