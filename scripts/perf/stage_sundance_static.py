#!/usr/bin/env python3
"""Stage dual-arch (x86_64 / aarch64) static ELF64 Sundance DevRez benchmark bundles.

Compiles standalone static 64-bit ELF executables (`0` `PT_INTERP`, `0` `PT_DYNAMIC`):
  - `bin/sundance_c`, `bin/sundance_qbe`          (unified self-certifying solver CLI)
  - `bin/sundance_chk_c`, `bin/sundance_chk_qbe`  (standalone verified checker CLI)
  - `bin/remote_sundance_runner`                  (zero-dep C99 DevRez runner for `gcontain`)
  - Optional pinned static `bin/z3`, `bin/cvc5`, `bin/bitwuzla`, `bin/sundance_upstream`

Also materializes deterministic benchmark inputs (`smt2/`, `micro/`) and relocatable
`instances.tsv`, `lanes.tsv`, and `manifest.json` metadata.
"""
from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import contextlib
import datetime
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
for _p in (str(PERF_DIR), str(ROOT / "test/common"), str(ROOT / "bench/sundance")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import asm_census as ac  # noqa: E402
from bench_util import (  # noqa: E402
    REF_LD_NAME,
    inspect_elf_needed,
    inspect_elf_static,
    parse_arch_list,
    validate_ref_dir,
    verify_static_binary,
)
import c0_8suite_profile as prof  # noqa: E402
import link_native  # noqa: E402
import stage_c0_8suite_static as stg8  # noqa: E402

SUNDANCE_CHK_CLI_C = r"""#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#ifndef SUNDANCE_CHECKER_CHECKCORE
#define SUNDANCE_CHECKER_CHECKCORE 1
#endif

#if SUNDANCE_CHECKER_CHECKCORE
extern uint64_t cpc_check_sundance_core_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                              uint64_t cert_ptr, uint64_t cert_len,
                                              uint64_t work_ptr, uint64_t work_len);
#define SUNDANCE_CHECK_ENTRY cpc_check_sundance_core_bytes
#else
extern uint64_t sundance_check_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                     uint64_t cert_ptr, uint64_t cert_len,
                                     uint64_t work_ptr, uint64_t work_len);
#define SUNDANCE_CHECK_ENTRY sundance_check_bytes
#endif

typedef struct {
  void *map_base;
  size_t map_len;
  uint8_t *ptr;
  size_t len;
} GuardArena;

static GuardArena alloc_guarded(size_t len) {
  size_t pg = 4096u;
  long sys_pg = sysconf(_SC_PAGESIZE);
  if (sys_pg > 0) pg = (size_t)sys_pg;
  size_t body = ((len == 0 ? 1u : len) + pg - 1u) & ~(pg - 1u);
  size_t total = pg + body + pg;
  void *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) {
    fprintf(stderr, "OOM: mmap(%zu) failed: %s\n", total, strerror(errno));
    exit(99);
  }
  (void)mprotect(m, pg, PROT_NONE);
  (void)mprotect((uint8_t *)m + pg + body, pg, PROT_NONE);
  GuardArena a;
  a.map_base = m;
  a.map_len = total;
  a.ptr = (uint8_t *)m + pg;
  a.len = len;
  return a;
}

static void free_guarded(GuardArena *a) {
  if (a && a->map_base && a->map_len > 0) {
    (void)munmap(a->map_base, a->map_len);
    memset(a, 0, sizeof(*a));
  }
}

static GuardArena read_file_guarded(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open '%s': %s\n", path, strerror(errno));
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  GuardArena a = alloc_guarded((size_t)sz);
  if (sz > 0 && fread(a.ptr, 1, (size_t)sz, f) != (size_t)sz) {
    fprintf(stderr, "ERROR: short read on '%s'\n", path);
    exit(2);
  }
  fclose(f);
  return a;
}

static uint32_t rd32_le(const uint8_t *p, size_t off) {
  return (uint32_t)p[off] | ((uint32_t)p[off + 1] << 8) |
         ((uint32_t)p[off + 2] << 16) | ((uint32_t)p[off + 3] << 24);
}

int main(int argc, char **argv) {
  uint64_t work_mb = 64ULL, reps = 1ULL, iters = 1ULL;
  int json_out = 0, exit_zero = 0;
  const char *prob_path = NULL, *cert_path = NULL;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
      fprintf(stderr, "usage: %s [--work-mb MB] [--reps R] [--iters K] [--json] [--exit-zero] <prob> <cert>\n", argv[0]);
      return 0;
    } else if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) {
      work_mb = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--json") == 0) {
      json_out = 1;
    } else if (strcmp(argv[i], "--exit-zero") == 0) {
      exit_zero = 1;
    } else if (argv[i][0] == '-') {
      fprintf(stderr, "ERROR: unknown option '%s'\n", argv[i]);
      return 2;
    } else if (!prob_path) {
      prob_path = argv[i];
    } else if (!cert_path) {
      cert_path = argv[i];
    } else {
      fprintf(stderr, "ERROR: unexpected argument '%s'\n", argv[i]);
      return 2;
    }
  }
  if (!prob_path || !cert_path) {
    fprintf(stderr, "ERROR: expected <prob> and <cert> arguments\n");
    return 2;
  }
  if (work_mb == 0ULL) work_mb = 16ULL;
  if (reps == 0ULL) reps = 1ULL;
  if (iters == 0ULL) iters = 1ULL;

  GuardArena prob = read_file_guarded(prob_path);
  GuardArena cert = read_file_guarded(cert_path);
  size_t work_bytes = (size_t)(work_mb * 1024ULL * 1024ULL);
  GuardArena work = alloc_guarded(work_bytes);

  uint32_t cert_steps = 0u;
  if (cert.len >= 64u && rd32_le(cert.ptr, 0) == 0x50435043u) {
    cert_steps = rd32_le(cert.ptr, 28);
  }

  uint64_t rc_ref = 0ULL;
  double best_ms = 1e30;
  for (uint64_t r = 0ULL; r < reps; r++) {
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t k = 0ULL; k < iters; k++) {
      rc = SUNDANCE_CHECK_ENTRY((uint64_t)(uintptr_t)prob.ptr, (uint64_t)prob.len,
                                (uint64_t)(uintptr_t)cert.ptr, (uint64_t)cert.len,
                                (uint64_t)(uintptr_t)work.ptr, (uint64_t)work.len);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (r == 0ULL) rc_ref = rc;
    else if (rc != rc_ref) {
      fprintf(stderr, "ERROR: non-deterministic checker rc\n");
      return 3;
    }
    double ms = ((double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                 (double)(t1.tv_nsec - t0.tv_nsec) / 1e6) / (double)iters;
    if (ms < best_ms) best_ms = ms;
  }

  if (json_out) {
    printf("{\"check_rc\":%" PRIu64 ",\"check_ms\":%.3f,\"prob_bytes\":%zu,"
           "\"cert_bytes\":%zu,\"cert_steps\":%u}\n",
           rc_ref, best_ms, prob.len, cert.len, cert_steps);
  } else {
    printf("check_rc=%" PRIu64 " check_ms=%.3f prob_bytes=%zu cert_bytes=%zu cert_steps=%u\n",
           rc_ref, best_ms, prob.len, cert.len, cert_steps);
  }

  free_guarded(&work);
  free_guarded(&cert);
  free_guarded(&prob);
  if (exit_zero) return 0;
  return (rc_ref == 1ULL) ? 0 : 1;
}
"""

SUNDANCE_SOLVER_CLI_C = r"""#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

extern uint64_t sundance_solve_and_check(uint64_t in_ptr, uint64_t in_len_and_query,
                                         uint64_t out_ptr, uint64_t out_cap_and_fuel,
                                         uint64_t work_ptr, uint64_t work_cap);
#ifndef SUNDANCE_CHECKER_CHECKCORE
#define SUNDANCE_CHECKER_CHECKCORE 1
#endif

extern uint64_t sundance_validate_model_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                              uint64_t mdl_ptr, uint64_t mdl_len,
                                              uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_validate_abv_model(uint64_t prob_ptr, uint64_t prob_len,
                                            uint64_t mdl_ptr, uint64_t mdl_len,
                                            uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_bv_elim_can_route(uint64_t prob_ptr, uint64_t prob_len,
                                           uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_bv_elim_solve_scpr(uint64_t prob_ptr, uint64_t prob_len_and_fuel,
                                            uint64_t scpr_out, uint64_t scpr_cap,
                                            uint64_t work_ptr, uint64_t work_cap);
#if SUNDANCE_CHECKER_CHECKCORE
extern uint64_t cpc_check_sundance_core_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                              uint64_t cert_ptr, uint64_t cert_len,
                                              uint64_t work_ptr, uint64_t work_len);
#else
extern uint64_t sundance_check_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                     uint64_t cert_ptr, uint64_t cert_len,
                                     uint64_t work_ptr, uint64_t work_len);
uint64_t cpc_check_sundance_core_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                       uint64_t cert_ptr, uint64_t cert_len,
                                       uint64_t work_ptr, uint64_t work_len) {
  return sundance_check_bytes(prob_ptr, prob_len, cert_ptr, cert_len, work_ptr, work_len);
}
#endif
extern uint64_t sundance_frontend_query_bytes(uint64_t in_ptr, uint64_t in_len_and_query,
                                              uint64_t out_ptr, uint64_t out_cap,
                                              uint64_t heap_ptr, uint64_t heap_cap);
extern uint64_t sundance_prop_close_frontend(uint64_t fe_ptr, uint64_t fe_len_and_fuel,
                                             uint64_t out_ptr, uint64_t out_cap,
                                             uint64_t work_ptr, uint64_t work_cap);
extern uint64_t kissat_solve_bytes(uint64_t cnf_ptr, uint64_t cnf_len,
                                   uint64_t work_ptr, uint64_t work_cap, uint64_t fuel);
extern uint64_t sundance_bv_can_route_prob(uint64_t prob_ptr, uint64_t prob_len,
                                           uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_bv_solve_prob_fueled(uint64_t prob_ptr, uint64_t prob_len_and_fuel,
                                              uint64_t out_ptr, uint64_t out_cap,
                                              uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_bvpoly_try_emit(uint64_t prob_ptr, uint64_t prob_len,
                                         uint64_t out_ptr, uint64_t out_cap,
                                         uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_bv_verify_step(uint32_t step_opc_flags, uint64_t aux_ptr, uint64_t aux_len,
                                        uint64_t work_ptr, uint64_t work_cap, uint64_t fuel);
extern uint64_t sundance_bv_lower_prob(uint64_t prob_ptr, uint64_t prob_len,
                                       uint64_t out_ptr, uint64_t out_cap,
                                       uint64_t work_ptr, uint64_t work_cap);
extern uint64_t bv_solve_bytes(uint64_t bvp_ptr, uint64_t bvp_len,
                               uint64_t work_ptr, uint64_t work_cap, uint64_t fuel);
extern uint64_t sundance_cdclt_init(uint64_t arena_ptr, uint64_t arena_cap,
                                    uint32_t cap_terms, uint32_t cap_vars, uint32_t cap_clauses);
extern uint32_t sundance_cdclt_load_prob_bytes(uint64_t st_h, uint64_t prob_ptr, uint64_t prob_len,
                                               uint64_t annot_ptr, uint64_t annot_len);
extern uint64_t sundance_cdclt_solve(uint64_t st_h, uint32_t max_iters);
extern uint64_t sundance_cdclt_solve_fe_bytes(uint64_t fe_ptr, uint64_t fe_len_and_it,
                                              uint64_t out_ptr, uint64_t out_cap,
                                              uint64_t work_ptr, uint64_t work_cap);
extern uint64_t sundance_lira_solve_fe_only(uint64_t fe_ptr, uint64_t fe_len_and_fuel,
                                            uint64_t out_ptr, uint64_t out_cap,
                                            uint64_t heap_ptr, uint64_t heap_cap);
extern uint64_t sundance_lira_solve_cpcp(uint64_t in_ptr, uint64_t in_len_and_query,
                                         uint64_t out_ptr, uint64_t out_cap,
                                         uint64_t heap_ptr, uint64_t heap_cap);
extern uint64_t sundance_nop_solve_fe_bytes(uint64_t fe_ptr, uint64_t fe_len_and_fuel,
                                            uint64_t out_ptr, uint64_t out_cap,
                                            uint64_t work_ptr, uint64_t work_cap);

enum {
  THEORY_UF       = 1u << 0,
  THEORY_LIA      = 1u << 1,
  THEORY_LRA      = 1u << 2,
  THEORY_BV       = 1u << 3,
  THEORY_DT       = 1u << 4,
  THEORY_ARRAY    = 1u << 5,
  THEORY_QUANT    = 1u << 6,
  UNSUP_NONE      = 0u,
  UNSUP_ARRAY     = 1u << 0,
  UNSUP_NONLINEAR = 1u << 1,
  UNSUP_SEQ_STR   = 1u << 2,
  UNSUP_LAMBDA    = 1u << 3
};

typedef struct {
  void *map_base;
  size_t map_len;
  uint8_t *ptr;
  size_t len;
} GuardArena;

static GuardArena alloc_guarded(size_t len) {
  size_t pg = 4096u;
  long sys_pg = sysconf(_SC_PAGESIZE);
  if (sys_pg > 0) pg = (size_t)sys_pg;
  size_t body = ((len == 0 ? 1u : len) + pg - 1u) & ~(pg - 1u);
  size_t total = pg + body + pg;
  void *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) {
    fprintf(stderr, "OOM: mmap(%zu) failed: %s\n", total, strerror(errno));
    exit(99);
  }
  (void)mprotect(m, pg, PROT_NONE);
  (void)mprotect((uint8_t *)m + pg + body, pg, PROT_NONE);
  GuardArena a;
  a.map_base = m;
  a.map_len = total;
  a.ptr = (uint8_t *)m + pg;
  a.len = len;
  return a;
}

static void free_guarded(GuardArena *a) {
  if (a && a->map_base && a->map_len > 0) {
    (void)munmap(a->map_base, a->map_len);
    memset(a, 0, sizeof(*a));
  }
}

static GuardArena read_file_guarded(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open '%s': %s\n", path, strerror(errno));
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  GuardArena a = alloc_guarded((size_t)sz);
  if (sz > 0 && fread(a.ptr, 1, (size_t)sz, f) != (size_t)sz) exit(2);
  fclose(f);
  return a;
}

static void write_file_bytes(const char *path, const uint8_t *buf, size_t len) {
  if (!path || !path[0]) return;
  FILE *f = fopen(path, "wb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot write '%s': %s\n", path, strerror(errno));
    exit(2);
  }
  if (len > 0 && fwrite(buf, 1, len, f) != len) exit(2);
  fclose(f);
}

static uint32_t rd32_le(const uint8_t *p, size_t off) {
  return (uint32_t)p[off] | ((uint32_t)p[off + 1] << 8) |
         ((uint32_t)p[off + 2] << 16) | ((uint32_t)p[off + 3] << 24);
}

static uint64_t align8_u64(uint64_t x) { return (x + 7ULL) & ~7ULL; }

static uint64_t fnv1a_bytes(uint64_t h, const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static uint64_t cert_exact_bytes(const uint8_t *c, uint64_t max_cap) {
  if (max_cap < 64ULL || rd32_le(c, 0) != 0x50435043u || rd32_le(c, 4) != 1u) return 0ULL;
  uint64_t nsx = rd32_le(c, 8), nsyx = rd32_le(c, 12), nnx = rd32_le(c, 16);
  uint64_t npx = rd32_le(c, 20), nlx = rd32_le(c, 24), sw = rd32_le(c, 32), ab = rd32_le(c, 44);
  uint64_t step_off = 64ULL + nsx * 16ULL + nsyx * 16ULL + nnx * 16ULL +
                      align8_u64(npx * 4ULL) + nlx * 8ULL;
  uint64_t aux_off = align8_u64(step_off + sw * 4ULL);
  uint64_t tot = align8_u64(aux_off + ab);
  return (tot <= max_cap && tot <= 0xFFFFFFFFULL) ? tot : 0ULL;
}

static int prob_has_arith_preds_or_div(const uint8_t *p, uint64_t plen) {
  if (p == NULL || plen < 64ULL) return 0;
  uint32_t ns = rd32_le(p, 8);
  uint32_t nsy = rd32_le(p, 12);
  uint32_t nn = rd32_le(p, 16);
  uint64_t node_off = align8_u64(align8_u64(64ULL + (uint64_t)ns * 16ULL) +
                                 (uint64_t)nsy * 16ULL);
  if (node_off + (uint64_t)nn * 16ULL > plen) return 0;
  for (uint32_t i = 0u; i < nn; i++) {
    uint32_t op = rd32_le(p, node_off + (uint64_t)i * 16ULL + 8ULL) & 0xFFFFu;
    if (op >= 0x0020u && op <= 0x003Eu) return 1;
  }
  return 0;
}

static int can_route_cdclt(uint32_t tmask, const uint8_t *prob_p, uint64_t plen) {
  if (tmask == 0u || (tmask & THEORY_BV) != 0u) return 0;
  if ((tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) == 0u) return 1;
  return (tmask & (THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) != 0u &&
         (tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY | THEORY_LIA)) == 0u &&
         !prob_has_arith_preds_or_div(prob_p, plen);
}

/* Stage-1 pure solve-only dispatcher (skips CPCP emission and cpc_check_sundance_core_bytes). */
static uint64_t run_solve_only(const uint8_t *in_ptr, size_t in_len, uint32_t q_enc,
                               uint32_t fuel32, uint8_t *work_ptr, size_t work_cap,
                               uint32_t *out_eng, uint32_t *out_nodes, uint32_t *out_asserts) {
  *out_eng = 0u;
  *out_nodes = 0u;
  *out_asserts = 0u;
  if (in_len > 0x7FFFFFFFULL || work_cap < 524288u) return 0ULL;
  uint64_t wbase = align8_u64((uint64_t)(uintptr_t)work_ptr);
  uint64_t avail = (uint64_t)work_cap - (wbase - (uint64_t)(uintptr_t)work_ptr);
  uint64_t fe_cap = align8_u64(avail >> 3);
  if (fe_cap < 32768ULL || avail <= fe_cap + 262144ULL) return 0ULL;
  uint8_t *fe_buf = (uint8_t *)(uintptr_t)wbase;
  uint64_t eng_work = wbase + fe_cap;
  uint64_t eng_wcap = avail - fe_cap;

  uint32_t q_arg = (q_enc == 0u) ? 0xFFFFFFFFu : (q_enc - 1u);
  uint64_t fe_query = (uint64_t)in_len | ((uint64_t)q_arg << 32);
  if (sundance_frontend_query_bytes((uint64_t)(uintptr_t)in_ptr, fe_query,
                                    (uint64_t)(uintptr_t)fe_buf, fe_cap,
                                    eng_work, eng_wcap) != 1ULL ||
      rd32_le(fe_buf, 0) != 1u) {
    return 0ULL;
  }
  *out_nodes = rd32_le(fe_buf, 16);
  *out_asserts = rd32_le(fe_buf, 20);
  uint32_t n_clauses = rd32_le(fe_buf, 32);
  uint32_t tmask = rd32_le(fe_buf, 40);
  uint64_t poff = rd32_le(fe_buf, 48), plen = rd32_le(fe_buf, 52);
  uint64_t dmoff = rd32_le(fe_buf, 64), dmlen = rd32_le(fe_buf, 68);
  uint32_t unsup = rd32_le(fe_buf, 84);
  uint32_t n_cs = rd32_le(fe_buf, 96);
  uint32_t aoff = rd32_le(fe_buf, 100);
  if ((unsup & ~UNSUP_ARRAY) != 0u || (q_enc == 0u && n_cs > 1u) ||
      plen == 0ULL || poff + plen > fe_cap) {
    return 0ULL;
  }
  uint64_t eff_fuel = (fuel32 == 0u) ? 4000000ULL : (uint64_t)fuel32;

  if (tmask == 0u) {
    *out_eng = 1u;
    if (n_clauses == 0u) return 10ULL;
    if (dmlen == 0ULL || dmoff + dmlen > fe_cap) return 0ULL;
    return kissat_solve_bytes((uint64_t)(uintptr_t)(fe_buf + dmoff), dmlen,
                              eng_work, eng_wcap, eff_fuel);
  }
  if ((tmask & THEORY_BV) != 0u) {
    if ((tmask & ~(THEORY_BV | THEORY_LIA)) == 0u &&
        sundance_bv_can_route_prob((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   eng_work, eng_wcap) != 0ULL) {
      *out_eng = 2u;
      uint64_t aux_cap = align8_u64(eng_wcap >> 2);
      if (aux_cap < 1024ULL || eng_wcap <= aux_cap + 4096ULL) return 0ULL;
      uint64_t sub_w = eng_work + aux_cap, sub_wcap = eng_wcap - aux_cap;
      uint64_t bvp64 = sundance_bvpoly_try_emit((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                                eng_work, aux_cap, sub_w, sub_wcap);
      if (bvp64 > 0ULL && sundance_bv_verify_step(0x0085u, eng_work, bvp64,
                                                  sub_w, sub_wcap, eff_fuel) == 1ULL) {
        return 20ULL;
      }
      uint64_t bvp32 = sundance_bv_lower_prob((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                              eng_work, aux_cap, sub_w, sub_wcap);
      if (bvp32 == 0ULL) return 0ULL;
      return bv_solve_bytes(eng_work, bvp32, sub_w, sub_wcap, eff_fuel);
    }
    if ((tmask & ~(THEORY_BV | THEORY_LIA | THEORY_ARRAY | THEORY_UF)) == 0u &&
        sundance_bv_elim_can_route((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   eng_work, eng_wcap) != 0ULL) {
      *out_eng = 2u;
      uint64_t sc_cap = align8_u64(eng_wcap >> 2);
      if (sc_cap < 4096ULL || eng_wcap <= sc_cap + 131072ULL) return 0ULL;
      return sundance_bv_elim_solve_scpr(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen | ((uint64_t)fuel32 << 32),
          eng_work, sc_cap, eng_work + sc_cap, eng_wcap - sc_cap);
    }
    return 0ULL;
  }
  if (can_route_cdclt(tmask, fe_buf + poff, plen)) {
    *out_eng = 3u;
    const uint8_t *prob_p = fe_buf + poff;
    uint32_t nn_est = 128u, eg_est = 128u;
    if (plen >= 64ULL) {
      uint32_t ns_p = (uint32_t)prob_p[8] | ((uint32_t)prob_p[9] << 8u);
      uint32_t nsy_est = (uint32_t)prob_p[12] | ((uint32_t)prob_p[13] << 8u) |
                         ((uint32_t)prob_p[14] << 16u);
      nn_est = (uint32_t)prob_p[16] | ((uint32_t)prob_p[17] << 8u) | ((uint32_t)prob_p[18] << 16u);
      uint64_t so = 64ULL, no = so + (uint64_t)(ns_p + nsy_est) * 16ULL;
      if (no + (uint64_t)nn_est * 16ULL <= plen) {
        uint32_t bsid = 0u, cnt = 16u;
        for (uint32_t s = 0u; s < ns_p; s++) {
          if (prob_p[so + (uint64_t)s * 16ULL + 4ULL] == 0u) { bsid = s; break; }
        }
        for (uint32_t i = 0u; i < nn_est; i++) {
          uint64_t r = no + (uint64_t)i * 16ULL;
          uint32_t op = (uint32_t)prob_p[r + 8ULL] | ((uint32_t)prob_p[r + 9ULL] << 8u);
          uint32_t sid = (uint32_t)prob_p[r + 12ULL] | ((uint32_t)prob_p[r + 13ULL] << 8u);
          if (sid != bsid || op == 1u) cnt++;
        }
        eg_est = cnt;
      } else {
        eg_est = nn_est;
      }
    }
    int has_th = ((tmask & (THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) != 0u);
    uint32_t min_t = eg_est + 64u;
    uint32_t pad_t = (!has_th && eng_wcap >= 16777216ULL) ? 2048u : 256u;
    uint32_t want_t = eg_est + (eg_est >> 2u) + pad_t;
    if (want_t < min_t) want_t = min_t;
    uint32_t max_by_mem = (uint32_t)(eng_wcap / (has_th ? 4608ULL : 2560ULL));
    if (want_t > max_by_mem) want_t = (min_t < max_by_mem) ? max_by_mem : min_t;
    uint32_t cap_t = (want_t < 256u) ? 256u : want_t;
    uint32_t v_ceil = (eng_wcap >= 134217728ULL) ? 262144u : 65536u;
    uint32_t cap_v = (nn_est * 4u + 1024u > cap_t * 2u) ? (nn_est * 4u + 1024u) : (cap_t * 2u);
    if (cap_v > v_ceil) cap_v = v_ceil;
    uint64_t st_h = sundance_cdclt_init(eng_work, eng_wcap, cap_t, cap_v, cap_v * 2u);
    if (st_h == 0ULL && cap_t > 256u) {
      st_h = sundance_cdclt_init(eng_work, eng_wcap, 256u, 1024u, 4096u);
    }
    uint64_t crc = 0ULL;
    if (st_h != 0ULL) {
      uint64_t aptr = (aoff > 0u && (uint64_t)aoff < fe_cap)
                          ? (uint64_t)(uintptr_t)(fe_buf + aoff) : 0ULL;
      uint64_t alen = (aptr != 0ULL) ? (fe_cap - (uint64_t)aoff) : 0ULL;
      if (sundance_cdclt_load_prob_bytes(st_h, (uint64_t)(uintptr_t)prob_p, plen,
                                         aptr, alen)) {
        crc = sundance_cdclt_solve(st_h, fuel32);
      }
    }
    if (crc != 0ULL || (tmask & THEORY_LIA) == 0u) return crc;
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF)) == 0u) {
    *out_eng = 4u;
    uint64_t pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | ((uint64_t)fuel32 << 32);
    return sundance_lira_solve_fe_only((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       0ULL, 0ULL, eng_work, eng_wcap);
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF | THEORY_ARRAY |
                 THEORY_QUANT | THEORY_DT)) == 0u) {
    *out_eng = 5u;
    uint64_t sc_cap = align8_u64(eng_wcap >> 2);
    if (sc_cap < 4096ULL || eng_wcap <= sc_cap + 131072ULL) return 0ULL;
    uint64_t pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | ((uint64_t)fuel32 << 32);
    return sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       eng_work, sc_cap, eng_work + sc_cap, eng_wcap - sc_cap);
  }
  return 0ULL;
}

static int prob_matches_orig(const uint8_t *orig, uint64_t orig_len,
                             const uint8_t *ext, uint64_t ext_len) {
  if (!orig || !ext || orig_len < 64ULL || ext_len < 64ULL) return 0;
  if (rd32_le(orig, 0) != 0x31435043u || rd32_le(orig, 4) != 1u ||
      rd32_le(ext, 0) != 0x31435043u || rd32_le(ext, 4) != 1u) return 0;
  if (rd32_le(orig, 44) != rd32_le(ext, 44) ||
      rd32_le(orig, 48) != 0u || rd32_le(orig, 52) != 0u ||
      rd32_le(orig, 56) != 0u || rd32_le(orig, 60) != 0u ||
      rd32_le(ext, 48) != 0u || rd32_le(ext, 52) != 0u ||
      rd32_le(ext, 56) != 0u || rd32_le(ext, 60) != 0u) return 0;
  uint32_t o_ns = rd32_le(orig, 8), o_nsy = rd32_le(orig, 12), o_nn = rd32_le(orig, 16);
  uint32_t o_np = rd32_le(orig, 20), o_nl = rd32_le(orig, 24), o_na = rd32_le(orig, 28);
  uint32_t o_nlm = rd32_le(orig, 32), o_ndt = rd32_le(orig, 36);
  uint32_t e_ns = rd32_le(ext, 8), e_nsy = rd32_le(ext, 12), e_nn = rd32_le(ext, 16);
  uint32_t e_np = rd32_le(ext, 20), e_nl = rd32_le(ext, 24), e_na = rd32_le(ext, 28);
  uint32_t e_nlm = rd32_le(ext, 32), e_ndt = rd32_le(ext, 36);
  if (e_ns < o_ns || e_nsy < o_nsy || e_nn < o_nn || e_np < o_np || e_nl < o_nl ||
      e_na != o_na || e_nlm != o_nlm || e_ndt != o_ndt) return 0;
  uint64_t o_syo = align8_u64(64ULL + (uint64_t)o_ns * 16ULL);
  uint64_t o_no  = align8_u64(o_syo + (uint64_t)o_nsy * 16ULL);
  uint64_t o_po  = align8_u64(o_no + (uint64_t)o_nn * 16ULL);
  uint64_t o_lo  = align8_u64(o_po + (uint64_t)o_np * 4ULL);
  uint64_t o_ao  = align8_u64(o_lo + (uint64_t)o_nl * 8ULL);
  uint64_t o_lmo = align8_u64(o_ao + (uint64_t)o_na * 4ULL);
  uint64_t o_dto = align8_u64(o_lmo + (uint64_t)o_nlm * 4ULL);
  uint64_t o_tot = align8_u64(o_dto + (uint64_t)o_ndt * 4ULL);
  uint64_t e_syo = align8_u64(64ULL + (uint64_t)e_ns * 16ULL);
  uint64_t e_no  = align8_u64(e_syo + (uint64_t)e_nsy * 16ULL);
  uint64_t e_po  = align8_u64(e_no + (uint64_t)e_nn * 16ULL);
  uint64_t e_lo  = align8_u64(e_po + (uint64_t)e_np * 4ULL);
  uint64_t e_ao  = align8_u64(e_lo + (uint64_t)e_nl * 8ULL);
  uint64_t e_lmo = align8_u64(e_ao + (uint64_t)e_na * 4ULL);
  uint64_t e_dto = align8_u64(e_lmo + (uint64_t)e_nlm * 4ULL);
  uint64_t e_tot = align8_u64(e_dto + (uint64_t)e_ndt * 4ULL);
  if (o_tot > orig_len || (uint64_t)rd32_le(orig, 40) != o_tot ||
      e_tot > ext_len || (uint64_t)rd32_le(ext, 40) != e_tot) return 0;
  if (memcmp(orig + 64, ext + 64, (size_t)o_ns * 16u) != 0 ||
      memcmp(orig + o_syo, ext + e_syo, (size_t)o_nsy * 16u) != 0 ||
      memcmp(orig + o_no,  ext + e_no,  (size_t)o_nn * 16u) != 0 ||
      memcmp(orig + o_po,  ext + e_po,  (size_t)o_np * 4u) != 0 ||
      memcmp(orig + o_lo,  ext + e_lo,  (size_t)o_nl * 8u) != 0 ||
      memcmp(orig + o_ao,  ext + e_ao,  (size_t)o_na * 4u) != 0 ||
      memcmp(orig + o_lmo, ext + e_lmo, (size_t)o_nlm * 4u) != 0 ||
      memcmp(orig + o_dto, ext + e_dto, (size_t)o_ndt * 4u) != 0) return 0;
  for (uint32_t s = o_ns; s < e_ns; s++) {
    if (rd32_le(ext, 64ULL + (uint64_t)s * 16ULL + 4ULL) == 9u) return 0;
  }
  for (uint32_t y = 0; y < o_nsy; y++) {
    uint32_t ar = rd32_le(orig, o_syo + (uint64_t)y * 16ULL + 4ULL) >> 8u;
    uint32_t po = rd32_le(orig, o_syo + (uint64_t)y * 16ULL + 12ULL);
    if ((uint64_t)po + (uint64_t)ar > (uint64_t)o_np) return 0;
  }
  for (uint32_t y = o_nsy; y < e_nsy; y++) {
    uint32_t sk = rd32_le(ext, e_syo + (uint64_t)y * 16ULL + 4ULL) & 0xFFu;
    if (sk != 0u && sk != 1u) return 0;
  }
  for (uint32_t i = 0; i < o_nn; i++) {
    uint64_t no = o_no + (uint64_t)i * 16ULL;
    uint32_t a0 = rd32_le(orig, no), a1 = rd32_le(orig, no + 4ULL);
    uint32_t ar = rd32_le(orig, no + 8ULL) >> 16u;
    if ((ar == 3u || ar == 6u) && (uint64_t)a0 + (uint64_t)a1 > (uint64_t)o_np) return 0;
    if (ar == 4u && (uint64_t)a0 + (uint64_t)a1 > (uint64_t)o_nl) return 0;
  }
  for (uint32_t a = 0; a < o_na; a++) {
    if (rd32_le(orig, o_ao + (uint64_t)a * 4ULL) >= o_nn) return 0;
  }
  return 1;
}

/* Stage-2 solve+emit dispatcher (emits SCPR PROB + CPCP/model without cpc_check_sundance_core_bytes). */
static uint64_t run_solve_emit(const uint8_t *in_ptr, size_t in_len, uint32_t q_enc,
                               uint32_t fuel32, uint8_t *out_ptr, size_t out_cap,
                               uint8_t *work_ptr, size_t work_cap,
                               uint32_t *out_eng, uint32_t *out_nodes, uint32_t *out_asserts,
                               const uint8_t **prob_out, size_t *plen_out,
                               const uint8_t **pay_out, size_t *paylen_out,
                               uint32_t *nsteps_out) {
  *out_eng = 0u; *out_nodes = 0u; *out_asserts = 0u;
  *prob_out = NULL; *plen_out = 0u; *pay_out = NULL; *paylen_out = 0u; *nsteps_out = 0u;
  if (in_len > 0x7FFFFFFFULL || out_cap < 128u || work_cap < 524288u) return 0ULL;

  uint64_t wbase = align8_u64((uint64_t)(uintptr_t)work_ptr);
  uint64_t avail = (uint64_t)work_cap - (wbase - (uint64_t)(uintptr_t)work_ptr);
  uint64_t fe_cap = align8_u64(avail >> 3);
  if (fe_cap < 32768ULL || avail <= fe_cap + 262144ULL) return 0ULL;
  uint8_t *fe_buf = (uint8_t *)(uintptr_t)wbase;
  uint64_t eng_work = wbase + fe_cap;
  uint64_t eng_wcap = avail - fe_cap;

  uint32_t q_arg = (q_enc == 0u) ? 0xFFFFFFFFu : (q_enc - 1u);
  uint64_t fe_query = (uint64_t)in_len | ((uint64_t)q_arg << 32);
  if (sundance_frontend_query_bytes((uint64_t)(uintptr_t)in_ptr, fe_query,
                                    (uint64_t)(uintptr_t)fe_buf, fe_cap,
                                    eng_work, eng_wcap) != 1ULL ||
      rd32_le(fe_buf, 0) != 1u) {
    return 0ULL;
  }
  *out_nodes = rd32_le(fe_buf, 16);
  *out_asserts = rd32_le(fe_buf, 20);
  uint32_t tmask = rd32_le(fe_buf, 40);
  uint64_t poff = rd32_le(fe_buf, 48), plen = rd32_le(fe_buf, 52);
  uint32_t unsup = rd32_le(fe_buf, 84);
  uint32_t n_cs = rd32_le(fe_buf, 96);
  if ((unsup & ~UNSUP_ARRAY) != 0u || (q_enc == 0u && n_cs > 1u) ||
      plen == 0ULL || poff + plen > fe_cap) {
    return 0ULL;
  }

  uint64_t capped_out = (out_cap > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : (uint64_t)out_cap;
  uint64_t fuel_hi = (uint64_t)fuel32 << 32;
  uint64_t pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | fuel_hi;
  uint64_t rc = 0ULL;

  if (tmask == 0u) {
    *out_eng = 1u;
    rc = sundance_prop_close_frontend((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                      (uint64_t)(uintptr_t)out_ptr, capped_out,
                                      eng_work, eng_wcap);
  } else if ((tmask & THEORY_BV) != 0u) {
    if ((tmask & ~(THEORY_BV | THEORY_LIA)) == 0u &&
        sundance_bv_can_route_prob((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   eng_work, eng_wcap) != 0ULL) {
      *out_eng = 2u;
      uint64_t pay_off = align8_u64(32ULL + plen);
      if (pay_off >= capped_out) return 0ULL;
      memcpy(out_ptr + 32, fe_buf + poff, (size_t)plen);
      rc = sundance_bv_solve_prob_fueled((uint64_t)(uintptr_t)(out_ptr + 32), plen | fuel_hi,
                                         (uint64_t)(uintptr_t)(out_ptr + pay_off),
                                         capped_out - pay_off, eng_work, eng_wcap);
      if (rc == 10ULL || rc == 20ULL) {
        uint8_t *pay = out_ptr + pay_off;
        uint64_t pay_len = (rc == 10ULL) ? (uint64_t)rd32_le(pay, 12)
                                         : cert_exact_bytes(pay, capped_out - pay_off);
        if (pay_len == 0ULL) return 0ULL;
        *prob_out = out_ptr + 32;
        *plen_out = (size_t)plen;
        *pay_out = pay;
        *paylen_out = (size_t)pay_len;
        *nsteps_out = (rc == 20ULL) ? rd32_le(pay, 28) : 0u;
        return rc;
      }
      return 0ULL;
    }
    if ((tmask & ~(THEORY_BV | THEORY_LIA | THEORY_ARRAY | THEORY_UF)) == 0u &&
        sundance_bv_elim_can_route((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   eng_work, eng_wcap) != 0ULL) {
      *out_eng = 2u;
      rc = sundance_bv_elim_solve_scpr((uint64_t)(uintptr_t)(fe_buf + poff), plen | fuel_hi,
                                       (uint64_t)(uintptr_t)out_ptr, capped_out,
                                       eng_work, eng_wcap);
    } else {
      return 0ULL;
    }
  } else if (can_route_cdclt(tmask, fe_buf + poff, plen)) {
    *out_eng = 3u;
    rc = sundance_cdclt_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       (uint64_t)(uintptr_t)out_ptr, capped_out,
                                       eng_work, eng_wcap);
    if ((tmask & THEORY_LIA) != 0u &&
        (rc == 0ULL || (rc == 10ULL && rd32_le(out_ptr, 0) == 0x52504353u &&
                        sundance_validate_model_bytes(
                            (uint64_t)(uintptr_t)(out_ptr + 32), rd32_le(out_ptr, 12),
                            (uint64_t)(uintptr_t)(out_ptr + rd32_le(out_ptr, 16)),
                            rd32_le(out_ptr, 20), eng_work, eng_wcap) != 1ULL))) {
      *out_eng = 5u;
      rc = sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       (uint64_t)(uintptr_t)out_ptr, capped_out,
                                       eng_work, eng_wcap);
    }
  } else if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF)) == 0u) {
    *out_eng = 4u;
    rc = sundance_lira_solve_cpcp((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                  (uint64_t)(uintptr_t)out_ptr, capped_out,
                                  eng_work, eng_wcap);
  } else if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF | THEORY_ARRAY |
                        THEORY_QUANT | THEORY_DT)) == 0u) {
    *out_eng = 5u;
    rc = sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                     (uint64_t)(uintptr_t)out_ptr, capped_out,
                                     eng_work, eng_wcap);
  } else {
    return 0ULL;
  }

  if ((rc == 10ULL || rc == 20ULL) && rd32_le(out_ptr, 0) == 0x52504353u) {
    uint64_t sc_poff = rd32_le(out_ptr, 8), sc_plen = rd32_le(out_ptr, 12);
    uint64_t sc_payoff = rd32_le(out_ptr, 16), sc_paylen = rd32_le(out_ptr, 20);
    if (sc_poff + sc_plen <= capped_out && sc_payoff + sc_paylen <= capped_out &&
        prob_matches_orig(fe_buf + poff, plen, out_ptr + sc_poff, sc_plen)) {
      *prob_out = out_ptr + sc_poff;
      *plen_out = (size_t)sc_plen;
      *pay_out = out_ptr + sc_payoff;
      *paylen_out = (size_t)sc_paylen;
      *nsteps_out = rd32_le(out_ptr, 24);
      return rc;
    }
  }
  return 0ULL;
}

int main(int argc, char **argv) {
  const char *mode = "certified";
  const char *in_path = NULL, *mdl_in_path = NULL;
  const char *emit_prob = NULL, *emit_cert = NULL, *emit_model = NULL, *emit_sund = NULL;
  uint64_t work_mb = 64ULL, out_mb = 16ULL;
  uint32_t fuel32 = 0u, query_idx = 0u;
  int json_telem = 0;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
      fprintf(stderr,
              "usage: %s [--mode certified|solve-only|solve-emit|check-model] [--work-mb MB]\n"
              "          [--out-mb MB] [--fuel N] [--query Q] [--emit-prob P] [--emit-cert C]\n"
              "          [--emit-model M] [--emit-sund S] [--json-telem] [--certified-only] <in>\n",
              argv[0]);
      return 0;
    } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
      mode = argv[++i];
    } else if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) {
      work_mb = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--out-mb") == 0 && i + 1 < argc) {
      out_mb = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      fuel32 = (uint32_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--query") == 0 && i + 1 < argc) {
      query_idx = (uint32_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--emit-prob") == 0 && i + 1 < argc) {
      emit_prob = argv[++i];
    } else if (strcmp(argv[i], "--emit-cert") == 0 && i + 1 < argc) {
      emit_cert = argv[++i];
    } else if (strcmp(argv[i], "--emit-model") == 0 && i + 1 < argc) {
      emit_model = argv[++i];
    } else if (strcmp(argv[i], "--emit-sund") == 0 && i + 1 < argc) {
      emit_sund = argv[++i];
    } else if (strcmp(argv[i], "--json-telem") == 0) {
      json_telem = 1;
    } else if (strcmp(argv[i], "--certified-only") == 0 || strcmp(argv[i], "--check-cert") == 0) {
      /* `certified` mode already gates UNSAT on cpc_check_sundance_core_bytes == 1. */
    } else if (argv[i][0] == '-') {
      fprintf(stderr, "ERROR: unknown option '%s'\n", argv[i]);
      return 2;
    } else if (!in_path) {
      in_path = argv[i];
    } else if (!mdl_in_path) {
      mdl_in_path = argv[i];
    } else {
      fprintf(stderr, "ERROR: unexpected argument '%s'\n", argv[i]);
      return 2;
    }
  }
  if (!in_path) {
    fprintf(stderr, "ERROR: missing input path\n");
    return 2;
  }
  if (work_mb < 4ULL) work_mb = 4ULL;
  if (out_mb < 2ULL) out_mb = 2ULL;

  if (strcmp(mode, "check-model") == 0) {
    if (!mdl_in_path) {
      fprintf(stderr, "ERROR: check-model requires <prob> <model>\n");
      return 2;
    }
    GuardArena prob = read_file_guarded(in_path);
    GuardArena mdl = read_file_guarded(mdl_in_path);
    GuardArena work = alloc_guarded((size_t)(work_mb * 1024ULL * 1024ULL));
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t mok = (mdl.len >= 4u && rd32_le(mdl.ptr, 0) == 0x4D564241u)
        ? sundance_validate_abv_model(
              (uint64_t)(uintptr_t)prob.ptr, (uint64_t)prob.len,
              (uint64_t)(uintptr_t)mdl.ptr, (uint64_t)mdl.len,
              (uint64_t)(uintptr_t)work.ptr, (uint64_t)work.len)
        : sundance_validate_model_bytes(
              (uint64_t)(uintptr_t)prob.ptr, (uint64_t)prob.len,
              (uint64_t)(uintptr_t)mdl.ptr, (uint64_t)mdl.len,
              (uint64_t)(uintptr_t)work.ptr, (uint64_t)work.len);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    if (json_telem) {
      printf("{\"mode\":\"check-model\",\"model_ok\":%" PRIu64 ",\"internal_ms\":%.3f}\n", mok, ms);
    } else {
      printf("model_ok=%" PRIu64 " internal_ms=%.3f\n", mok, ms);
    }
    free_guarded(&work); free_guarded(&mdl); free_guarded(&prob);
    return (mok == 1ULL) ? 0 : 1;
  }

  GuardArena inp = read_file_guarded(in_path);
  GuardArena work = alloc_guarded((size_t)(work_mb * 1024ULL * 1024ULL));

  if (strcmp(mode, "solve-only") == 0) {
    uint32_t eng = 0u, nn = 0u, na = 0u;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t rc = run_solve_only(inp.ptr, inp.len, query_idx, fuel32,
                                 work.ptr, work.len, &eng, &nn, &na);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    const char *vstr = (rc == 10ULL) ? "sat" : ((rc == 20ULL) ? "unsat" : "unknown");
    if (json_telem) {
      printf("{\"mode\":\"solve-only\",\"verdict\":\"%s\",\"rc\":%" PRIu64
             ",\"engine_id\":%u,\"n_nodes\":%u,\"n_asserts\":%u,\"internal_ms\":%.3f}\n",
             vstr, rc, eng, nn, na, ms);
    } else {
      printf("%s\n", vstr);
    }
    free_guarded(&work); free_guarded(&inp);
    return (int)rc;
  }

  GuardArena out = alloc_guarded((size_t)(out_mb * 1024ULL * 1024ULL));

  if (strcmp(mode, "solve-emit") == 0) {
    uint32_t eng = 0u, nn = 0u, na = 0u, nsteps = 0u;
    const uint8_t *pptr = NULL, *payptr = NULL;
    size_t plen = 0u, paylen = 0u;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t rc = run_solve_emit(inp.ptr, inp.len, query_idx, fuel32,
                                 out.ptr, out.len, work.ptr, work.len,
                                 &eng, &nn, &na, &pptr, &plen, &payptr, &paylen, &nsteps);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;

    if (pptr && plen > 0u && emit_prob) write_file_bytes(emit_prob, pptr, plen);
    if (rc == 20ULL && payptr && paylen > 0u && emit_cert) write_file_bytes(emit_cert, payptr, paylen);
    if (rc == 10ULL && payptr && paylen > 0u && emit_model) write_file_bytes(emit_model, payptr, paylen);

    uint64_t h = 0xcbf29ce484222325ULL;
    if (pptr && plen > 0u) h = fnv1a_bytes(h, pptr, plen);
    if (payptr && paylen > 0u) h = fnv1a_bytes(h, payptr, paylen);

    const char *vstr = (rc == 10ULL) ? "sat" : ((rc == 20ULL) ? "unsat" : "unknown");
    size_t cbytes = (rc == 20ULL) ? paylen : 0u;
    size_t mbytes = (rc == 10ULL) ? paylen : 0u;
    if (json_telem) {
      printf("{\"mode\":\"solve-emit\",\"verdict\":\"%s\",\"rc\":%" PRIu64
             ",\"engine_id\":%u,\"n_nodes\":%u,\"n_asserts\":%u,\"prob_bytes\":%zu,"
             "\"cert_bytes\":%zu,\"model_bytes\":%zu,\"cert_steps\":%u,"
             "\"internal_ms\":%.3f,\"telem_hash\":\"0x%016" PRIx64 "\"}\n",
             vstr, rc, eng, nn, na, plen, cbytes, mbytes, nsteps, ms, h);
    } else {
      printf("%s\n", vstr);
    }
    free_guarded(&out); free_guarded(&work); free_guarded(&inp);
    return (int)rc;
  }

  /* Default: `certified` mode (`sundance_solve_and_check` -> 64-byte `"SUND"` bundle). */
  uint64_t capped_out = (out.len > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : (uint64_t)out.len;
  uint64_t in_q = (uint64_t)inp.len | ((uint64_t)query_idx << 32);
  uint64_t out_f = capped_out | ((uint64_t)fuel32 << 32);
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  uint64_t rc = sundance_solve_and_check(
      (uint64_t)(uintptr_t)inp.ptr, in_q,
      (uint64_t)(uintptr_t)out.ptr, out_f,
      (uint64_t)(uintptr_t)work.ptr, (uint64_t)work.len);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;

  uint32_t eng = rd32_le(out.ptr, 12), flags = rd32_le(out.ptr, 16);
  uint32_t check_rc = rd32_le(out.ptr, 28), model_ok = rd32_le(out.ptr, 32);
  size_t poff = rd32_le(out.ptr, 36), plen = rd32_le(out.ptr, 40);
  size_t coff = rd32_le(out.ptr, 44), clen = rd32_le(out.ptr, 48);
  size_t moff = rd32_le(out.ptr, 52), mlen = rd32_le(out.ptr, 56);
  uint32_t nsteps = rd32_le(out.ptr, 60);

  if (plen > 0u && poff + plen <= out.len && emit_prob) write_file_bytes(emit_prob, out.ptr + poff, plen);
  if (clen > 0u && coff + clen <= out.len && emit_cert) write_file_bytes(emit_cert, out.ptr + coff, clen);
  if (mlen > 0u && moff + mlen <= out.len && emit_model) write_file_bytes(emit_model, out.ptr + moff, mlen);
  if (emit_sund) {
    size_t pe = plen ? poff + plen : 64u;
    size_t ce = clen ? coff + clen : pe;
    size_t me = mlen ? moff + mlen : ce;
    size_t tot = pe > ce ? (pe > me ? pe : me) : (ce > me ? ce : me);
    if (tot <= out.len) write_file_bytes(emit_sund, out.ptr, tot);
  }

  uint64_t h = fnv1a_bytes(0xcbf29ce484222325ULL, out.ptr, 64u);
  if (clen > 0u && coff + clen <= out.len) h = fnv1a_bytes(h, out.ptr + coff, clen);
  if (mlen > 0u && moff + mlen <= out.len) h = fnv1a_bytes(h, out.ptr + moff, mlen);

  const char *vstr = (rc == 10ULL) ? "sat" : ((rc == 20ULL) ? "unsat" : "unknown");
  if (json_telem) {
    printf("{\"mode\":\"certified\",\"verdict\":\"%s\",\"rc\":%" PRIu64
           ",\"engine_id\":%u,\"flags\":%u,\"check_rc\":%u,\"model_ok\":%u,"
           "\"prob_bytes\":%zu,\"cert_bytes\":%zu,\"model_bytes\":%zu,\"cert_steps\":%u,"
           "\"internal_ms\":%.3f,\"telem_hash\":\"0x%016" PRIx64 "\"}\n",
           vstr, rc, eng, flags, check_rc, model_ok, plen, clen, mlen, nsteps, ms, h);
  } else {
    printf("%s\n", vstr);
  }
  free_guarded(&out); free_guarded(&work); free_guarded(&inp);
  return (int)rc;
}
"""

_HDR_RE = re.compile(r'(?:c0_header!|cpp0_header!)\s+"([^"]+)"\s+"((?:\\.|[^"\\])*)"', re.S)
_BLK_RE = re.compile(
    r'(?:sundance_c0!|grind_c0!|alloc_c0!|bi_c0!|br_c0!|bitblast_c0!|rt_r1_c0!|cpp0_decl!|cpp0!)'
    r'(?:\s*\([^)]*\))?\s+([A-Za-z0-9_]+)\s+"((?:\\.|[^"\\])*)"',
    re.S,
)

SUNDANCE_SRC_LEAN_FILES: list[str] = [
    "LeanQbe/T/Examples/Sundance/Src/Header.lean",
    "LeanQbe/T/Examples/Sundance/Src/Arena.lean",
    "LeanQbe/T/Examples/Sundance/Src/Parser.lean",
    "LeanQbe/T/Examples/Sundance/Src/Cnf.lean",
    "LeanQbe/T/Examples/Sundance/Src/BvLower.lean",
    "LeanQbe/T/Examples/Sundance/Src/BvPolyEmit.lean",
    "LeanQbe/T/Examples/Sundance/Src/KissatLrat.lean",
    "LeanQbe/T/Examples/Sundance/Src/KissatBridgeBase.lean",
    "LeanQbe/T/Examples/Sundance/Src/KissatBridge.lean",
    "LeanQbe/T/Examples/Sundance/Src/Egraph.lean",
    "LeanQbe/T/Examples/Sundance/Src/ProofForest.lean",
    "LeanQbe/T/Examples/Sundance/Src/Ematch.lean",
    "LeanQbe/T/Examples/Sundance/Src/DtQuant.lean",
    "LeanQbe/T/Examples/Sundance/Src/ArrayTheory.lean",
    "LeanQbe/T/Examples/Sundance/Src/BvTheoryElim.lean",
    "LeanQbe/T/Examples/Sundance/Src/CdclTBase.lean",
    "LeanQbe/T/Examples/Sundance/Src/CdclT.lean",
    "LeanQbe/T/Examples/Sundance/Src/LiraTableau.lean",
    "LeanQbe/T/Examples/Sundance/Src/LraSimplex.lean",
    "LeanQbe/T/Examples/Sundance/Src/LiraBb.lean",
    "LeanQbe/T/Examples/Sundance/Src/FarkasEmit.lean",
    "LeanQbe/T/Examples/Sundance/Src/LiraSmt2Base.lean",
    "LeanQbe/T/Examples/Sundance/Src/LiraSmt2.lean",
    "LeanQbe/T/Examples/Sundance/Src/NopCombineBase.lean",
    "LeanQbe/T/Examples/Sundance/Src/NopCombine.lean",
    "LeanQbe/T/Examples/Sundance/Src/Driver.lean",
]

BITBLAST_CORE_LEAN_FILES: list[str] = [
    "LeanQbe/T/Examples/Bitblast/Src/Header.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Validate.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Aig.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Tseitin.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsCore.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsShiftMul.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Driver.lean",
]


def _unesc(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def extract_sundance_c0_sources(
    root: pathlib.Path, work_dir: pathlib.Path, checker: str = "checkcore"
) -> dict[str, Any]:
    """Extract all C0 and C0++ TUs for `checkCoreExtMod` (or legacy `sundanceCheckModule`) + `sundanceSolverMod`."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    ext_dir = work_dir / f"sundance_ext_{checker}"
    inc_dir = ext_dir / "inc"
    ks_dir = ext_dir / "kissat_split"
    inc_dir.mkdir(parents=True, exist_ok=True)

    if checker == "checkcore":
        chk_inc, chk_c_srcs = prof.extract_checkcore_ext_c0(root, ext_dir)
    else:
        chk_inc, chk_c_srcs = prof.extract_sundance_check_c0(root, ext_dir)
    for hp in chk_inc.glob("*.h"):
        shutil.copy2(hp, inc_dir / hp.name)

    if not (ks_dir / "kissat_common.h").is_file():
        prof._run([
            sys.executable, "-B", str(root / "bench/kissat/extract_c0_direct.py"),
            "--target", "fidelity", "--split-dir", str(ks_dir),
        ])

    header_sources = [
        "LeanQbe/T/Std/Alloc/Src/Header.lean",
        "LeanQbe/T/Std/BigNum/Src/BigInt.lean",
        *BITBLAST_CORE_LEAN_FILES,
        *SUNDANCE_SRC_LEAN_FILES,
    ]
    for rel in header_sources:
        txt = (root / rel).read_text(encoding="utf-8")
        for hm in _HDR_RE.finditer(txt):
            hname = hm.group(1)
            hbody = _unesc(hm.group(2))
            if hname.endswith(".hpp"):
                # `cpp0.h` already declares `c0_calloc(void *, ...)` / `c0_free(void *, ...)`.
                hbody = re.sub(
                    r"^\s*(?:u64\s+c0_calloc|void\s+c0_free)\s*\(C0Heap\s*\*[^;]+;\s*$",
                    "",
                    hbody,
                    flags=re.M,
                )
            (inc_dir / hname).write_text(f"#pragma once\n{hbody}\n", encoding="utf-8")

    def _dump_tu(rel_files: list[str], dest: pathlib.Path, *, is_cpp: bool = False) -> pathlib.Path:
        if not dest.is_file():
            parts = ['#include "cpp0.h"\n' if is_cpp else '#include "c0.h"\n']
            for rel in rel_files:
                txt = (root / rel).read_text(encoding="utf-8")
                for bm in _BLK_RE.finditer(txt):
                    parts.append(f"/* {rel}:{bm.group(1)} */\n{_unesc(bm.group(2))}\n")
            dest.write_text("\n".join(parts), encoding="utf-8")
        return dest

    alloc_c = _dump_tu(
        ["LeanQbe/T/Std/Alloc/Src/PageBuddy.lean", "LeanQbe/T/Std/Alloc/Src/Slab.lean"],
        ext_dir / "sundance_alloc.c",
    )
    stdbn_c = _dump_tu(
        ["LeanQbe/T/Std/BigNum/Src/BigInt.lean", "LeanQbe/T/Std/BigNum/Src/BigRat.lean"],
        ext_dir / "sundance_std_bn.c",
    )
    bb_c = _dump_tu(BITBLAST_CORE_LEAN_FILES, ext_dir / "sundance_bb.c")

    cpp_srcs: list[pathlib.Path] = []
    for rel in SUNDANCE_SRC_LEAN_FILES:
        stem = pathlib.Path(rel).stem
        cpp_srcs.append(_dump_tu([rel], ext_dir / f"sun_src_{stem}.cpp", is_cpp=True))

    chk_cli_c = ext_dir / "sundance_chk_cli.c"
    if not chk_cli_c.is_file():
        chk_cli_c.write_text(SUNDANCE_CHK_CLI_C, encoding="utf-8")
    sol_cli_c = ext_dir / "sundance_cli.c"
    if not sol_cli_c.is_file():
        sol_cli_c.write_text(SUNDANCE_SOLVER_CLI_C, encoding="utf-8")

    if checker == "checkcore":
        # `checkcore_ext_bn.c` already supplies all 10 `liaBnPrims` functions (strict superset).
        sol_c_srcs = [*chk_c_srcs, alloc_c, stdbn_c, bb_c]
    else:
        # Legacy checker BigNum only has 7 `bn_*` fns; solver needs `bn_add_one` and `bn_sub`.
        sol_bn_c = prof._extract_bn_c0(
            root,
            {
                "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp",
                "bn_add", "bn_add_one", "bn_sub", "bn_mul",
            },
            ext_dir / "sundance_sol_bn.c",
        )
        sol_c_srcs = [
            chk_c_srcs[0],  # lrat_bytes_c.c
            sol_bn_c,
            chk_c_srcs[2],  # sundance_chk_sub.c
            chk_c_srcs[3],  # sundance_chk_core.c
            alloc_c,
            stdbn_c,
            bb_c,
        ]
    return {
        "inc_dir": inc_dir,
        "ks_dir": ks_dir,
        "ks_srcs": sorted(ks_dir.glob("src_*.c")),
        "chk_c_srcs": chk_c_srcs,
        "sol_c_srcs": sol_c_srcs,
        "sol_cpp_srcs": cpp_srcs,
        "chk_cli_c": chk_cli_c,
        "sol_cli_c": sol_cli_c,
    }


_CHK_KEEP_OUT_OF_LINE: tuple[str, ...] = (
    "cpc_check_sub_lia_cutsat",
    "cpc_check_sub_crp",
    "cpc_check_sub_ac",
    "cpc_check_sub_bvp",
    "cpc_check_sub_lrat",
    "cpc_check_sub_cc",
    "cpc_check_sub_art",
    "cpc_check_array",
)
_SOL_KEEP_OUT_OF_LINE: tuple[str, ...] = (
    "lira_tab_ensure_merge",
    "lira_ensure_bipool",
    "grow_arr",
    "c0_realloc",
    "eg_backtrack",
)


def _lean_str_list(items: tuple[str, ...]) -> str:
    return "[" + ", ".join(f'"{s}"' for s in items) + "]"


def _build_emit_sundance_lean_source(arch: str, checker: str = "checkcore") -> str:
    """Build Lean source for `EmitSundance_<checker>_<arch>.lean`."""
    if arch not in ("x86_64", "aarch64"):
        raise ValueError(f"Unsupported arch '{arch}' (expected x86_64|aarch64)")
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")

    isa_mod = "LeanQbe.T.Amd64.Isa" if arch == "x86_64" else "LeanQbe.T.Arm64.Isa"
    pr_mod = "LeanQbe.T.Amd64.PrintATTAlign" if arch == "x86_64" else "LeanQbe.T.Arm64.PrintAlign"
    arch_ns = "LeanQbe.T.Amd64" if arch == "x86_64" else "LeanQbe.T.Arm64"
    isa_expr = "x64Isa" if arch == "x86_64" else "armIsa"
    legal_expr = "x64LegalTarget" if arch == "x86_64" else "armLegalTarget"
    aligned_fn = "toATTAligned" if arch == "x86_64" else '(fun c => ".p2align 2\\n" ++ toAsmAligned c)'
    unaligned_fn = (
        "toATTWithAlign none c (some entryAlignDirective) none"
        if arch == "x86_64"
        else '".p2align 2\\n" ++ toAsmWithAlign none c (some entryAlignDirective)'
    )
    is_arm = "true" if arch == "aarch64" else "false"

    if checker == "checkcore":
        chk_imp = "import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"
        chk_open = "open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia (checkCoreExtMod)"
        chk_keep_lit = _lean_str_list(_CHK_KEEP_OUT_OF_LINE)
        sol_keep_lit = _lean_str_list((*_SOL_KEEP_OUT_OF_LINE, *_CHK_KEEP_OUT_OF_LINE))
        chk_block = f"""  let chkPol : InlinePolicy := {{
    InlinePolicy.generic with
    keepOutOfLine := {chk_keep_lit}
  }}
  let chkFns := (checkCoreExtMod.optInlinePolicy chkPol).fns
  emitParallel cfg alignFlag "CheckCoreExt" s!"{{outDir}}/sundance_chk_qbe.s" nw chkFns"""
    else:
        chk_imp = "import LeanQbe.T.Examples.Sundance.Check.Full"
        chk_open = "open LeanQbe.T.Examples.Sundance.Check"
        sol_keep_lit = _lean_str_list(_SOL_KEEP_OUT_OF_LINE)
        chk_block = """  let chkFns := (sundanceCheckModule.optInlinePolicy InlinePolicy.generic).fns
  emitParallel cfg alignFlag "SundanceCheck" s!"{outDir}/sundance_chk_qbe.s" nw chkFns"""

    main_body = f"""{chk_block}
  let solMod : Module := sundanceSolverMod
  let bigNames := solMod.fns.filterMap fun f =>
    if f.as.length > 6 then some f.name else none
  let abiPol : InlinePolicy := {{
    budget := fun s => if bigNames.contains s then 1000000 else 0
  }}
  let abiMod : Module := {{
    fns := (solMod.optInlinePolicy abiPol).fns.filter (fun f => f.as.length <= 6)
    externs := []
    exits := []
  }}
  let solPol : InlinePolicy := {{
    InlinePolicy.generic with
    keepOutOfLine := {sol_keep_lit}
  }}
  let solFns := (abiMod.optInlinePolicy solPol).fns.map (prepareArchFn {is_arm})
  emitParallel cfg alignFlag "SundanceSolver" s!"{{outDir}}/sundance_solver_qbe.s" nw solFns"""

    return "\n".join([
        "import LeanQbe.T.MainInline",
        "import LeanQbe.T.Driver",
        f"import {isa_mod}",
        f"import {pr_mod}",
        chk_imp,
        "import LeanQbe.T.Examples.Sundance.Src.Driver",
        "",
        "set_option autoImplicit false",
        "",
        f"open LeanQbe.T {arch_ns}",
        chk_open,
        "open LeanQbe.T.Examples.Sundance.Src.Driver",
        "",
        """mutual
private def lowerPopcnt64Expr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ ⟨.popcnt 64, (a, ())⟩ k =>
    .let_ (op2 (.lshr i64) a (.imm 1#64)) fun (s1, ()) =>
    .let_ (op2 (.and i64) (.var s1) (.imm 0x5555555555555555#64)) fun (m1, ()) =>
    .let_ (op2 (.sub i64) a (.var m1)) fun (x1, ()) =>
    .let_ (op2 (.and i64) (.var x1) (.imm 0x3333333333333333#64)) fun (l2, ()) =>
    .let_ (op2 (.lshr i64) (.var x1) (.imm 2#64)) fun (s2, ()) =>
    .let_ (op2 (.and i64) (.var s2) (.imm 0x3333333333333333#64)) fun (r2, ()) =>
    .let_ (op2 (.add i64) (.var l2) (.var r2)) fun (x2, ()) =>
    .let_ (op2 (.lshr i64) (.var x2) (.imm 4#64)) fun (s3, ()) =>
    .let_ (op2 (.add i64) (.var x2) (.var s3)) fun (a3, ()) =>
    .let_ (op2 (.and i64) (.var a3) (.imm 0x0F0F0F0F0F0F0F0F#64)) fun (x3, ()) =>
    .let_ (op2 (.mul i64) (.var x3) (.imm 0x0101010101010101#64)) fun (p4, ()) =>
    .let_ (op2 (.lshr i64) (.var p4) (.imm 56#64)) fun (res, ()) =>
    lowerPopcnt64Expr (k (res, ()))
  | .let_ op k => .let_ op fun xs => lowerPopcnt64Expr (k xs)
  | .load t a k => .load t a fun v => lowerPopcnt64Expr (k v)
  | .store v a k => .store v a (lowerPopcnt64Expr k)
  | .call f args k => .call f args fun xs => lowerPopcnt64Expr (k xs)
  | .jnz c t e => .jnz c (lowerPopcnt64Expr t) (lowerPopcnt64Expr e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
    .group (fun ls => lowerPopcnt64Blocks (bodies ls)) (fun ls => lowerPopcnt64Expr (k ls))
  | .roAddr sym k => .roAddr sym fun p => lowerPopcnt64Expr (k p)
  | .callTable tbl idx args k => .callTable tbl idx args fun xs => lowerPopcnt64Expr (k xs)
  | .stackalloc sz al body k =>
    .stackalloc sz al (fun p done => lowerPopcnt64Expr (body p done))
      (fun xs => lowerPopcnt64Expr (k xs))

private def lowerPopcnt64Blocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => lowerPopcnt64Expr (b xs)) (lowerPopcnt64Blocks bs)
end

private def prepareArchFn (isArm64 : Bool) (fn : Fn) : Fn :=
  if isArm64 && (fn.name == "c0_slab_alloc" || fn.name == "c0_slab_free") then
    { fn with body := fun V L xs => lowerPopcnt64Expr (fn.body V L xs) }
  else fn
""",
        f"""private def emitParallel (cfg : OptConfig) (alignFlag label outPath : String)
    (nWorkers : Nat) (fns : List Fn) : IO Unit := do
  let t0 ← IO.monoMsNow
  let arr := fns.toArray
  let total := arr.size
  let w := Nat.max 1 (Nat.min nWorkers (Nat.max 1 total))
  let pr := if alignFlag == "no-loop-align" then
    (fun c => ({unaligned_fn}) ++ "\\n")
  else
    (fun c => ({aligned_fn} c) ++ "\\n")
  let mut tasks : Array (Task (Except IO.Error (Except String (Array (Nat × String))))) := #[]
  for wi in [0:w] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut out : Array (Nat × String) := #[]
      let mut idx := wi
      while h : idx < total do
        let fn := arr[idx]
        -- Giant SMT-LIB parser/op `if/else` switch ladders blow up `lateOpt`.
        let fnCfg := if fn.size > 4000 || fn.name == "sundance__build_bv_op" ||
            fn.name == "sundance__is_benign_opt" || fn.name == "sundance__handle_set_option" ||
            fn.name == "sundance__parse_command" then
          {{ cfg with enableLate := false }}
        else cfg
        let compiled := match Driver.compileFnFlatWith fnCfg {isa_expr} {legal_expr} fn with
          | .ok dirs => Except.ok dirs
          | .error _ =>
            Driver.compileFnFlatWith {{ fnCfg with enableLate := !fnCfg.enableLate }} {isa_expr} {legal_expr} fn
        match compiled with
        | .ok dirs => out := out.push (idx, pr dirs)
        | .error e => return (.error e : Except String (Array (Nat × String)))
        idx := idx + w
      return (.ok out : Except String (Array (Nat × String)))
    tasks := tasks.push t
  let mut ordered : Array String := Array.replicate total ""
  for t in tasks do
    match ← IO.wait t with
    | .error ioe => throw ioe
    | .ok (.error ce) => throw (IO.userError s!"compileFnFlat {arch}/{{label}}: {{ce}}")
    | .ok (.ok pairs) =>
      for (idx, s) in pairs do
        ordered := ordered.set! idx s
  let header := ".text\\n" ++ String.join (fns.map fun f => s!".globl {{f.name}}\\n")
  IO.FS.writeFile outPath (header ++ String.join ordered.toList)
  IO.println s!"  emitted {arch}/{{label}} ({{total}} fns, {{tasks.size}} workers) in {{(← IO.monoMsNow) - t0}} ms"

def main (args : List String) : IO Unit := do
  let [optSpec, alignFlag, workersStr, outDir] := args
    | throw (IO.userError "usage: EmitSundance <optSpec> <align> <workers> <outDir>")
  let cfg ← if optSpec == "default" then pure {{}} else
    match Driver.parseOptFlags {{}} optSpec with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  let nw := workersStr.toNat?.getD 32
{main_body}
""",
    ])


def emit_sundance_leanqbe_asm(
    root: pathlib.Path,
    arches: list[str],
    work_dir: pathlib.Path,
    jobs: int,
    opt_flags: str = "",
    no_loop_align: bool = False,
    emit_bin_cache: pathlib.Path | None = None,
    skip_build: bool = False,
    checker: str = "checkcore",
) -> dict[str, dict[str, pathlib.Path]]:
    """Emit parallel LeanQbe `.s` assembly for `checkCoreExtMod` (or legacy `sundanceCheckModule`) + `sundanceSolverMod`."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    qbe_dir = work_dir / "sundance_qbe_asm" / checker
    emit_obj_dir = work_dir / "sundance_emit_obj"
    qbe_dir.mkdir(parents=True, exist_ok=True)
    emit_obj_dir.mkdir(parents=True, exist_ok=True)

    chk_mod_target = (
        "LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"
        if checker == "checkcore"
        else "LeanQbe.T.Examples.Sundance.Check.Full"
    )
    targets = [
        "LeanQbe.T.MainInline",
        "LeanQbe.T.Driver",
        chk_mod_target,
        "LeanQbe.T.Examples.Sundance.Src.Driver",
    ]
    for arch in arches:
        targets.extend(prof.ARCH_MODS[arch])
    targets = list(dict.fromkeys(targets))

    if not skip_build:
        subprocess.run(
            ["bash", str(root / "scripts/beam_bounded.sh"), "stop"],
            cwd=str(root), stdin=subprocess.DEVNULL, capture_output=True, check=False,
        )
        prof._run(
            [
                "env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
                "bash", str(root / "scripts/build_bounded.sh"),
                "-j", str(min(12, max(1, jobs))), "-m", "24G", "-t", "1200", "--wfail",
                *targets,
            ],
            cwd=root,
            timeout=1200.0,
        )

    out: dict[str, dict[str, pathlib.Path]] = {a: {} for a in arches}
    for arch in arches:
        arch_dir = qbe_dir / arch
        arch_dir.mkdir(parents=True, exist_ok=True)
        chk_s = arch_dir / "sundance_chk_qbe.s"
        sol_s = arch_dir / "sundance_solver_qbe.s"
        if chk_s.is_file() and sol_s.is_file():
            out[arch] = {"chk": chk_s, "solver": sol_s}
            continue

        if emit_bin_cache is not None:
            emit_bin = emit_bin_cache.parent / f"{emit_bin_cache.name}_{checker}_{arch}"
        else:
            emit_bin = work_dir / "bin" / f"EmitSundance_{checker}_{arch}"
        emit_bin.parent.mkdir(parents=True, exist_ok=True)

        if not emit_bin.is_file():
            emit_lean = work_dir / f"EmitSundance_{checker}_{arch}.lean"
            emit_src = _build_emit_sundance_lean_source(arch, checker=checker)
            emit_lean.write_text(emit_src, encoding="utf-8")
            link_native.link_executables(
                root,
                emit_bin.parent,
                [(emit_bin.name, str(emit_lean))],
                obj_dir=emit_obj_dir,
                skip_build=skip_build,
                use_build_bounded=True,
                jobs=min(12, max(1, jobs)),
            )

        prof._run([
            str(emit_bin),
            opt_flags or "default",
            "no-loop-align" if no_loop_align else "align",
            str(max(1, min(32, jobs))),
            str(arch_dir),
        ], cwd=root, timeout=1200.0)
        out[arch] = {"chk": chk_s, "solver": sol_s}
    return out


REF_LAUNCHER_STUB_C = r"""#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#ifndef REF_LD_NAME
#error "REF_LD_NAME must be defined"
#endif
#ifndef REF_ELF_NAME
#error "REF_ELF_NAME must be defined"
#endif

int main(int argc, char **argv) {
  char exe[4096], ld_path[4352], lib_dir[4352], elf_path[4352];
  ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
  if (n <= 0 || (size_t)n >= sizeof(exe)) {
    perror("readlink");
    return 127;
  }
  exe[n] = '\0';
  for (int i = 0; i < 2; i++) {
    char *slash = strrchr(exe, '/');
    if (!slash) return 127;
    *slash = '\0';
  }
  if (snprintf(ld_path, sizeof(ld_path), "%s/ref/lib/%s", exe, REF_LD_NAME) >= (int)sizeof(ld_path) ||
      snprintf(lib_dir, sizeof(lib_dir), "%s/ref/lib", exe) >= (int)sizeof(lib_dir) ||
      snprintf(elf_path, sizeof(elf_path), "%s/ref/bin/%s", exe, REF_ELF_NAME) >= (int)sizeof(elf_path)) {
    fprintf(stderr, "path overflow\n");
    return 127;
  }
  unsetenv("LD_PRELOAD");
  unsetenv("LD_LIBRARY_PATH");
  int extra = (argc > 1) ? (argc - 1) : 0;
  char **nargv = (char **)calloc((size_t)extra + 8u, sizeof(char *));
  if (!nargv) return 127;
  static char a_lp[] = "--library-path", a_ir[] = "--inhibit-rpath", a_em[] = "", a_ic[] = "--inhibit-cache";
  nargv[0] = ld_path; nargv[1] = a_lp; nargv[2] = lib_dir;
  nargv[3] = a_ir;    nargv[4] = a_em; nargv[5] = a_ic;
  nargv[6] = elf_path;
  for (int i = 1; i < argc; i++) nargv[6 + i] = argv[i];
  nargv[7 + extra] = NULL;
  execv(ld_path, nargv);
  perror("execv");
  return 127;
}
"""


def _compile_static_c99_bin(
    arch: str,
    cc_bin: str,
    base_link_cmd: list[str],
    src_path: pathlib.Path,
    out_bin: pathlib.Path,
    *,
    extra_cflags: list[str] | None = None,
    cc_override: str | None = None,
    label: str | None = None,
) -> dict[str, Any]:
    """Compile a standalone static C99 ELF64 binary (`0` `PT_INTERP`, `0` `PT_DYNAMIC`)."""
    c_flags = [
        "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
        "-Wno-unused-command-line-argument", *(extra_cflags or ()),
    ]
    attempts: list[list[str]] = []
    if cc_override:
        attempts.append([cc_override, *c_flags, "-static"])
    elif arch == "x86_64":
        gcc_hit = shutil.which("gcc")
        if gcc_hit:
            attempts.append([gcc_hit, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", *(extra_cflags or ()), "-static"])
        attempts.append([*base_link_cmd, *c_flags])
    else:
        attempts.append([*base_link_cmd, *c_flags])
        attempts.append([cc_bin, *c_flags, "-static"])

    out_bin.parent.mkdir(parents=True, exist_ok=True)
    last_err = ""
    for cmd in attempts:
        res = subprocess.run(
            [*cmd, str(src_path), "-o", str(out_bin)],
            capture_output=True, text=True, check=False,
        )
        if res.returncode == 0:
            try:
                return verify_static_binary(out_bin, arch)
            except RuntimeError as exc:
                last_err = str(exc)
                continue
        last_err = res.stderr or res.stdout
    raise RuntimeError(f"Failed compiling static {label or out_bin.name} for {arch}: {last_err}")


def compile_remote_sundance_runner(
    root: pathlib.Path,
    arch: str,
    cc_bin: str,
    base_link_cmd: list[str],
    out_bin: pathlib.Path,
    runner_cc_override: str | None = None,
) -> dict[str, Any]:
    """Compile `bench/sundance/remote_sundance_runner.c` statically (`0` `PT_INTERP`)."""
    runner_src = root / "bench/sundance/remote_sundance_runner.c"
    if not runner_src.is_file():
        raise FileNotFoundError(f"Missing {runner_src}")
    return _compile_static_c99_bin(
        arch, cc_bin, base_link_cmd, runner_src, out_bin,
        cc_override=runner_cc_override, label="remote_sundance_runner",
    )


def _resolve_arch_subdir(base_dir: pathlib.Path, arch: str, direct_probes: tuple[str, ...]) -> pathlib.Path:
    if not any((base_dir / p).exists() for p in direct_probes) and (base_dir / arch).is_dir():
        return base_dir / arch
    return base_dir


EXTERNAL_SOLVERS: tuple[str, ...] = ("z3", "cvc5", "bitwuzla", "sundance_upstream")


def stage_external_solvers(
    arch: str,
    out_dir: pathlib.Path,
    external_dir: pathlib.Path,
    *,
    ref_libs_dir: pathlib.Path | None = None,
    cc_bin: str | None = None,
    base_link_cmd: list[str] | None = None,
    runner_cc_override: str | None = None,
    work_dir: pathlib.Path | None = None,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Stage external reference solvers (`z3`, `cvc5`, `bitwuzla`, `sundance_upstream`) into `out_dir`.

    Static ELFs (e.g. `cvc5`) are copied directly into `bin/`. Dynamically linked
    ELFs (e.g. `z3`, `bitwuzla`, `sundance_upstream`) are staged under `ref/{bin,lib}`
    with their closed shared-library closure and launched via a static C99 stub in `bin/`.
    """
    eff_ext_dir = _resolve_arch_subdir(external_dir, arch, EXTERNAL_SOLVERS)
    if not eff_ext_dir.is_dir():
        raise FileNotFoundError(f"External solver directory not found for {arch}: {eff_ext_dir}")

    bin_dir = out_dir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    ref_dir = out_dir / "ref"

    binaries: dict[str, dict[str, Any]] = {}
    dynamic_solvers: list[tuple[str, pathlib.Path]] = []
    for ext_name in EXTERNAL_SOLVERS:
        cand = eff_ext_dir / ext_name
        if not (cand.is_file() and os.access(cand, os.X_OK)):
            continue
        info = inspect_elf_static(cand)
        if info["elf_arch"] != arch:
            raise RuntimeError(f"{cand}: ELF arch '{info['elf_arch']}' != target '{arch}'")
        if not info["has_pt_interp"] and not info["has_pt_dynamic"]:
            dst = bin_dir / ext_name
            shutil.copy2(cand, dst)
            dst.chmod(0o755)
            binaries[ext_name] = verify_static_binary(dst, arch)
        else:
            dynamic_solvers.append((ext_name, cand))

    if not dynamic_solvers:
        if ref_dir.exists():
            shutil.rmtree(ref_dir)
        return binaries, [n for n in EXTERNAL_SOLVERS if n in binaries]

    if ref_libs_dir is not None:
        eff_ref_libs = _resolve_arch_subdir(ref_libs_dir, arch, (REF_LD_NAME[arch], "libc.so.6"))
    else:
        eff_ref_libs = eff_ext_dir.parent / "ref_libs" / arch
    if not eff_ref_libs.is_dir():
        raise FileNotFoundError(
            f"Missing ref_libs directory for dynamic external solvers ({arch}): {eff_ref_libs}"
        )

    if ref_dir.exists():
        shutil.rmtree(ref_dir)
    ref_bin_dir = ref_dir / "bin"
    ref_lib_dir = ref_dir / "lib"
    ref_bin_dir.mkdir(parents=True, exist_ok=True)
    ref_lib_dir.mkdir(parents=True, exist_ok=True)

    ld_name = REF_LD_NAME[arch]
    queue: deque[str] = deque([ld_name])
    seen_libs: set[str] = set()
    for ext_name, cand in dynamic_solvers:
        elf_dst = ref_bin_dir / f"{ext_name}.elf"
        shutil.copy2(cand, elf_dst)
        elf_dst.chmod(0o755)
        e_arch, deps = inspect_elf_needed(elf_dst)
        if e_arch != arch:
            raise RuntimeError(f"{elf_dst}: ELF arch '{e_arch}' != target '{arch}'")
        for dep in deps:
            queue.append(dep)

    while queue:
        soname = queue.popleft()
        if soname in seen_libs:
            continue
        seen_libs.add(soname)
        src_lib = eff_ref_libs / soname
        if not src_lib.is_file():
            raise FileNotFoundError(
                f"Missing required shared library '{soname}' for {arch} in {eff_ref_libs}"
            )
        dst_lib = ref_lib_dir / soname
        shutil.copy2(src_lib.resolve(), dst_lib)
        dst_lib.chmod(0o755)
        l_arch, l_deps = inspect_elf_needed(dst_lib)
        if l_arch != arch:
            raise RuntimeError(f"{src_lib}: ELF arch '{l_arch}' != target '{arch}'")
        for dep in l_deps:
            if dep not in seen_libs:
                queue.append(dep)

    ctx = (
        contextlib.nullcontext(str(work_dir.resolve()))
        if work_dir is not None
        else tempfile.TemporaryDirectory(prefix=f"ref_stub_{arch}_")
    )
    with ctx as wdir_str:
        wdir = pathlib.Path(wdir_str)
        wdir.mkdir(parents=True, exist_ok=True)
        eff_cc = cc_bin or stg8.resolve_cc_for_arch(arch)
        eff_link = base_link_cmd or stg8.probe_static_linker(eff_cc, arch, wdir)[0]
        stub_src = wdir / "ref_launcher_stub.c"
        if not stub_src.is_file():
            stub_src.write_text(REF_LAUNCHER_STUB_C, encoding="utf-8")
        for ext_name, _ in dynamic_solvers:
            elf_name = f"{ext_name}.elf"
            stub_out = bin_dir / ext_name
            binfo = _compile_static_c99_bin(
                arch, eff_cc, eff_link, stub_src, stub_out,
                extra_cflags=[f'-DREF_LD_NAME="{ld_name}"', f'-DREF_ELF_NAME="{elf_name}"'],
                cc_override=runner_cc_override, label=f"ref_stub({ext_name})",
            )
            binfo["ref_elf"] = f"ref/bin/{elf_name}"
            binaries[ext_name] = binfo

    ref_errs = validate_ref_dir(ref_dir, arch)
    if ref_errs:
        raise RuntimeError(f"Ref runtime closure check failed for {arch}:\n  " + "\n  ".join(ref_errs))
    return binaries, [n for n in EXTERNAL_SOLVERS if n in binaries]


def stage_sundance_corpus(
    root: pathlib.Path,
    tier: str,
    out_dir: pathlib.Path,
    limit: int = 0,
) -> list[dict[str, str]]:
    """Materialize benchmark corpus for `tier` (`dev` | `micro` | `smoke` | `heldout`)."""
    import curate_smtlib as cur  # type: ignore
    import gen_micro_suite as gms  # type: ignore

    rows: list[dict[str, str]] = []
    if tier in ("dev", "smoke", "heldout"):
        if tier == "heldout":
            entries = cur.build_split_manifest("held-out")
        else:
            dev_manifest = json.loads(
                (root / "bench/sundance/manifest_dev.json").read_text(encoding="utf-8")
            )
            entries = list(dev_manifest["entries"])
            if tier == "smoke":
                # Pick 1 SAT + 1 UNSAT from first 6 theories (12 smt2 instances).
                picked: list[dict[str, Any]] = []
                seen_pair: set[tuple[str, str]] = set()
                for ent in entries:
                    key = (str(ent["theory"]), str(ent["expected_status"]))
                    if key not in seen_pair and len(seen_pair) < 12:
                        seen_pair.add(key)
                        picked.append(ent)
                entries = picked
        if limit > 0:
            entries = entries[:limit]

        for ent in entries:
            rel = f"smt2/{ent['rel_path']}"
            dst = out_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            smt2_txt = cur.materialize_entry(ent)
            smt2_bytes = smt2_txt.encode("utf-8")
            sha = hashlib.sha256(smt2_bytes).hexdigest()
            if ent.get("smt2_sha256") and sha != ent["smt2_sha256"]:
                raise RuntimeError(f"SHA-256 mismatch materializing {ent['id']}: {sha} != {ent['smt2_sha256']}")
            dst.write_bytes(smt2_bytes)
            rows.append({
                "id": str(ent["id"]),
                "theory": str(ent["theory"]),
                "kind": "smt2",
                "rel_path": rel,
                "sha256": sha,
                "expected": str(ent["expected_status"]),
                "cert_rel": "-",
            })

    # Add micro curves (`31` solver `.smt2` + `4` post-S4-09 verified `cpc1_chk` pairs).
    valid_cpc1_ids = {"micro_chk_lrat_64", "micro_chk_lrat_512", "micro_chk_dt", "micro_chk_quant"}
    if tier in ("micro", "dev", "smoke"):
        all_micro = gms.generate_micro_suite()
        if tier in ("dev", "smoke"):
            micro_cases = [c for c in all_micro if c.case_id in valid_cpc1_ids]
        else:
            micro_cases = [
                c for c in all_micro
                if c.prob_bytes is None or c.case_id in valid_cpc1_ids
            ]
        if limit > 0 and tier == "micro":
            micro_cases = micro_cases[:limit]

        for mc in micro_cases:
            if mc.prob_bytes is not None and mc.cert_bytes is not None:
                prob_bytes = mc.prob_bytes
                # `fuzz_cert_adversarial.quant_inst` encodes literal 0 as `INT_POS` with `a1=1, lit[0]=0`;
                # `CheckCore.Validate` enforces canonical zero (`a1=0`) so normalize node 3 here.
                if mc.case_id == "micro_chk_quant" and len(prob_bytes) >= 184:
                    pb_arr = bytearray(prob_bytes)
                    if pb_arr[176:184] == b"\x00\x00\x00\x00\x01\x00\x00\x00":
                        pb_arr[180:184] = b"\x00\x00\x00\x00"
                        prob_bytes = bytes(pb_arr)
                p_rel = f"micro/{mc.case_id}.prob"
                c_rel = f"micro/{mc.case_id}.cert"
                (out_dir / p_rel).parent.mkdir(parents=True, exist_ok=True)
                (out_dir / p_rel).write_bytes(prob_bytes)
                (out_dir / c_rel).write_bytes(mc.cert_bytes)
                rows.append({
                    "id": mc.case_id,
                    "theory": mc.theory,
                    "kind": "cpc1_chk",
                    "rel_path": p_rel,
                    "sha256": hashlib.sha256(prob_bytes).hexdigest(),
                    "expected": mc.expected_status,
                    "cert_rel": c_rel,
                })
            else:
                s_rel = f"micro/{mc.case_id}.smt2"
                (out_dir / s_rel).parent.mkdir(parents=True, exist_ok=True)
                s_bytes = mc.smt2.encode("utf-8")
                (out_dir / s_rel).write_bytes(s_bytes)
                rows.append({
                    "id": mc.case_id,
                    "theory": mc.theory,
                    "kind": "smt2",
                    "rel_path": s_rel,
                    "sha256": hashlib.sha256(s_bytes).hexdigest(),
                    "expected": mc.expected_status,
                    "cert_rel": "-",
                })
    return rows


def format_instances_tsv(rows: list[dict[str, str]]) -> str:
    lines = ["#id\ttheory\tkind\trel_path\tsha256\texpected_status\tcert_rel_path"]
    for r in rows:
        lines.append(
            f"{r['id']}\t{r['theory']}\t{r['kind']}\t{r['rel_path']}\t"
            f"{r['sha256']}\t{r['expected']}\t{r['cert_rel']}"
        )
    return "\n".join(lines) + "\n"


def build_default_lanes(arch: str, extra_solvers: list[str] | None = None) -> list[dict[str, str]]:
    short = "x64" if arch == "x86_64" else "arm64"
    lanes = [
        {
            "lane_id": f"sun_qbe_{short}",
            "kind": "sundance_4stage",
            "solver_bin": "bin/sundance_qbe",
            "checker_bin": "bin/sundance_chk_qbe",
            "alt_checker_bin": "bin/sundance_chk_c",
        },
        {
            "lane_id": f"sun_c0_{short}",
            "kind": "sundance_4stage",
            "solver_bin": "bin/sundance_c",
            "checker_bin": "bin/sundance_chk_qbe",
            "alt_checker_bin": "bin/sundance_chk_c",
        },
        {
            "lane_id": "sun_chk_qbe",
            "kind": "checker_only",
            "solver_bin": "bin/sundance_chk_qbe",
            "checker_bin": "-",
            "alt_checker_bin": "-",
        },
        {
            "lane_id": "sun_chk_c0",
            "kind": "checker_only",
            "solver_bin": "bin/sundance_chk_c",
            "checker_bin": "-",
            "alt_checker_bin": "-",
        },
    ]
    for ext in extra_solvers or []:
        lanes.append({
            "lane_id": ext,
            "kind": "external_smt2",
            "solver_bin": f"bin/{ext}",
            "checker_bin": "-",
            "alt_checker_bin": "-",
        })
    return lanes


def format_lanes_tsv(lanes: list[dict[str, str]]) -> str:
    lines = ["#lane_id\tkind\tsolver_bin\tchecker_bin\talt_checker_bin"]
    for ln in lanes:
        lines.append(
            f"{ln['lane_id']}\t{ln['kind']}\t{ln['solver_bin']}\t"
            f"{ln['checker_bin']}\t{ln['alt_checker_bin']}"
        )
    return "\n".join(lines) + "\n"


def stage_sundance_arch_bundle(
    arch: str,
    out_dir: pathlib.Path,
    tier: str = "dev",
    limit: int = 0,
    jobs: int = 16,
    cc_override: str | None = None,
    runner_cc_override: str | None = None,
    opt_flags: str = "",
    no_loop_align: bool = False,
    emit_bin_cache: pathlib.Path | None = None,
    external_dir: pathlib.Path | None = None,
    ref_libs_dir: pathlib.Path | None = None,
    skip_qbe: bool = False,
    skip_build: bool = False,
    keep_intermediates: bool = False,
    work_dir: pathlib.Path | None = None,
    pre_emitted_asms: dict[str, pathlib.Path] | None = None,
    checker: str = "checkcore",
) -> dict[str, Any]:
    """Compile, statically link, verify (`0` `PT_INTERP`), and stage one arch bundle."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    cc_bin = stg8.resolve_cc_for_arch(arch, cc_override)
    if arch == "aarch64":
        os.environ["AARCH64_CC"] = cc_bin
    else:
        os.environ["CC"] = cc_bin

    out_dir = out_dir.resolve()
    bin_dir = out_dir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)

    ctx = (
        contextlib.nullcontext(str(work_dir.resolve()))
        if work_dir is not None
        else tempfile.TemporaryDirectory(prefix=f"stage_sundance_{arch}_")
    )
    with ctx as td_str:
        wdir = pathlib.Path(td_str)
        wdir.mkdir(parents=True, exist_ok=True)
        base_link_cmd, qbe_link_cmd = stg8.probe_static_linker(cc_bin, arch, wdir)
        srcs = extract_sundance_c0_sources(ROOT, wdir, checker=checker)

        obj_dir = wdir / f"sundance_objs_{checker}_{arch}"
        obj_dir.mkdir(parents=True, exist_ok=True)
        c0_flags = [
            "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing",
            "-Wall", "-Wextra", "-Werror",
            "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-Wno-unused-parameter",
            "-Wno-unused-function",
            "-Wno-unused-command-line-argument",
            f"-I{ROOT / 'LeanQbe/T/Frontend/C0'}",
            f"-I{srcs['inc_dir']}",
        ]
        cpp0_flags = [
            "-x", "c++", "-std=c++17", "-O3", "-fwrapv", "-fno-strict-aliasing",
            "-fno-exceptions", "-fno-rtti",
            "-Wall", "-Wextra", "-Werror",
            "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-Wno-unused-parameter",
            "-Wno-unused-function",
            "-Wno-unused-command-line-argument",
            f"-I{ROOT / 'LeanQbe/T/Frontend/C0/Cpp'}",
            f"-I{ROOT / 'LeanQbe/T/Frontend/C0'}",
            f"-I{srcs['inc_dir']}",
        ]
        chk_def = f"-DSUNDANCE_CHECKER_CHECKCORE={1 if checker == 'checkcore' else 0}"
        cli_flags = [
            "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
            "-Wno-unused-command-line-argument", chk_def,
        ]

        compile_tasks: list[tuple[list[str], pathlib.Path]] = []

        def _sched_cc(flags: list[str], src_p: pathlib.Path, tag: str, extra: list[str] | None = None) -> pathlib.Path:
            o_p = obj_dir / f"{tag}.o"
            if not o_p.is_file():
                compile_tasks.append(([cc_bin, *flags, *(extra or []), "-c", str(src_p), "-o", str(o_p)], o_p))
            return o_p

        chk_cli_o = _sched_cc(cli_flags, srcs["chk_cli_c"], "chk_cli")
        sol_cli_o = _sched_cc(cli_flags, srcs["sol_cli_c"], "sol_cli")
        sol_qbe_cli_o = (
            sol_cli_o
            if checker == "checkcore"
            else _sched_cc(
                [
                    "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                    "-Wno-unused-command-line-argument", "-DSUNDANCE_CHECKER_CHECKCORE=1",
                ],
                srcs["sol_cli_c"],
                "sol_qbe_cli",
            )
        )
        chk_c_objs = [_sched_cc(c0_flags, p, f"chk_{p.stem}") for p in srcs["chk_c_srcs"]]
        sol_c_objs = [_sched_cc(c0_flags, p, f"sol_{p.stem}") for p in srcs["sol_c_srcs"]]
        ks_objs = [
            _sched_cc(c0_flags, p, f"ks_{p.stem}", [f"-I{srcs['ks_dir']}"])
            for p in srcs["ks_srcs"]
        ]
        cpp_objs = [_sched_cc(cpp0_flags, p, f"cpp_{p.stem}") for p in srcs["sol_cpp_srcs"]]

        qbe_chk_o: pathlib.Path | None = None
        qbe_sol_o: pathlib.Path | None = None
        if not skip_qbe:
            asms = (
                pre_emitted_asms
                if pre_emitted_asms is not None
                else emit_sundance_leanqbe_asm(
                    ROOT, [arch], wdir, jobs=jobs, opt_flags=opt_flags,
                    no_loop_align=no_loop_align, emit_bin_cache=emit_bin_cache,
                    skip_build=skip_build, checker=checker,
                )[arch]
            )
            asm_extra = ["-Wno-unused-command-line-argument"] if "clang" in pathlib.Path(cc_bin).name else []
            qbe_chk_o = _sched_cc(asm_extra, asms["chk"], "qbe_sundance_chk")
            qbe_sol_o = _sched_cc(asm_extra, asms["solver"], "qbe_sundance_solver")
            if keep_intermediates:
                inter = out_dir / "intermediates"
                inter.mkdir(parents=True, exist_ok=True)
                shutil.copy2(asms["chk"], inter / asms["chk"].name)
                shutil.copy2(asms["solver"], inter / asms["solver"].name)

        with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
            futs = [ex.submit(prof._run, cmd, timeout=300.0) for cmd, _ in compile_tasks]
            for fut in futs:
                fut.result()

        link_tasks: list[tuple[str, list[str], pathlib.Path]] = [
            (
                "sundance_chk_c",
                [*base_link_cmd, str(chk_cli_o), *(str(p) for p in chk_c_objs), "-o", str(bin_dir / "sundance_chk_c")],
                bin_dir / "sundance_chk_c",
            ),
            (
                "sundance_c",
                [
                    *base_link_cmd, str(sol_cli_o),
                    *(str(p) for p in sol_c_objs),
                    *(str(p) for p in ks_objs),
                    *(str(p) for p in cpp_objs),
                    "-o", str(bin_dir / "sundance_c"),
                ],
                bin_dir / "sundance_c",
            ),
        ]
        if not skip_qbe and qbe_chk_o is not None and qbe_sol_o is not None:
            link_tasks.extend([
                (
                    "sundance_chk_qbe",
                    [*qbe_link_cmd, str(chk_cli_o), str(qbe_chk_o), "-o", str(bin_dir / "sundance_chk_qbe")],
                    bin_dir / "sundance_chk_qbe",
                ),
                (
                    "sundance_qbe",
                    [*qbe_link_cmd, str(sol_qbe_cli_o), str(qbe_sol_o), "-o", str(bin_dir / "sundance_qbe")],
                    bin_dir / "sundance_qbe",
                ),
            ])

        with ThreadPoolExecutor(max_workers=max(1, min(4, jobs))) as ex:
            futs = [ex.submit(prof._run, cmd, timeout=300.0) for _, cmd, _ in link_tasks]
            for fut in futs:
                fut.result()

        binaries: dict[str, dict[str, Any]] = {}
        for bname, _, bpath in link_tasks:
            binaries[bname] = verify_static_binary(bpath, arch)

        binaries["remote_sundance_runner"] = compile_remote_sundance_runner(
            ROOT, arch, cc_bin, base_link_cmd, bin_dir / "remote_sundance_runner",
            runner_cc_override=runner_cc_override,
        )

        extra_solvers: list[str] = []
        if external_dir is not None:
            ext_bins, extra_solvers = stage_external_solvers(
                arch, out_dir, external_dir,
                ref_libs_dir=ref_libs_dir,
                cc_bin=cc_bin,
                base_link_cmd=base_link_cmd,
                runner_cc_override=runner_cc_override,
                work_dir=wdir,
            )
            binaries.update(ext_bins)

    instances = stage_sundance_corpus(ROOT, tier=tier, out_dir=out_dir, limit=limit)
    lanes = build_default_lanes(arch, extra_solvers=extra_solvers)
    if skip_qbe:
        lanes = [ln for ln in lanes if "qbe" not in ln["lane_id"]]
        for ln in lanes:
            if ln["checker_bin"] == "bin/sundance_chk_qbe":
                ln["checker_bin"] = "bin/sundance_chk_c"
                ln["alt_checker_bin"] = "-"

    (out_dir / "instances.tsv").write_text(format_instances_tsv(instances), encoding="utf-8")
    (out_dir / "lanes.tsv").write_text(format_lanes_tsv(lanes), encoding="utf-8")

    git_rev = prof._run(["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"]).stdout.strip()
    cc_ver = prof._run([cc_bin, "--version"]).stdout.splitlines()[0].strip()
    manifest: dict[str, Any] = {
        "schema": "sundance_stage_v1",
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arch": arch,
        "git_rev": git_rev,
        "tier": tier,
        "cc": cc_bin,
        "cc_version": cc_ver,
        "static_link_cmd": base_link_cmd,
        "qbe_static_link_cmd": qbe_link_cmd,
        "checker": checker,
        "checker_entry": "cpc_check_sundance_core_bytes" if checker == "checkcore" else "sundance_check_bytes",
        "opt_flags": opt_flags or "default",
        "no_loop_align": no_loop_align,
        "instances_tsv": "instances.tsv",
        "lanes_tsv": "lanes.tsv",
        "instances_count": len(instances),
        "smt2_count": sum(1 for r in instances if r["kind"] == "smt2"),
        "cpc1_chk_count": sum(1 for r in instances if r["kind"] == "cpc1_chk"),
        "lanes": lanes,
        "binaries": binaries,
    }
    if (out_dir / "ref").is_dir():
        manifest["ref_runtime"] = {
            "elfs": sorted(p.name for p in (out_dir / "ref/bin").iterdir() if p.is_file()),
            "libs": sorted(p.name for p in (out_dir / "ref/lib").iterdir() if p.is_file()),
        }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Stage dual-arch static ELF64 Sundance DevRez benchmark bundles."
    )
    ap.add_argument("--arch", default="x86_64", help="Target arch: x86_64|aarch64|both (default: x86_64)")
    ap.add_argument("--tier", choices=["dev", "micro", "smoke", "heldout"], default="dev", help="Benchmark tier")
    ap.add_argument("--limit", type=int, default=0, help="Optional cap on staged instances")
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output bundle directory")
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8), help="Parallel workers")
    ap.add_argument("--cc", default=None, help="Optional C/C++ compiler override")
    ap.add_argument("--runner-cc", default=None, help="Optional C99 compiler override for remote_sundance_runner.c")
    ap.add_argument("--opt-flags", default="", help="Optional LeanQbe --opt-flags spec")
    ap.add_argument("--no-loop-align", action="store_true", help="Disable LeanQbe loop-header alignment")
    ap.add_argument("--emit-bin-cache", type=pathlib.Path, default=None, help="Reusable Lean emitter cache prefix")
    ap.add_argument("--external-dir", type=pathlib.Path, default=None, help="Optional dir with z3/cvc5/bitwuzla/sundance_upstream")
    ap.add_argument(
        "--ref-libs-dir",
        type=pathlib.Path,
        default=None,
        help="Optional dir with matched shared libs for dynamic z3/bitwuzla/sundance_upstream (default: <external-dir>/../ref_libs/<arch>)",
    )
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Shared scratch work directory")
    ap.add_argument("--skip-qbe", action="store_true", help="Compile C0/C0++ + C99 runner only (fast CI unit check)")
    ap.add_argument("--skip-build", action="store_true", help="Skip pre-running build_bounded.sh")
    ap.add_argument(
        "--checker",
        choices=["checkcore", "legacy"],
        default="checkcore",
        help="Proof checker backend: checkcore (unified 398-fn checkCoreExtMod) or legacy (Sundance.Check)",
    )
    ap.add_argument("--keep-intermediates", action="store_true", help="Keep LeanQbe .s files in intermediates/")
    ap.add_argument("--dry-run", action="store_true", help="Print staging plan JSON without compiling")
    args = ap.parse_args(argv)

    arches = parse_arch_list(args.arch)
    expected_counts = {"dev": 324, "micro": 35, "smoke": 16, "heldout": 2100}
    est_inst = expected_counts[args.tier]
    if args.limit > 0:
        est_inst = min(est_inst, args.limit)

    if args.dry_run:
        plan = {
            "mode": "dry_run",
            "arches": arches,
            "tier": args.tier,
            "checker": args.checker,
            "checker_entry": "cpc_check_sundance_core_bytes" if args.checker == "checkcore" else "sundance_check_bytes",
            "estimated_instances": est_inst,
            "binaries_per_arch": (
                ["sundance_c", "sundance_chk_c", "remote_sundance_runner"]
                if args.skip_qbe
                else ["sundance_c", "sundance_qbe", "sundance_chk_c", "sundance_chk_qbe", "remote_sundance_runner"]
            ),
            "lanes_per_arch": [
                ln["lane_id"] for ln in build_default_lanes(arches[0])
                if not (args.skip_qbe and "qbe" in ln["lane_id"])
            ],
            "opt_flags": args.opt_flags or "default",
            "no_loop_align": args.no_loop_align,
        }
        print(json.dumps(plan, indent=2))
        return 0

    wdir_ctx = (
        contextlib.nullcontext(str(args.work_dir.resolve()))
        if args.work_dir is not None
        else tempfile.TemporaryDirectory(prefix="stage_sundance_shared_")
    )
    with wdir_ctx as shared_str:
        shared_wdir = pathlib.Path(shared_str)
        shared_wdir.mkdir(parents=True, exist_ok=True)
        asms_by_arch: dict[str, dict[str, pathlib.Path]] = {}
        if not args.skip_qbe:
            asms_by_arch = emit_sundance_leanqbe_asm(
                ROOT, arches, shared_wdir, jobs=args.jobs, opt_flags=args.opt_flags,
                no_loop_align=args.no_loop_align, emit_bin_cache=args.emit_bin_cache,
                skip_build=args.skip_build, checker=args.checker,
            )

        for arch in arches:
            short = "x64" if arch == "x86_64" else "arm64"
            if args.out_dir is None:
                dest = pathlib.Path(f"/tmp/sundance_stage_{short}")
            elif len(arches) > 1:
                dest = args.out_dir / arch
            else:
                dest = args.out_dir
            manifest = stage_sundance_arch_bundle(
                arch=arch,
                out_dir=dest,
                tier=args.tier,
                limit=args.limit,
                jobs=args.jobs,
                cc_override=args.cc,
                runner_cc_override=args.runner_cc,
                opt_flags=args.opt_flags,
                no_loop_align=args.no_loop_align,
                emit_bin_cache=args.emit_bin_cache,
                external_dir=args.external_dir,
                ref_libs_dir=args.ref_libs_dir,
                skip_qbe=args.skip_qbe,
                skip_build=True,
                keep_intermediates=args.keep_intermediates,
                work_dir=shared_wdir,
                pre_emitted_asms=asms_by_arch.get(arch),
                checker=args.checker,
            )
            print(
                f"[staged {arch}] dir={dest} tier={manifest['tier']} "
                f"instances={manifest['instances_count']} binaries={len(manifest['binaries'])}"
            )
            for bname, binfo in manifest["binaries"].items():
                print(
                    f"  [static ok] {bname:24s} {binfo['bytes']:10,d} B | "
                    f"{binfo['readelf_machine'] or binfo['elf_arch']} | dyn_deps=0"
                )
            if "ref_runtime" in manifest:
                rr = manifest["ref_runtime"]
                print(
                    f"  [ref ok]    ref/bin={len(rr['elfs'])} ({', '.join(rr['elfs'])}) | "
                    f"ref/lib={len(rr['libs'])} shared lib(s)"
                )
    return 0


if __name__ == "__main__":
    sys.exit(main())
