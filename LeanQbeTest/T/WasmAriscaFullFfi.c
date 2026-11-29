/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Cached-dlopen ARiSCA Wasm solver host helper (`--serve <so_path>` or one-shot CLI).
 * Dispatches to Track 1B `arisca_full_solve_and_check_bytes` (5-arg ArBytesDesc ABI)
 * when present, cleanly falling back to Track 1A `arisca_solve_and_check_bytes` (6-arg ABI).
 */

#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
  uint64_t mem_base;
  uint64_t mem_len;
  uint64_t mem_cap;
} WasmVmCtx;

typedef struct {
  uint64_t aig_ptr;
  uint64_t aig_len;
  uint64_t spec;
} ArBytesDesc;

typedef uint64_t (*ar_full_fn_t)(
    uint64_t bytes_desc_ptr, uint64_t vm_ctx,
    uint64_t fuel, uint64_t work_ptr, uint64_t work_len);

typedef uint64_t (*ar_pilot_fn_t)(
    uint64_t aig_ptr, uint64_t aig_len, uint64_t vm_ctx,
    uint64_t fuel, uint64_t work_ptr, uint64_t work_len);

static void *g_so_handle = NULL;
static ar_full_fn_t g_full_fn = NULL;
static ar_pilot_fn_t g_pilot_fn = NULL;
static size_t g_work_mb = 512u;

static void init_work_mb_from_env(void) {
  const char *env = getenv("ARISCA_WORK_MB");
  if (env && *env) {
    unsigned long long v = strtoull(env, NULL, 10);
    if (v >= 1ULL && v <= 65536ULL) {
      g_work_mb = (size_t)v;
    }
  }
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int load_solver(const char *so_path) {
  if (g_so_handle != NULL) return 0;
  g_so_handle = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
  if (!g_so_handle) {
    fprintf(stderr, "arisca_full_helper: dlopen(%s): %s\n", so_path, dlerror());
    return 3;
  }
  g_full_fn = (ar_full_fn_t)dlsym(g_so_handle, "arisca_full_solve_and_check_bytes");
  if (!g_full_fn) {
    g_pilot_fn = (ar_pilot_fn_t)dlsym(g_so_handle, "arisca_solve_and_check_bytes");
  }
  if (!g_full_fn && !g_pilot_fn) {
    fprintf(stderr, "arisca_full_helper: missing solve symbol in %s\n", so_path);
    dlclose(g_so_handle);
    g_so_handle = NULL;
    return 4;
  }
  return 0;
}

static uint64_t run_full_once(const uint8_t *aig, size_t sz, size_t mem_len,
    size_t mem_cap, size_t work_sz, uint64_t fuel, uint64_t *ns_out) {
  uint8_t *wmem = (uint8_t *)calloc(1, mem_cap);
  uint8_t *work = (uint8_t *)calloc(1, work_sz);
  if (!wmem || !work) {
    free(wmem);
    free(work);
    *ns_out = 0;
    return 999ULL;
  }
  WasmVmCtx vm = { (uint64_t)(uintptr_t)wmem, (uint64_t)mem_len, (uint64_t)mem_cap };
  ArBytesDesc desc = { (uint64_t)(uintptr_t)aig, (uint64_t)sz, 2ULL };
  uint64_t t0 = now_ns();
  uint64_t rc = g_full_fn(
      (uint64_t)(uintptr_t)&desc, (uint64_t)(uintptr_t)&vm,
      fuel, (uint64_t)(uintptr_t)work, (uint64_t)work_sz);
  *ns_out = now_ns() - t0;
  free(wmem);
  free(work);
  return rc;
}

static uint64_t run_pilot_once(const uint8_t *aig, size_t sz, size_t wsz,
    size_t work_sz, uint64_t fuel, uint64_t *ns_out) {
  uint8_t *wmem = (uint8_t *)calloc(1, wsz);
  uint8_t *work = (uint8_t *)calloc(1, work_sz);
  if (!wmem || !work) {
    free(wmem);
    free(work);
    *ns_out = 0;
    return 999ULL;
  }
  WasmVmCtx vm = { (uint64_t)(uintptr_t)wmem, (uint64_t)wsz, (uint64_t)wsz };
  uint64_t t0 = now_ns();
  uint64_t rc = g_pilot_fn(
      (uint64_t)(uintptr_t)aig, (uint64_t)sz,
      (uint64_t)(uintptr_t)&vm, fuel,
      (uint64_t)(uintptr_t)work, (uint64_t)work_sz);
  *ns_out = now_ns() - t0;
  free(wmem);
  free(work);
  return rc;
}

static uint64_t solve_aiger(const uint8_t *aig, size_t sz, uint64_t fuel_ovr,
    uint64_t *ns_out) {
  if (g_full_fn) {
    uint64_t fuel1 = fuel_ovr ? fuel_ovr : 2000000000ULL;
    uint64_t rc = run_full_once(aig, sz, 32ULL << 20, 64ULL << 20,
        16ULL << 20, fuel1, ns_out);
    if (rc != 20ULL) {
      uint64_t fuel2 = (fuel_ovr > 4000000000ULL) ? fuel_ovr : 4000000000ULL;
      rc = run_full_once(aig, sz, 256ULL << 20, 512ULL << 20,
          (size_t)g_work_mb << 20, fuel2, ns_out);
    }
    if (rc != 20ULL) {
      size_t work_mb3 = (g_work_mb < 1024u) ? 1024u : g_work_mb;
      uint64_t fuel3 = (fuel_ovr > 16000000000ULL) ? fuel_ovr : 16000000000ULL;
      rc = run_full_once(aig, sz, 512ULL << 20, 1024ULL << 20,
          work_mb3 << 20, fuel3, ns_out);
    }
    return rc;
  }
  size_t M = 4096, I = 0, L = 0, O = 2, A = 4096;
  sscanf((const char *)aig, "aig %zu %zu %zu %zu %zu", &M, &I, &L, &O, &A);
  size_t pages = (80ULL * (M + 1ULL) + 4096ULL + 65535ULL) / 65536ULL;
  if (pages < 2) pages = 2;
  size_t wsz1 = pages * 65536ULL;
  size_t work1 = (M <= 1800) ? (1ULL << 20)
      : ((M <= 8000) ? (8ULL << 20) : (16ULL << 20));
  uint64_t fuel1 = fuel_ovr ? fuel_ovr
      : ((M <= 1800) ? 20000000ULL : 200000000ULL);
  uint64_t rc = run_pilot_once(aig, sz, wsz1, work1, fuel1, ns_out);
  if (rc != 20ULL) {
    size_t pages2 = pages * 2;
    if (pages2 < 512) pages2 = 512;
    if (pages2 > 16384) pages2 = 16384;
    uint64_t fuel2 = (fuel_ovr > 2000000000ULL) ? fuel_ovr : 2000000000ULL;
    rc = run_pilot_once(aig, sz, pages2 * 65536ULL, 256ULL << 20, fuel2, ns_out);
  }
  return rc;
}

static int read_exact(FILE *f, void *dst, size_t n) {
  size_t got = 0;
  uint8_t *p = (uint8_t *)dst;
  while (got < n) {
    size_t r = fread(p + got, 1, n - got, f);
    if (r == 0) {
      if (ferror(f) && errno == EINTR) { clearerr(f); continue; }
      return (got == 0) ? 1 : -1;
    }
    got += r;
  }
  return 0;
}

static int serve_loop(void) {
  uint8_t *buf = NULL;
  size_t cap = 0;
  for (;;) {
    uint64_t hdr[2] = {0, 0};
    int r = read_exact(stdin, hdr, sizeof(hdr));
    if (r == 1) break;
    if (r != 0) { free(buf); return 6; }
    uint64_t len = hdr[0];
    uint64_t fuel = hdr[1];
    if (len == 0 || len > (1ULL << 30)) { free(buf); return 6; }
    if (len + 1 > cap) {
      uint8_t *nb = (uint8_t *)realloc(buf, (size_t)len + 1);
      if (!nb) { free(buf); return 7; }
      buf = nb;
      cap = (size_t)len + 1;
    }
    if (read_exact(stdin, buf, (size_t)len) != 0) { free(buf); return 7; }
    buf[len] = 0;
    uint64_t solve_ns = 0;
    uint64_t rc = solve_aiger(buf, (size_t)len, fuel, &solve_ns);
    uint64_t resp[2] = { rc, solve_ns };
    if (fwrite(resp, sizeof(resp), 1, stdout) != 1 || fflush(stdout) != 0) {
      free(buf);
      return 8;
    }
  }
  free(buf);
  return 0;
}

int main(int argc, char **argv) {
  init_work_mb_from_env();
  int serve = 0;
  const char *pos_args[2] = {NULL, NULL};
  int n_pos = 0;
  for (int i = 1; i < argc; ++i) {
    if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) {
      unsigned long long v = strtoull(argv[++i], NULL, 10);
      if (v < 1ULL || v > 65536ULL) return 2;
      g_work_mb = (size_t)v;
    } else if (strcmp(argv[i], "--serve") == 0 && i + 1 < argc) {
      serve = 1;
      pos_args[0] = argv[++i];
      n_pos = 1;
    } else if (n_pos < 2) {
      pos_args[n_pos++] = argv[i];
    } else {
      return 2;
    }
  }
  if (serve) {
    int rc = load_solver(pos_args[0]);
    if (rc != 0) return rc;
    rc = serve_loop();
    if (g_so_handle) dlclose(g_so_handle);
    return rc;
  }
  if (n_pos != 2) return 2;
  int rc = load_solver(pos_args[0]);
  if (rc != 0) return rc;
  FILE *f = fopen(pos_args[1], "rb");
  if (!f) { perror("fopen"); return 5; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  if (sz <= 0) { fclose(f); return 6; }
  uint8_t *aig = (uint8_t *)malloc((size_t)sz + 1);
  if (!aig || fread(aig, 1, (size_t)sz, f) != (size_t)sz) {
    free(aig); fclose(f); return 7;
  }
  aig[sz] = 0;
  fclose(f);
  uint64_t solve_ns = 0;
  uint64_t res = solve_aiger(aig, (size_t)sz, 0ULL, &solve_ns);
  printf("RESULT=%llu SOLVE_MS=%.3f\n", (unsigned long long)res,
      (double)solve_ns * 1e-6);
  free(aig);
  if (g_so_handle) dlclose(g_so_handle);
  return (res == 20ULL) ? 0 : 1;
}
