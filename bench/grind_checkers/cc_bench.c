/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Standalone C99 reference ceiling benchmark for `cc_solve_bytes` (`CC01` wire format).
 * Identical algorithm & control flow to `LeanQbe/T/Examples/GrindCheckers/CC/Program.lean`.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef uint64_t u64;

static void cc_init_arrays(u32 *work, u64 n, u64 cap) {
  u64 i = 0ULL;
  while (i < n) {
    work[i] = (u32)i;
    work[n + i] = 1u;
    work[2ULL * n + i] = 0xFFFFFFFFu;
    work[3ULL * n + i] = 0xFFFFFFFFu;
    work[4ULL * n + i] = 0xFFFFFFFFu;
    work[5ULL * n + i] = 0xFFFFFFFFu;
    i = i + 1ULL;
  }
  u64 e = 0ULL;
  while (e < 2ULL * n) {
    work[6ULL * n + e] = 0xFFFFFFFFu;
    work[8ULL * n + e] = 0xFFFFFFFFu;
    e = e + 1ULL;
  }
  u64 b = 0ULL;
  while (b < cap) {
    work[10ULL * n + b] = 0xFFFFFFFFu;
    b = b + 1ULL;
  }
}

static u64 cc_push_use(u32 *work, u64 n, u64 child, u64 pnode, u64 edge_cnt) {
  if (edge_cnt >= 2ULL * n) { return edge_cnt; }
  work[6ULL * n + edge_cnt] = (u32)pnode;
  work[8ULL * n + edge_cnt] = work[2ULL * n + child];
  work[2ULL * n + child] = (u32)edge_cnt;
  return edge_cnt + 1ULL;
}

static void cc_build_uses(const u32 *prob, u32 *work, u64 n) {
  u64 ecnt = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 base = 6ULL + 4ULL * i;
    u32 tag = prob[base];
    if (tag >= 1u) {
      u64 a0 = (u64)prob[base + 2ULL];
      if (a0 < n) {
        ecnt = cc_push_use(work, n, a0, i, ecnt);
      }
    }
    if (tag == 2u) {
      u64 a1 = (u64)prob[base + 3ULL];
      if (a1 < n) {
        ecnt = cc_push_use(work, n, a1, i, ecnt);
      }
    }
    i = i + 1ULL;
  }
}

static u64 cc_find(u32 *work, u64 x, u64 n) {
  u64 r = x;
  u64 steps = 0ULL;
  while (steps < n) {
    u64 p = (u64)work[r];
    if (p >= n || p == r) { break; }
    r = p;
    steps = steps + 1ULL;
  }
  u64 cur = x;
  u64 hsteps = 0ULL;
  while (hsteps < n && cur != r) {
    u64 nxt = (u64)work[cur];
    work[cur] = (u32)r;
    if (nxt >= n) { break; }
    cur = nxt;
    hsteps = hsteps + 1ULL;
  }
  return r;
}

static u64 cc_merge(u32 *work, u64 n, u64 u, u64 v, u64 wl_tail) {
  u64 ru = cc_find(work, u, n);
  u64 rv = cc_find(work, v, n);
  if (ru == rv) { return wl_tail; }
  u32 su = work[n + ru];
  u32 sv = work[n + rv];
  u64 keep = ru;
  u64 drop = rv;
  if (su < sv) {
    keep = rv;
    drop = ru;
  }
  work[drop] = (u32)keep;
  work[n + keep] = su + sv;
  if (wl_tail < n) {
    work[3ULL * n + wl_tail] = (u32)drop;
    return wl_tail + 1ULL;
  }
  return wl_tail;
}

static void cc_sig_unlink(u32 *work, u64 n, u64 cap, u64 u) {
  u32 old_b = work[4ULL * n + u];
  if ((u64)old_b >= cap) { return; }
  u64 bi = 10ULL * n + (u64)old_b;
  u64 cur = (u64)work[bi];
  if (cur == u) {
    work[bi] = work[5ULL * n + u];
    work[4ULL * n + u] = 0xFFFFFFFFu;
    work[5ULL * n + u] = 0xFFFFFFFFu;
    return;
  }
  u64 prev = cur;
  u64 steps = 0ULL;
  while (steps < n && prev < n) {
    u64 nxt = (u64)work[5ULL * n + prev];
    if (nxt == u) {
      work[5ULL * n + prev] = work[5ULL * n + u];
      work[4ULL * n + u] = 0xFFFFFFFFu;
      work[5ULL * n + u] = 0xFFFFFFFFu;
      return;
    }
    prev = nxt;
    steps = steps + 1ULL;
  }
  work[4ULL * n + u] = 0xFFFFFFFFu;
  work[5ULL * n + u] = 0xFFFFFFFFu;
}

static u64 cc_sig_probe(const u32 *prob, u32 *work, u64 n, u64 mask, u64 u, u64 wl_tail) {
  u64 cap = mask + 1ULL;
  u64 base = 6ULL + 4ULL * u;
  u32 tag = prob[base];
  if (tag == 0u || tag > 2u) { return wl_tail; }
  u32 sym = prob[base + 1ULL];
  u64 a0 = (u64)prob[base + 2ULL];
  if (a0 >= n) { return wl_tail; }
  u64 r0 = cc_find(work, a0, n);
  u64 r1 = 0ULL;
  if (tag == 2u) {
    u64 a1 = (u64)prob[base + 3ULL];
    if (a1 >= n) { return wl_tail; }
    r1 = cc_find(work, a1, n);
  }
  cc_sig_unlink(work, n, cap, u);
  u64 h = (((u64)tag * 1315423911ULL) ^ ((u64)sym * 2654435761ULL) ^
           (r0 * 11400714819323198485ULL) ^ (r1 * 14029467366897019727ULL)) & mask;
  u64 cur = (u64)work[10ULL * n + h];
  u64 steps = 0ULL;
  while (steps < n && cur < n) {
    if (cur != u) {
      u64 cbase = 6ULL + 4ULL * cur;
      if (prob[cbase] == tag && prob[cbase + 1ULL] == sym) {
        u64 ca0 = (u64)prob[cbase + 2ULL];
        if (ca0 < n && cc_find(work, ca0, n) == r0) {
          if (tag == 1u) {
            return cc_merge(work, n, u, cur, wl_tail);
          }
          u64 ca1 = (u64)prob[cbase + 3ULL];
          if (ca1 < n && cc_find(work, ca1, n) == r1) {
            return cc_merge(work, n, u, cur, wl_tail);
          }
        }
      }
    }
    cur = (u64)work[5ULL * n + cur];
    steps = steps + 1ULL;
  }
  work[5ULL * n + u] = work[10ULL * n + h];
  work[10ULL * n + h] = (u32)u;
  work[4ULL * n + u] = (u32)h;
  return wl_tail;
}

static u64 cc_drain_wl(const u32 *prob, u32 *work, u64 n, u64 mask, u64 wl_tail) {
  if (wl_tail > n) { return wl_tail; }
  u64 wl_head = 0ULL;
  while (wl_head < wl_tail) {
    u64 old_root = (u64)work[3ULL * n + wl_head];
    wl_head = wl_head + 1ULL;
    if (old_root < n) {
      u64 e = (u64)work[2ULL * n + old_root];
      work[2ULL * n + old_root] = 0xFFFFFFFFu;
      u64 steps = 0ULL;
      while (e < 2ULL * n && steps < 2ULL * n) {
        u64 nxt = (u64)work[8ULL * n + e];
        u64 p = (u64)work[6ULL * n + e];
        u64 nr = cc_find(work, old_root, n);
        work[8ULL * n + e] = work[2ULL * n + nr];
        work[2ULL * n + nr] = (u32)e;
        if (p < n) {
          wl_tail = cc_sig_probe(prob, work, n, mask, p, wl_tail);
        }
        e = nxt;
        steps = steps + 1ULL;
      }
    }
  }
  return wl_tail;
}

static u64 cc_check_nodes(const u32 *prob, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    u64 base = 6ULL + 4ULL * i;
    u32 tag = prob[base];
    if (tag > 2u) { return 0ULL; }
    if (tag >= 1u) {
      if ((u64)prob[base + 2ULL] >= i) { return 0ULL; }
    }
    if (tag == 2u) {
      if ((u64)prob[base + 3ULL] >= i) { return 0ULL; }
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

static u64 cc_check_pairs(const u32 *prob, u64 n, u64 off, u64 count) {
  u64 k = 0ULL;
  while (k < count) {
    u64 pbase = off + 2ULL * k;
    if ((u64)prob[pbase] >= n || (u64)prob[pbase + 1ULL] >= n) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

static void cc_run_closure(const u32 *prob, u32 *work, u64 n, u64 mask) {
  u64 cap = mask + 1ULL;
  u64 n_eqs = (u64)prob[2ULL];
  u64 eqs_off = 6ULL + 4ULL * n;
  cc_init_arrays(work, n, cap);
  cc_build_uses(prob, work, n);
  u64 wl_tail = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u32 tag = prob[6ULL + 4ULL * i];
    if (tag >= 1u) {
      wl_tail = cc_sig_probe(prob, work, n, mask, i, wl_tail);
    }
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < n_eqs) {
    u64 ebase = eqs_off + 2ULL * k;
    wl_tail = cc_merge(work, n, (u64)prob[ebase], (u64)prob[ebase + 1ULL], wl_tail);
    k = k + 1ULL;
  }
  cc_drain_wl(prob, work, n, mask, wl_tail);
}

static u64 cc_check_queries(const u32 *prob, u32 *work, u64 n) {
  u64 n_eqs = (u64)prob[2ULL];
  u64 n_diseqs = (u64)prob[3ULL];
  u64 goal_lhs = (u64)prob[4ULL];
  u64 goal_rhs = (u64)prob[5ULL];
  u64 diseqs_off = 6ULL + 4ULL * n + 2ULL * n_eqs;
  if (n_diseqs == 0ULL) {
    u64 rl = cc_find(work, goal_lhs, n);
    u64 rr = cc_find(work, goal_rhs, n);
    return (rl == rr) ? 1ULL : 0ULL;
  }
  u64 j = 0ULL;
  while (j < n_diseqs) {
    u64 dbase = diseqs_off + 2ULL * j;
    u64 rl = cc_find(work, (u64)prob[dbase], n);
    u64 rr = cc_find(work, (u64)prob[dbase + 1ULL], n);
    if (rl == rr) { return 1ULL; }
    j = j + 1ULL;
  }
  return 0ULL;
}

static u64 cc_solve_words(const u32 *prob, u64 pwords, u32 *work, u64 wwords) {
  if (pwords < 6ULL) { return 0ULL; }
  if (prob[0ULL] != 0x31304343u) { return 0ULL; }
  u64 n = (u64)prob[1ULL];
  u64 n_eqs = (u64)prob[2ULL];
  u64 n_diseqs = (u64)prob[3ULL];
  u64 goal_lhs = (u64)prob[4ULL];
  u64 goal_rhs = (u64)prob[5ULL];
  if (n == 0ULL || n > 0x07FFFFFFULL) { return 0ULL; }
  if (n_eqs > 0x1FFFFFFFULL || n_diseqs > 0x1FFFFFFFULL) { return 0ULL; }
  u64 eqs_off = 6ULL + 4ULL * n;
  u64 diseqs_off = eqs_off + 2ULL * n_eqs;
  u64 exp_words = diseqs_off + 2ULL * n_diseqs;
  if (pwords != exp_words) { return 0ULL; }
  u64 cap = 2ULL;
  while (cap < 2ULL * n) {
    cap = cap + cap;
  }
  u64 mask = cap - 1ULL;
  if (wwords < 10ULL * n + cap) { return 0ULL; }
  if (n_diseqs == 0ULL && (goal_lhs >= n || goal_rhs >= n)) { return 0ULL; }
  if (cc_check_nodes(prob, n) == 0ULL) { return 0ULL; }
  if (cc_check_pairs(prob, n, eqs_off, n_eqs) == 0ULL) { return 0ULL; }
  if (cc_check_pairs(prob, n, diseqs_off, n_diseqs) == 0ULL) { return 0ULL; }
  cc_run_closure(prob, work, n, mask);
  return cc_check_queries(prob, work, n);
}

static u64 cc_solve_bytes(const u32 *prob, u64 prob_len, const u32 *cert, u64 cert_len,
                          u32 *work, u64 work_len) {
  (void)cert;
  if ((prob_len & 3ULL) != 0ULL) { return 0ULL; }
  if (cert_len != 0ULL) { return 0ULL; }
  if ((work_len & 3ULL) != 0ULL) { return 0ULL; }
  u64 pwords = prob_len >> 2ULL;
  u64 wwords = work_len >> 2ULL;
  if (pwords > 0x3FFFFFFFULL || wwords > 0x3FFFFFFFULL) { return 0ULL; }
  return cc_solve_words(prob, pwords, work, wwords);
}

static u8 *read_file_bytes(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
  long sz = ftell(f);
  if (sz < 0) { perror("ftell"); exit(2); }
  rewind(f);
  size_t alloc_sz = (size_t)sz > 0 ? (size_t)sz : 4u;
  u8 *buf = (u8 *)calloc(1, alloc_sz);
  if (!buf) { perror("calloc"); exit(2); }
  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
  fclose(f);
  *out_len = (size_t)sz;
  return buf;
}

static uint64_t mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static volatile u64 g_sink = 0;

int main(int argc, char **argv) {
  if (argc != 5) {
    fprintf(stderr, "Usage: %s <prob.bin> <cert.bin> <work_len> <inner_iters>\n", argv[0]);
    return 2;
  }
  size_t prob_len = 0, cert_len = 0;
  u8 *prob = read_file_bytes(argv[1], &prob_len);
  u8 *cert = read_file_bytes(argv[2], &cert_len);
  u64 work_len = (u64)strtoull(argv[3], NULL, 10);
  u64 iters = (u64)strtoull(argv[4], NULL, 10);
  if (iters == 0ULL) iters = 1ULL;
  size_t w_alloc = ((size_t)work_len + 7u) & ~(size_t)7u;
  if (w_alloc == 0) w_alloc = 16;
  u32 *work = (u32 *)malloc(w_alloc);
  if (!work) { perror("malloc work"); return 2; }

  double best_ms = 1e18;
  for (int rep = 0; rep < 5; rep++) {
    uint64_t t0 = mono_ns();
    u64 acc = 0;
    for (u64 it = 0; it < iters; it++) {
      memset(work, 0, (size_t)work_len);
      u64 rc = cc_solve_bytes((const u32 *)prob, (u64)prob_len,
                              (const u32 *)cert, (u64)cert_len, work, work_len);
      if (rc != 1ULL) {
        fprintf(stderr, "cc_bench_c: unexpected rc=%llu\n", (unsigned long long)rc);
        return 1;
      }
      acc += rc;
    }
    uint64_t t1 = mono_ns();
    g_sink = acc;
    double ms = ((double)(t1 - t0) / 1e6) / (double)iters;
    if (ms < best_ms) best_ms = ms;
  }
  printf("%.6f\n", best_ms);
  free(work);
  free(cert);
  free(prob);
  return 0;
}
