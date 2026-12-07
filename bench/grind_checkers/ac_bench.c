/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Standalone C99 reference ceiling benchmark for `ac_check_bytes` (`AC01` wire format).
 * Identical algorithm & control flow to `LeanQbe/T/Examples/GrindCheckers/AC/Program.lean`.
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

static u64 ac_copy_u32(u32 *dst, const u32 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  return n;
}

static u64 ac_flatten_rpn(const u32 *prob, u64 tok_off, u64 n_toks,
                          u32 *out, u64 out_off, u64 out_cap) {
  if (n_toks == 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 depth = 0ULL;
  u64 w = out_off;
  u64 i = 0ULL;
  while (i < n_toks) {
    u32 tok = prob[tok_off + i];
    if (tok == 0x80000000u) {
      if (depth < 2ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      depth = depth - 1ULL;
    } else if (tok < 0x80000000u) {
      if (w >= out_cap) { return 0xFFFFFFFFFFFFFFFFULL; }
      out[w] = tok;
      w = w + 1ULL;
      depth = depth + 1ULL;
    } else {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
    i = i + 1ULL;
  }
  if (depth != 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  return w;
}

static u64 ac_erase0(u32 *arr, u64 n) {
  u64 w = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u32 v = arr[i];
    if (v != 0u) {
      arr[w] = v;
      w = w + 1ULL;
    }
    i = i + 1ULL;
  }
  if (w == 0ULL) {
    arr[0ULL] = 0u;
    return 1ULL;
  }
  return w;
}

static u64 ac_merge_run(const u32 *src, u32 *dst, u64 lo, u64 mid, u64 hi) {
  u64 i = lo;
  u64 j = mid;
  u64 k = lo;
  while (i < mid && j < hi) {
    u32 vi = src[i];
    u32 vj = src[j];
    if (vi <= vj) {
      dst[k] = vi;
      i = i + 1ULL;
    } else {
      dst[k] = vj;
      j = j + 1ULL;
    }
    k = k + 1ULL;
  }
  while (i < mid) {
    dst[k] = src[i];
    i = i + 1ULL;
    k = k + 1ULL;
  }
  while (j < hi) {
    dst[k] = src[j];
    j = j + 1ULL;
    k = k + 1ULL;
  }
  return hi;
}

static u64 ac_merge_pass(const u32 *src, u32 *dst, u64 n, u64 width) {
  u64 lo = 0ULL;
  while (lo < n) {
    u64 rem = n - lo;
    u64 mid = n;
    if (rem > width) {
      mid = lo + width;
    }
    u64 rem2 = n - mid;
    u64 hi = n;
    if (rem2 > width) {
      hi = mid + width;
    }
    (void)ac_merge_run(src, dst, lo, mid, hi);
    lo = hi;
  }
  return n;
}

static u64 ac_sort_u32(u32 *a, u32 *tmp, u64 n) {
  u64 width = 1ULL;
  u64 in_tmp = 0ULL;
  while (width < n) {
    if (in_tmp == 0ULL) {
      (void)ac_merge_pass(a, tmp, n, width);
      in_tmp = 1ULL;
    } else {
      (void)ac_merge_pass(tmp, a, n, width);
      in_tmp = 0ULL;
    }
    width = width + width;
  }
  if (in_tmp != 0ULL) {
    (void)ac_copy_u32(a, tmp, n);
  }
  return n;
}

static u64 ac_erase_dup(u32 *arr, u64 n) {
  if (n <= 1ULL) { return n; }
  u64 w = 1ULL;
  u32 prev = arr[0ULL];
  u64 i = 1ULL;
  while (i < n) {
    u32 v = arr[i];
    if (v != prev) {
      arr[w] = v;
      w = w + 1ULL;
      prev = v;
    }
    i = i + 1ULL;
  }
  return w;
}

static u64 ac_norm_seq(u32 *arr, u32 *tmp, u64 n, u32 flags) {
  u64 len = n;
  if ((flags & 4u) != 0u) {
    len = ac_erase0(arr, len);
  }
  if ((flags & 1u) != 0u) {
    (void)ac_sort_u32(arr, tmp, len);
  }
  if ((flags & 2u) != 0u) {
    len = ac_erase_dup(arr, len);
  }
  return len;
}

static u64 ac_seq_eq(const u32 *a, u64 na, const u32 *b, u64 nb) {
  if (na != nb) { return 0ULL; }
  u64 i = 0ULL;
  while (i < na) {
    if (a[i] != b[i]) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

static u64 ac_scan_hyps(const u32 *prob, u64 pwords, u64 pos, u64 n_hyps, u32 *offs, u64 cap) {
  if (n_hyps > cap) { return 0ULL; }
  u64 k = 0ULL;
  while (k < n_hyps) {
    if (pos >= pwords) { return 0ULL; }
    u64 len_l = (u64)prob[pos];
    if (len_l == 0ULL || len_l > pwords) { return 0ULL; }
    u64 pos_r = pos + 1ULL + len_l;
    if (pos_r >= pwords) { return 0ULL; }
    u64 len_r = (u64)prob[pos_r];
    if (len_r == 0ULL || len_r > pwords) { return 0ULL; }
    u64 next_pos = pos_r + 1ULL + len_r;
    if (next_pos > pwords) { return 0ULL; }
    offs[k] = (u32)pos;
    pos = next_pos;
    k = k + 1ULL;
  }
  return 1ULL;
}

static u64 ac_build_framed(const u32 *prob, u64 pat_pos, const u32 *cert, u64 cpos,
                           u32 *out, u64 cap) {
  u64 pat_toks = (u64)prob[pat_pos];
  u64 pre_len = (u64)cert[cpos + 2ULL];
  u64 suf_len = (u64)cert[cpos + 3ULL];
  if (pre_len > cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 i = 0ULL;
  while (i < pre_len) {
    u32 v = cert[cpos + 4ULL + i];
    if (v >= 0x80000000u) { return 0xFFFFFFFFFFFFFFFFULL; }
    out[i] = v;
    i = i + 1ULL;
  }
  u64 mid = ac_flatten_rpn(prob, pat_pos + 1ULL, pat_toks, out, pre_len, cap);
  if (mid == 0xFFFFFFFFFFFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  if (suf_len > cap - mid) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 j = 0ULL;
  while (j < suf_len) {
    u32 v = cert[cpos + 4ULL + pre_len + j];
    if (v >= 0x80000000u) { return 0xFFFFFFFFFFFFFFFFULL; }
    out[mid + j] = v;
    j = j + 1ULL;
  }
  return mid + suf_len;
}

static u64 ac_check_mode0(const u32 *prob, u64 pwords, u32 flags, u32 *work, u64 cap) {
  u32 *buf_a = work;
  u32 *buf_b = work + cap;
  u32 *tmp   = work + 2ULL * cap;
  u64 n_lhs = (u64)prob[4ULL];
  if (n_lhs > pwords || 5ULL + n_lhs >= pwords) { return 0ULL; }
  u64 pos_rhs = 5ULL + n_lhs;
  u64 n_rhs = (u64)prob[pos_rhs];
  if (n_rhs > pwords || pos_rhs + 1ULL + n_rhs > pwords) { return 0ULL; }
  u64 la = ac_flatten_rpn(prob, 5ULL, n_lhs, buf_a, 0ULL, cap);
  if (la == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 lb = ac_flatten_rpn(prob, pos_rhs + 1ULL, n_rhs, buf_b, 0ULL, cap);
  if (lb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  la = ac_norm_seq(buf_a, tmp, la, flags);
  lb = ac_norm_seq(buf_b, tmp, lb, flags);
  return ac_seq_eq(buf_a, la, buf_b, lb);
}

static u64 ac_step_mode1(const u32 *prob, const u32 *cert, u64 cpos,
                         u32 *work, u64 cap, u64 cur_len) {
  u32 *cur  = work;
  u32 *cand = work + cap;
  u32 *tmp  = work + 2ULL * cap;
  u32 *offs = work + 3ULL * cap;
  u32 flags = prob[2ULL];
  u32 n_hyps = prob[3ULL];
  u32 hyp_idx = cert[cpos];
  u32 dir = cert[cpos + 1ULL];
  if (hyp_idx >= n_hyps || dir > 1u) { return 0ULL; }
  u64 l_pos = (u64)offs[(u64)hyp_idx];
  u64 r_pos = l_pos + 1ULL + (u64)prob[l_pos];
  u64 pat_pos = l_pos;
  u64 rep_pos = r_pos;
  if (dir == 1u) {
    pat_pos = r_pos;
    rep_pos = l_pos;
  }
  u64 clen = ac_build_framed(prob, pat_pos, cert, cpos, cand, cap);
  if (clen == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  clen = ac_norm_seq(cand, tmp, clen, flags);
  if (ac_seq_eq(cur, cur_len, cand, clen) == 0ULL) { return 0ULL; }
  u64 next_len = ac_build_framed(prob, rep_pos, cert, cpos, cur, cap);
  if (next_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  return ac_norm_seq(cur, tmp, next_len, flags);
}

static u64 ac_check_mode1(const u32 *prob, u64 pwords, const u32 *cert, u64 cwords,
                          u32 *work, u64 cap) {
  if (cwords < 1ULL) { return 0ULL; }
  u32 flags = prob[2ULL];
  u64 n_hyps = (u64)prob[3ULL];
  u64 n_lhs = (u64)prob[4ULL];
  if (n_lhs > pwords || 5ULL + n_lhs >= pwords) { return 0ULL; }
  u64 pos_rhs = 5ULL + n_lhs;
  u64 n_rhs = (u64)prob[pos_rhs];
  if (n_rhs > pwords || pos_rhs + 1ULL + n_rhs > pwords) { return 0ULL; }
  u64 hyps_start = pos_rhs + 1ULL + n_rhs;
  u32 *cur  = work;
  u32 *cand = work + cap;
  u32 *tmp  = work + 2ULL * cap;
  u32 *offs = work + 3ULL * cap;
  if (ac_scan_hyps(prob, pwords, hyps_start, n_hyps, offs, cap) == 0ULL) { return 0ULL; }
  u64 cur_len = ac_flatten_rpn(prob, 5ULL, n_lhs, cur, 0ULL, cap);
  if (cur_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  cur_len = ac_norm_seq(cur, tmp, cur_len, flags);
  u64 n_steps = (u64)cert[0ULL];
  u64 cpos = 1ULL;
  u64 s = 0ULL;
  while (s < n_steps) {
    if (cpos > cwords || cwords - cpos < 4ULL) { return 0ULL; }
    u64 pre_len = (u64)cert[cpos + 2ULL];
    u64 suf_len = (u64)cert[cpos + 3ULL];
    if (pre_len > cwords || suf_len > cwords) { return 0ULL; }
    u64 step_end = cpos + 4ULL + pre_len + suf_len;
    if (step_end > cwords) { return 0ULL; }
    cur_len = ac_step_mode1(prob, cert, cpos, work, cap, cur_len);
    if (cur_len == 0ULL) { return 0ULL; }
    cpos = step_end;
    s = s + 1ULL;
  }
  u64 rlen = ac_flatten_rpn(prob, pos_rhs + 1ULL, n_rhs, cand, 0ULL, cap);
  if (rlen == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  rlen = ac_norm_seq(cand, tmp, rlen, flags);
  return ac_seq_eq(cur, cur_len, cand, rlen);
}

u64 ac_check_bytes(const u32 *prob, u64 prob_len, const u32 *cert, u64 cert_len,
                   u32 *work, u64 work_len) {
  if ((prob_len & 3ULL) != 0ULL || (cert_len & 3ULL) != 0ULL || (work_len & 15ULL) != 0ULL) {
    return 0ULL;
  }
  u64 pwords = prob_len >> 2ULL;
  u64 cwords = cert_len >> 2ULL;
  u64 cap = work_len >> 4ULL;
  if (pwords < 5ULL || pwords > 0x3FFFFFFFULL || cap < 1ULL) { return 0ULL; }
  if (prob[0ULL] != 0x31304341u) { return 0ULL; }
  u32 mode = prob[1ULL];
  u32 flags = prob[2ULL];
  if ((flags & 0xFFFFFFF8u) != 0u) { return 0ULL; }
  if (mode == 0u) {
    if (cwords != 0ULL || prob[3ULL] != 0u) { return 0ULL; }
    return ac_check_mode0(prob, pwords, flags, work, cap);
  }
  if (mode == 1u) {
    return ac_check_mode1(prob, pwords, cert, cwords, work, cap);
  }
  return 0ULL;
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
      u64 rc = ac_check_bytes((const u32 *)prob, (u64)prob_len,
                              (const u32 *)cert, (u64)cert_len, work, work_len);
      if (rc != 1ULL) {
        fprintf(stderr, "ac_bench_c: unexpected rc=%llu\n", (unsigned long long)rc);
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
