/* Standalone C reference for LFK1 (Farkas checker: i128 fast path + bignum fallback)
 * and ORD1 (direct Bellman-Ford negative-cycle detector), matching our verified C0 sources.
 * Compiled with: clang -O3 -o lfk_order_ref lfk_order_ref.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t lfk_add128_pair(uint64_t *pos_lo, uint64_t *pos_hi,
                                uint64_t *neg_lo, uint64_t *neg_hi,
                                uint64_t is_neg, uint64_t plo, uint64_t phi) {
  if (is_neg == 0) {
    uint64_t nl = *pos_lo + plo;
    uint64_t c = (nl < *pos_lo) ? 1ULL : 0ULL;
    uint64_t nh = *pos_hi + phi;
    if (nh < *pos_hi) return 0;
    uint64_t nh2 = nh + c;
    if (nh2 < nh) return 0;
    *pos_lo = nl;
    *pos_hi = nh2;
  } else {
    uint64_t nl = *neg_lo + plo;
    uint64_t c = (nl < *neg_lo) ? 1ULL : 0ULL;
    uint64_t nh = *neg_hi + phi;
    if (nh < *neg_hi) return 0;
    uint64_t nh2 = nh + c;
    if (nh2 < nh) return 0;
    *neg_lo = nl;
    *neg_hi = nh2;
  }
  return 1;
}

static uint64_t lfk_accum_i128(const uint64_t *prob, uint64_t plen_w,
                               const uint64_t *cert, uint64_t clen_w,
                               uint64_t *work, uint64_t wlen_w) {
  (void)clen_w;
  uint64_t n_vars = prob[0] >> 32;
  uint64_t n_hyps = prob[1] & 0xFFFFFFFFULL;
  if (wlen_w < 4 * n_vars) return 0;
  memset(work, 0, (size_t)(4 * n_vars * sizeof(uint64_t)));
  uint64_t p_idx = 2;
  uint64_t has_strict = 0;
  for (uint64_t h = 0; h < n_hyps; ++h) {
    if (p_idx >= plen_w) return 0;
    uint64_t hw = prob[p_idx];
    uint64_t kind = hw & 0xFFULL;
    uint64_t nt = (hw >> 8) & 0xFFFFFFULL;
    if (kind > 2) return 0;
    if (plen_w - (p_idx + 1) < 2 * nt) return 0;
    uint64_t wraw = cert[2 + h];
    uint64_t wneg = wraw >> 63;
    uint64_t wmag = wneg ? (0ULL - wraw) : wraw;
    if (kind != 2 && wneg != 0) return 0;
    if (kind == 1 && wmag != 0) has_strict = 1;
    const uint64_t *terms = prob + p_idx + 1;
    for (uint64_t t = 0; t < nt; ++t) {
      uint64_t var = terms[2 * t];
      if (var >= n_vars) return 0;
      uint64_t craw = terms[2 * t + 1];
      uint64_t cneg = craw >> 63;
      uint64_t cmag = cneg ? (0ULL - craw) : craw;
      __uint128_t prod = (__uint128_t)wmag * (__uint128_t)cmag;
      uint64_t plo = (uint64_t)prod;
      uint64_t phi = (uint64_t)(prod >> 64);
      uint64_t is_neg = wneg ^ cneg;
      uint64_t *slot = work + 4 * var;
      if (!lfk_add128_pair(slot, slot + 1, slot + 2, slot + 3, is_neg, plo, phi))
        return 2;
    }
    p_idx += 1 + 2 * nt;
  }
  if (p_idx != plen_w || has_strict == 0) return 0;
  for (uint64_t v = 0; v < n_vars; ++v) {
    if (work[4 * v] != work[4 * v + 2] || work[4 * v + 1] != work[4 * v + 3])
      return 0;
  }
  return 1;
}

static uint64_t bn_trim_c(const uint64_t *a, uint64_t n) {
  while (n > 0 && a[n - 1] == 0) --n;
  return n;
}

static uint64_t bn_add_c(uint64_t *out, const uint64_t *a, uint64_t na,
                         const uint64_t *b, uint64_t nb) {
  uint64_t n = na > nb ? na : nb;
  uint64_t carry = 0;
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t av = i < na ? a[i] : 0;
    uint64_t bv = i < nb ? b[i] : 0;
    __uint128_t s = (__uint128_t)av + (__uint128_t)bv + (__uint128_t)carry;
    out[i] = (uint64_t)s;
    carry = (uint64_t)(s >> 64);
  }
  if (carry) {
    out[n] = carry;
    return n + 1;
  }
  return bn_trim_c(out, n);
}

static uint64_t bn_mul_c(uint64_t *out, const uint64_t *a, uint64_t na,
                         const uint64_t *b, uint64_t nb) {
  uint64_t tot = na + nb;
  memset(out, 0, (size_t)(tot * sizeof(uint64_t)));
  for (uint64_t i = 0; i < na; ++i) {
    uint64_t carry = 0;
    for (uint64_t j = 0; j < nb; ++j) {
      __uint128_t cur = (__uint128_t)out[i + j] + (__uint128_t)a[i] * (__uint128_t)b[j] +
                        (__uint128_t)carry;
      out[i + j] = (uint64_t)cur;
      carry = (uint64_t)(cur >> 64);
    }
    out[i + nb] += carry;
  }
  return bn_trim_c(out, tot);
}

static uint64_t lfk_accum_bn(const uint64_t *prob, uint64_t plen_w,
                             const uint64_t *cert, uint64_t clen_w,
                             uint64_t *work, uint64_t wlen_w) {
  uint64_t n_vars = prob[0] >> 32;
  uint64_t n_hyps = prob[1] & 0xFFFFFFFFULL;
  uint64_t max_limbs = cert[0] >> 32;
  uint64_t flags = cert[1];
  uint64_t acc_cap = (flags == 0) ? 4 : (max_limbs + 2);
  if (flags != 0 && (max_limbs == 0 || max_limbs > 1024)) return 0;
  uint64_t nv_cap = n_vars * acc_cap;
  uint64_t need = 2 * nv_cap + 2 * n_vars + 2 + 2 * acc_cap;
  if (wlen_w < need) return 0;
  uint64_t *pos_buf = work;
  uint64_t *neg_buf = work + nv_cap;
  uint64_t *plen_buf = work + 2 * nv_cap;
  uint64_t *nlen_buf = plen_buf + n_vars;
  uint64_t *coeff_buf = nlen_buf + n_vars;
  uint64_t *w1_buf = coeff_buf + 1;
  uint64_t *prod_buf = w1_buf + 1;
  uint64_t *sum_buf = prod_buf + acc_cap;
  memset(plen_buf, 0, (size_t)(2 * n_vars * sizeof(uint64_t)));
  uint64_t p_idx = 2, c_idx = 2, has_strict = 0;
  for (uint64_t h = 0; h < n_hyps; ++h) {
    if (p_idx >= plen_w) return 0;
    uint64_t hw = prob[p_idx];
    uint64_t kind = hw & 0xFFULL;
    uint64_t nt = (hw >> 8) & 0xFFFFFFULL;
    if (kind > 2 || plen_w - (p_idx + 1) < 2 * nt) return 0;
    const uint64_t *wptr;
    uint64_t wneg, wlimbs;
    if (flags == 0) {
      uint64_t wraw = cert[2 + h];
      wneg = wraw >> 63;
      uint64_t wmag = wneg ? (0ULL - wraw) : wraw;
      w1_buf[0] = wmag;
      wptr = w1_buf;
      wlimbs = (wmag == 0) ? 0 : 1;
    } else {
      if (c_idx >= clen_w) return 0;
      uint64_t dw = cert[c_idx];
      wneg = dw & 1ULL;
      wlimbs = dw >> 1;
      if (wlimbs + 1 > acc_cap || clen_w - (c_idx + 1) < wlimbs) return 0;
      wptr = cert + c_idx + 1;
      c_idx += 1 + wlimbs;
    }
    if (kind != 2 && wneg != 0) return 0;
    if (kind == 1 && wlimbs != 0 && bn_trim_c(wptr, wlimbs) != 0) has_strict = 1;
    const uint64_t *terms = prob + p_idx + 1;
    for (uint64_t t = 0; t < nt; ++t) {
      uint64_t var = terms[2 * t];
      if (var >= n_vars) return 0;
      uint64_t craw = terms[2 * t + 1];
      uint64_t cneg = craw >> 63;
      uint64_t cmag = cneg ? (0ULL - craw) : craw;
      if (cmag != 0 && wlimbs != 0) {
        coeff_buf[0] = cmag;
        uint64_t pl = bn_mul_c(prod_buf, wptr, wlimbs, coeff_buf, 1);
        uint64_t is_neg = wneg ^ cneg;
        uint64_t *acc_ptr = (is_neg ? neg_buf : pos_buf) + var * acc_cap;
        uint64_t *len_ptr = is_neg ? (nlen_buf + var) : (plen_buf + var);
        uint64_t al = *len_ptr;
        uint64_t m = al > pl ? al : pl;
        if (m + 1 > acc_cap) return 0;
        uint64_t sl = bn_add_c(sum_buf, acc_ptr, al, prod_buf, pl);
        memcpy(acc_ptr, sum_buf, (size_t)(sl * sizeof(uint64_t)));
        *len_ptr = sl;
      }
    }
    p_idx += 1 + 2 * nt;
  }
  if (p_idx != plen_w || has_strict == 0) return 0;
  for (uint64_t v = 0; v < n_vars; ++v) {
    uint64_t pl = bn_trim_c(pos_buf + v * acc_cap, plen_buf[v]);
    uint64_t nl = bn_trim_c(neg_buf + v * acc_cap, nlen_buf[v]);
    if (pl != nl) return 0;
    if (pl > 0 && memcmp(pos_buf + v * acc_cap, neg_buf + v * acc_cap,
                         (size_t)(pl * sizeof(uint64_t))) != 0)
      return 0;
  }
  return 1;
}

static uint64_t lfk_check_bytes(const uint8_t *prob_b, uint64_t prob_len,
                                const uint8_t *cert_b, uint64_t cert_len,
                                uint8_t *work_b, uint64_t work_len) {
  if ((prob_len & 7ULL) != 0 || (cert_len & 7ULL) != 0) return 0;
  uint64_t plen_w = prob_len >> 3;
  uint64_t clen_w = cert_len >> 3;
  uint64_t wlen_w = work_len >> 3;
  if (plen_w < 2 || clen_w < 2) return 0;
  const uint64_t *prob = (const uint64_t *)prob_b;
  const uint64_t *cert = (const uint64_t *)cert_b;
  uint64_t *work = (uint64_t *)work_b;
  uint64_t h0 = prob[0];
  if ((h0 & 0xFFFFFFFFULL) != 0x314B464CULL) return 0;
  uint64_t n_vars = h0 >> 32;
  uint64_t h1 = prob[1];
  uint64_t n_hyps = h1 & 0xFFFFFFFFULL;
  uint64_t tot_terms = h1 >> 32;
  if (n_vars == 0 || n_hyps == 0 || n_vars > 0x100000ULL || n_hyps > 0x100000ULL) return 0;
  if (tot_terms > 0x1000000ULL || plen_w != 2 + n_hyps + 2 * tot_terms) return 0;
  uint64_t c0 = cert[0];
  if ((c0 & 0xFFFFFFFFULL) != n_hyps) return 0;
  uint64_t flags = cert[1];
  if (flags == 0) {
    if (clen_w != 2 + n_hyps) return 0;
    uint64_t st = lfk_accum_i128(prob, plen_w, cert, clen_w, work, wlen_w);
    if (st == 2) return lfk_accum_bn(prob, plen_w, cert, clen_w, work, wlen_w);
    return st;
  }
  if (flags == 1) return lfk_accum_bn(prob, plen_w, cert, clen_w, work, wlen_w);
  return 0;
}

static uint64_t order_check_unsat_bytes(const uint8_t *prob_b, uint64_t prob_len,
                                        const uint8_t *aux_b, uint64_t aux_len,
                                        uint8_t *work_b, uint64_t work_len) {
  (void)aux_b;
  (void)aux_len;
  if ((prob_len & 7ULL) != 0) return 0;
  uint64_t plen_w = prob_len >> 3;
  uint64_t wlen_w = work_len >> 3;
  if (plen_w < 2) return 0;
  const uint64_t *prob = (const uint64_t *)prob_b;
  int64_t *dist = (int64_t *)work_b;
  uint64_t h0 = prob[0];
  if ((h0 & 0xFFFFFFFFULL) != 0x3144524FULL) return 0;
  uint64_t n_vars = h0 >> 32;
  uint64_t n_edges = prob[1];
  if (n_vars == 0 || n_vars > 0x100000ULL || n_edges > 0x1000000ULL) return 0;
  if (plen_w != 2 + 2 * n_edges || wlen_w < n_vars) return 0;
  memset(dist, 0, (size_t)(n_vars * sizeof(int64_t)));
  const uint64_t *edges = prob + 2;
  for (uint64_t iter = 0; iter < n_vars; ++iter) {
    uint64_t changed = 0;
    for (uint64_t e = 0; e < n_edges; ++e) {
      uint64_t uv = edges[2 * e];
      uint64_t u = uv & 0xFFFFFFFFULL;
      uint64_t v = uv >> 32;
      if (u >= n_vars || v >= n_vars) return 0;
      uint64_t du = (uint64_t)dist[u];
      uint64_t dv = (uint64_t)dist[v];
      uint64_t k = edges[2 * e + 1];
      uint64_t s = dv + k;
      if ((((dv ^ s) & (k ^ s)) >> 63) != 0) return 0;
      if ((int64_t)s < (int64_t)du) {
        dist[u] = (int64_t)s;
        changed = 1;
      }
    }
    if (changed == 0) return 0;
    if (iter + 1 == n_vars) return 1;
  }
  return 0;
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint8_t *read_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *buf = (uint8_t *)calloc(sz > 0 ? (size_t)sz : 1, 1);
  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
  fclose(f);
  *out_len = (size_t)sz;
  return buf;
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: %s lfk <prob> <cert> <work_bytes> <iters> | ord <prob> <work_bytes> <iters>\n",
            argv[0]);
    return 1;
  }
  volatile uint64_t sink = 0;
  if (strcmp(argv[1], "lfk") == 0 && argc >= 6) {
    size_t plen = 0, clen = 0;
    uint8_t *prob = read_file(argv[2], &plen);
    uint8_t *cert = read_file(argv[3], &clen);
    size_t wlen = (size_t)strtoull(argv[4], NULL, 10);
    int iters = atoi(argv[5]);
    uint8_t *work = (uint8_t *)calloc(wlen > 0 ? wlen : 64, 1);
    uint64_t rc = lfk_check_bytes(prob, plen, cert, clen, work, wlen);
    double best_ms = 1e18;
    for (int r = 0; r < 5; ++r) {
      uint64_t t0 = now_ns();
      for (int i = 0; i < iters; ++i) {
        sink ^= lfk_check_bytes(prob, plen, cert, clen, work, wlen);
      }
      uint64_t t1 = now_ns();
      double ms = (double)(t1 - t0) / 1e6 / (double)iters;
      if (ms < best_ms) best_ms = ms;
    }
    printf("rc=%llu best_ms=%.6f\n", (unsigned long long)rc, best_ms);
    free(prob); free(cert); free(work);
    return (int)(sink & 0);
  } else if (strcmp(argv[1], "ord") == 0 && argc >= 5) {
    size_t plen = 0;
    uint8_t *prob = read_file(argv[2], &plen);
    size_t wlen = (size_t)strtoull(argv[3], NULL, 10);
    int iters = atoi(argv[4]);
    uint8_t *work = (uint8_t *)calloc(wlen > 0 ? wlen : 64, 1);
    uint64_t rc = order_check_unsat_bytes(prob, plen, NULL, 0, work, wlen);
    double best_ms = 1e18;
    for (int r = 0; r < 5; ++r) {
      uint64_t t0 = now_ns();
      for (int i = 0; i < iters; ++i) {
        sink ^= order_check_unsat_bytes(prob, plen, NULL, 0, work, wlen);
      }
      uint64_t t1 = now_ns();
      double ms = (double)(t1 - t0) / 1e6 / (double)iters;
      if (ms < best_ms) best_ms = ms;
    }
    printf("rc=%llu best_ms=%.6f\n", (unsigned long long)rc, best_ms);
    free(prob); free(work);
    return (int)(sink & 0);
  }
  return 1;
}
