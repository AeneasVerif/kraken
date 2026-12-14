#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_H

/*
 * bwen_solver.h - Dual-compiled C0++/C++17 multi-tier solver for Tier 1 (BWEN)
 * and Tier 2 (ELITIST_L12, GROUP_SGL_L2) convex optimization + certified exit.
 * Strict C0: <= 6 args, 0 recursion/malloc/&local/local arrays, <= 100 cols.
 */

#include "bwen_checker.h"

#define BWEN_AA_MAX_M            5u
#define BWEN_AA_MAX_WS        1024ULL
#define BWEN_COV_MAX_CAP       192ULL
#define BWEN_FLAG_NO_SCREEN      0x100ULL
#define BWEN_FLAG_PROPOSAL_ONLY  0x200ULL
#define BWEN_FLAG_SCALE_TOL      0x400ULL
#define BWEN_GCACHE_MAGIC        0x4743414348453130ULL

typedef struct {
  f64 tol;
  u64 max_iters;
  u32 anderson_m;
  u32 enable_screen;
  u32 check_freq;
  u32 warm_start;
} BwenSolveCfg;

/* Exact 264-byte layout matching Cases.lean bwenSolverWorkBytes (464 = 64+104+32+264) */
typedef struct {
  BwenCertOut cert;
  f64 *beta;
  f64 *theta;
  u8 *screen;
  f64 *col_norm2;
  f64 *col_norm_hi;
  f64 *grp_lip;
  f64 *grp_frob;
  f64 *r;
  f64 *work_2n;
  f64 *beta_prev;
  f64 *beta_tmp;
  f64 *r_tmp;
  u8 *ws_grp;
  u8 *ws_coord;
  u8 *extra_pool;
  f64 *aa_mat;
  f64 *v_r;
  u64 *ws_list;
  u64 extra_bytes;
  u64 ws_len;
  u64 iters;
  f64 alpha_tmp;
  u32 aa_cap;
  u32 aa_len;
  u32 r_hist_len;
  u32 dual_k_cap;
} BwenSolveState;

/* Core minimum scratch size (m == 0), byte-identical to Cases.lean */
BWEN_FN u64 bwen_solver_core_bytes(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM ||
      n_groups > p) {
    return 0ULL;
  }
  u64 ng = (n_groups == 0ULL) ? 1ULL : n_groups;
  u64 sz = BWEN_OUT_HDR_BYTES;
  sz = sz + p * 8ULL;                                 /* beta */
  sz = sz + n * 8ULL;                                 /* theta */
  sz = sz + bwen_align8(p);                           /* screen */
  sz = sz + bwen_align8((u64)sizeof(BwenProb));       /* prob */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveCfg));   /* cfg */
  sz = sz + bwen_align8((u64)sizeof(BwenSolveState)); /* st */
  sz = sz + p * 8ULL;                                 /* col_norm2 */
  sz = sz + p * 8ULL;                                 /* col_norm_hi */
  sz = sz + ng * 8ULL;                                /* grp_lip */
  sz = sz + ng * 8ULL;                                /* grp_frob */
  sz = sz + n * 8ULL;                                 /* r */
  sz = sz + 2ULL * n * 8ULL;                          /* work_2n */
  sz = sz + p * 8ULL;                                 /* beta_prev */
  sz = sz + p * 8ULL;                                 /* beta_tmp */
  sz = sz + n * 8ULL;                                 /* r_tmp */
  sz = sz + bwen_align8(ng);                          /* ws_grp */
  sz = sz + bwen_align8(p);                           /* ws_coord */
  return sz;
}

/*
 * Exact scratch size in bytes for bwen_solve_and_check_bytes / bwen_solve_buf.
 * Byte-identical to Cases.lean bwenSolverWorkBytes for all m == 0 and all n <= p.
 * For n > p with m > 0, requests extra space for dual extrapolation + Gram cache.
 */
BWEN_FN u64 bwen_solver_work_bytes(u64 n, u64 p, u64 n_groups,
                                   u32 anderson_m) {
  u64 sz = bwen_solver_core_bytes(n, p, n_groups);
  if (sz == 0ULL) { return 0ULL; }
  u64 m = (anderson_m > BWEN_AA_MAX_M) ? (u64)BWEN_AA_MAX_M : (u64)anderson_m;
  if (m > 0ULL) {
    u64 std_extra = (2ULL * (m + 1ULL) * p + m * m + 2ULL * m) * 8ULL;
    if (n > p) {
      u64 cap_d = (p < BWEN_AA_MAX_WS) ? p : BWEN_AA_MAX_WS;
      u64 cc = n / 2ULL;
      if (cc > p) { cc = p; }
      if (cc > BWEN_COV_MAX_CAP) { cc = BWEN_COV_MAX_CAP; }
      u64 cov_bytes = (cc * cc + 3ULL * cc + p) * 8ULL + bwen_align8(p * 4ULL);
      u64 aa_words = (2ULL * (m + 1ULL) + 2ULL) * cap_d;
      u64 n_extra = (3ULL * p + 35ULL + 7ULL * n + aa_words) * 8ULL + cov_bytes;
      if (n_extra > std_extra) { std_extra = n_extra; }
    }
    sz = sz + std_extra;
  }
  return sz;
}

/* Deterministic extra-pool layout helpers (all carved inside st->extra_pool) */
BWEN_FN u64 bwen_pool_mat_bytes(u64 extra_bytes, u64 p) {
  u64 full_mat = 35ULL * 8ULL;
  if (extra_bytes >= full_mat + 3ULL * p * 8ULL) { return full_mat; }
  return 0ULL;
}

BWEN_FN u64 bwen_pool_dual_off(u64 p) {
  return 35ULL * 8ULL + 3ULL * p * 8ULL;
}

BWEN_FN u32 bwen_pool_dual_k(const BwenSolveState *st, u64 n, u64 p) {
  u64 base = bwen_pool_dual_off(p);
  if (st->extra_pool == NULL || st->extra_bytes < base) { return 0u; }
  u64 rem = st->extra_bytes - base;
  if (rem >= 7ULL * n * 8ULL) { return 5u; }
  if (rem >= 4ULL * n * 8ULL) { return 2u; }
  return 0u;
}

BWEN_FN u64 bwen_pool_cov_off(const BwenSolveState *st, u64 n, u64 p) {
  u64 base = bwen_pool_dual_off(p);
  u64 dk = (u64)st->dual_k_cap;
  if (dk > 0ULL) { base = base + (dk + 2ULL) * n * 8ULL; }
  return base;
}

BWEN_FN u64 bwen_pool_cov_bytes(u64 cc, u64 p) {
  if (cc == 0ULL) { return 0ULL; }
  return (cc * cc + 3ULL * cc + p) * 8ULL + bwen_align8(p * 4ULL);
}

BWEN_FN u64 bwen_pool_cov_cap(const BwenProb *prob, const BwenSolveState *st) {
  if (prob->n_groups != 0ULL || prob->n < 64ULL || st->extra_pool == NULL) { return 0ULL; }
  u64 off = bwen_pool_cov_off(st, prob->n, prob->p);
  if (st->extra_bytes <= off) { return 0ULL; }
  u64 rem = st->extra_bytes - off;
  u64 max_cc = prob->n / 2ULL;
  if (max_cc > prob->p) { max_cc = prob->p; }
  if (max_cc > BWEN_COV_MAX_CAP) { max_cc = BWEN_COV_MAX_CAP; }
  if (max_cc == 0ULL) { return 0ULL; }
  u64 aa_need_d = (prob->p > prob->n)
                      ? ((prob->p < 512ULL) ? prob->p : 512ULL)
                      : max_cc;
  u64 aa_reserve = 14ULL * aa_need_d * 8ULL;
  if (rem >= bwen_pool_cov_bytes(max_cc, prob->p) + aa_reserve) { return max_cc; }
  if (max_cc > 96ULL && rem >= bwen_pool_cov_bytes(96ULL, prob->p) + aa_reserve) { return 96ULL; }
  if (max_cc > 64ULL && rem >= bwen_pool_cov_bytes(64ULL, prob->p) + aa_reserve) { return 64ULL; }
  return 0ULL;
}

/* Lazy Tier-2 Group Gram Cache carved from extra_pool when n_groups > 0 (cov_cap == 0) */
BWEN_FN u64 bwen_pool_gcache_bytes(const BwenProb *prob, const BwenSolveState *st) {
  if (prob->n_groups == 0ULL || st->extra_pool == NULL) { return 0ULL; }
  u64 off = bwen_pool_cov_off(st, prob->n, prob->p);
  if (st->extra_bytes <= off) { return 0ULL; }
  u64 rem = st->extra_bytes - off;
  u64 aa_need_d = (prob->p < 512ULL) ? prob->p : 512ULL;
  u64 aa_res = 14ULL * aa_need_d * 8ULL;
  u64 min_hdr = 24ULL + bwen_align8(prob->n_groups * 4ULL) + 64ULL * 8ULL;
  if (rem < aa_res + min_hdr) { return 0ULL; }
  return (rem - aa_res) & ~7ULL;
}

BWEN_FN u64 bwen_pool_aa_off(const BwenProb *prob, const BwenSolveState *st) {
  u64 off = bwen_pool_cov_off(st, prob->n, prob->p);
  u64 cc = bwen_pool_cov_cap(prob, st);
  if (cc > 0ULL) {
    off = off + bwen_pool_cov_bytes(cc, prob->p);
  } else {
    off = off + bwen_pool_gcache_bytes(prob, st);
  }
  return off;
}

BWEN_FN u64 bwen_pool_aa_max_dim(const BwenProb *prob, const BwenSolveState *st) {
  if (st->aa_cap == 0u || st->extra_pool == NULL) { return 0ULL; }
  u64 off = bwen_pool_aa_off(prob, st);
  if (st->extra_bytes <= off) { return 0ULL; }
  u64 rem = st->extra_bytes - off;
  u64 stride = (2ULL * ((u64)st->aa_cap + 1ULL) + 2ULL) * 8ULL;
  u64 d = rem / stride;
  if (d > prob->p) { d = prob->p; }
  if (d > BWEN_AA_MAX_WS) { d = BWEN_AA_MAX_WS; }
  return d;
}

/*
 * 3-tier dot product (`n >= 256`: 2x v8f64; `16 <= n < 256`: 2x v4f64; `n < 16`: 4x scalar):
 *   - Under LeanQbe C0: explicit c0_v8f64_fma / c0_v4f64_fma -> verified EVEX-512 / VEX256
 *     vfmadd231pd (on AVX2 targets, Legal splits v8f64 cleanly into 2x v4f64 with 0 spills).
 *   - Under host GCC/Clang: __AVX512F__ maps to _mm512_fmadd_pd, __AVX2__+__FMA__ maps to
 *     _mm256_fmadd_pd; non-AVX2 falls back to clean mul+add so -O3 never calls libm fma().
 */
static inline f64 bwen_fast_dot(const f64 *a, const f64 *b, u64 n) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 acc0 = c0_v8f64_zero();
    v8f64 acc1 = c0_v8f64_zero();
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      acc0 = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc0);
      acc1 = c0_v8f64_fma(c0_v8f64_loadu(a + i + 8ULL),
                          c0_v8f64_loadu(b + i + 8ULL), acc1);
      i = i + 16ULL;
    }
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc0 = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc0);
      i = i + 8ULL;
    }
    f64 s = c0_v8f64_hsum(c0_v8f64_add(acc0, acc1));
    while (i < n) { s = c0_f64_fma(a[i], b[i], s); i = i + 1ULL; }
    return s;
  }
  if (n >= 16ULL) {
    v4f64 acc0 = c0_v4f64_zero();
    v4f64 acc1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      acc1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL),
                          c0_v4f64_loadu(b + i + 4ULL), acc1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      i = i + 4ULL;
    }
    f64 s = c0_v4f64_hsum(c0_v4f64_add(acc0, acc1));
    while (i < n) { s = c0_f64_fma(a[i], b[i], s); i = i + 1ULL; }
    return s;
  }
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = c0_f64_fma(a[i], b[i], s0);
    s1 = c0_f64_fma(a[i + 1ULL], b[i + 1ULL], s1);
    s2 = c0_f64_fma(a[i + 2ULL], b[i + 2ULL], s2);
    s3 = c0_f64_fma(a[i + 3ULL], b[i + 3ULL], s3);
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) { s = c0_f64_fma(a[i], b[i], s); i = i + 1ULL; }
  return s;
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = s0 + a[i] * b[i];
    s1 = s1 + a[i + 1ULL] * b[i + 1ULL];
    s2 = s2 + a[i + 2ULL] * b[i + 2ULL];
    s3 = s3 + a[i + 3ULL] * b[i + 3ULL];
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
  while (i < n) { s = s + a[i] * b[i]; i = i + 1ULL; }
  return s;
#endif
}

/* Fused 2-vector 3-tier dot product: computes <a, b0> and <a, b1> in ONE read of a */
static inline void bwen_fast_dot2(const f64 *a, const f64 *b0, const f64 *b1,
                                  u64 n, f64 *o0, f64 *o1) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  f64 s = 0.0;
  f64 t = 0.0;
  if (n >= 256ULL) {
    v8f64 vs0 = c0_v8f64_zero();
    v8f64 vs1 = c0_v8f64_zero();
    v8f64 vt0 = c0_v8f64_zero();
    v8f64 vt1 = c0_v8f64_zero();
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      v8f64 va0 = c0_v8f64_loadu(a + i);
      vs0 = c0_v8f64_fma(va0, c0_v8f64_loadu(b0 + i), vs0);
      vt0 = c0_v8f64_fma(va0, c0_v8f64_loadu(b1 + i), vt0);
      v8f64 va1 = c0_v8f64_loadu(a + i + 8ULL);
      vs1 = c0_v8f64_fma(va1, c0_v8f64_loadu(b0 + i + 8ULL), vs1);
      vt1 = c0_v8f64_fma(va1, c0_v8f64_loadu(b1 + i + 8ULL), vt1);
      i = i + 16ULL;
    }
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v8f64 va = c0_v8f64_loadu(a + i);
      vs0 = c0_v8f64_fma(va, c0_v8f64_loadu(b0 + i), vs0);
      vt0 = c0_v8f64_fma(va, c0_v8f64_loadu(b1 + i), vt0);
      i = i + 8ULL;
    }
    s = c0_v8f64_hsum(c0_v8f64_add(vs0, vs1));
    t = c0_v8f64_hsum(c0_v8f64_add(vt0, vt1));
  } else if (n >= 16ULL) {
    v4f64 vs0 = c0_v4f64_zero();
    v4f64 vs1 = c0_v4f64_zero();
    v4f64 vt0 = c0_v4f64_zero();
    v4f64 vt1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 va0 = c0_v4f64_loadu(a + i);
      v4f64 va1 = c0_v4f64_loadu(a + i + 4ULL);
      vs0 = c0_v4f64_fma(va0, c0_v4f64_loadu(b0 + i), vs0);
      vs1 = c0_v4f64_fma(va1, c0_v4f64_loadu(b0 + i + 4ULL), vs1);
      vt0 = c0_v4f64_fma(va0, c0_v4f64_loadu(b1 + i), vt0);
      vt1 = c0_v4f64_fma(va1, c0_v4f64_loadu(b1 + i + 4ULL), vt1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 va = c0_v4f64_loadu(a + i);
      vs0 = c0_v4f64_fma(va, c0_v4f64_loadu(b0 + i), vs0);
      vt0 = c0_v4f64_fma(va, c0_v4f64_loadu(b1 + i), vt0);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(c0_v4f64_add(vs0, vs1));
    t = c0_v4f64_hsum(c0_v4f64_add(vt0, vt1));
  } else {
    f64 s0 = 0.0;
    f64 s1 = 0.0;
    f64 t0 = 0.0;
    f64 t1 = 0.0;
    u64 n2 = n & ~1ULL;
    while (i < n2) {
      f64 a0 = a[i];
      f64 a1 = a[i + 1ULL];
      s0 = c0_f64_fma(a0, b0[i], s0);
      s1 = c0_f64_fma(a1, b0[i + 1ULL], s1);
      t0 = c0_f64_fma(a0, b1[i], t0);
      t1 = c0_f64_fma(a1, b1[i + 1ULL], t1);
      i = i + 2ULL;
    }
    s = s0 + s1;
    t = t0 + t1;
  }
  while (i < n) {
    f64 ai = a[i];
    s = c0_f64_fma(ai, b0[i], s);
    t = c0_f64_fma(ai, b1[i], t);
    i = i + 1ULL;
  }
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 t0 = 0.0;
  f64 t1 = 0.0;
  u64 n2 = n & ~1ULL;
  while (i < n2) {
    f64 a0 = a[i];
    f64 a1 = a[i + 1ULL];
    s0 = s0 + a0 * b0[i];
    s1 = s1 + a1 * b0[i + 1ULL];
    t0 = t0 + a0 * b1[i];
    t1 = t1 + a1 * b1[i + 1ULL];
    i = i + 2ULL;
  }
  f64 s = s0 + s1;
  f64 t = t0 + t1;
  while (i < n) {
    f64 ai = a[i];
    s = s + ai * b0[i];
    t = t + ai * b1[i];
    i = i + 1ULL;
  }
#endif
  o0[0ULL] = s;
  o1[0ULL] = t;
}

/* 4-column register-blocked dot: out4[k] = <X_base + k*n, r> (k=0..3)
 * Uses 4 independent v4f64/f64 FMA accumulators (0 spills on AVX2/Zen 3). */
static inline void bwen_fast_dot4(const f64 *X_base, u64 n, const f64 *r,
                                  f64 *out4) {
  const f64 *x0 = X_base;
  const f64 *x1 = X_base + n;
  const f64 *x2 = X_base + 2ULL * n;
  const f64 *x3 = X_base + 3ULL * n;
  u64 i = 0ULL;
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 a0 = c0_v4f64_zero();
    v4f64 a1 = c0_v4f64_zero();
    v4f64 a2 = c0_v4f64_zero();
    v4f64 a3 = c0_v4f64_zero();
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 vr = c0_v4f64_loadu(r + i);
      a0 = c0_v4f64_fma(vr, c0_v4f64_loadu(x0 + i), a0);
      a1 = c0_v4f64_fma(vr, c0_v4f64_loadu(x1 + i), a1);
      a2 = c0_v4f64_fma(vr, c0_v4f64_loadu(x2 + i), a2);
      a3 = c0_v4f64_fma(vr, c0_v4f64_loadu(x3 + i), a3);
      i = i + 4ULL;
    }
    s0 = c0_v4f64_hsum(a0);
    s1 = c0_v4f64_hsum(a1);
    s2 = c0_v4f64_hsum(a2);
    s3 = c0_v4f64_hsum(a3);
  }
  while (i < n) {
    f64 ri = r[i];
    s0 = c0_f64_fma(x0[i], ri, s0);
    s1 = c0_f64_fma(x1[i], ri, s1);
    s2 = c0_f64_fma(x2[i], ri, s2);
    s3 = c0_f64_fma(x3[i], ri, s3);
    i = i + 1ULL;
  }
#else
  while (i < n) {
    f64 ri = r[i];
    s0 = s0 + x0[i] * ri;
    s1 = s1 + x1[i] * ri;
    s2 = s2 + x2[i] * ri;
    s3 = s3 + x3[i] * ri;
    i = i + 1ULL;
  }
#endif
  out4[0ULL] = s0;
  out4[1ULL] = s1;
  out4[2ULL] = s2;
  out4[3ULL] = s3;
}

/* 3-tier AXPY: dst[i] += scale * src[i] (n>=256: 2x v8f64; >=128: 2x v4f64; <128: scalar) */
static inline void bwen_fast_axpy(f64 *dst, const f64 *src, f64 scale, u64 n) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 vsc = c0_v8f64_splat(scale);
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      v8f64 d0 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i), c0_v8f64_loadu(dst + i));
      v8f64 d1 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i + 8ULL),
                              c0_v8f64_loadu(dst + i + 8ULL));
      c0_v8f64_storeu(dst + i, d0);
      c0_v8f64_storeu(dst + i + 8ULL, d1);
      i = i + 16ULL;
    }
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v8f64 d0 = c0_v8f64_fma(vsc, c0_v8f64_loadu(src + i), c0_v8f64_loadu(dst + i));
      c0_v8f64_storeu(dst + i, d0);
      i = i + 8ULL;
    }
  } else if (n >= 32ULL) {
    v4f64 vsc = c0_v4f64_splat(scale);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i), c0_v4f64_loadu(dst + i));
      v4f64 d1 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i + 4ULL),
                              c0_v4f64_loadu(dst + i + 4ULL));
      c0_v4f64_storeu(dst + i, d0);
      c0_v4f64_storeu(dst + i + 4ULL, d1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i), c0_v4f64_loadu(dst + i));
      c0_v4f64_storeu(dst + i, d0);
      i = i + 4ULL;
    }
  } else {
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      dst[i] = c0_f64_fma(scale, src[i], dst[i]);
      dst[i + 1ULL] = c0_f64_fma(scale, src[i + 1ULL], dst[i + 1ULL]);
      dst[i + 2ULL] = c0_f64_fma(scale, src[i + 2ULL], dst[i + 2ULL]);
      dst[i + 3ULL] = c0_f64_fma(scale, src[i + 3ULL], dst[i + 3ULL]);
      i = i + 4ULL;
    }
  }
  while (i < n) { dst[i] = c0_f64_fma(scale, src[i], dst[i]); i = i + 1ULL; }
#else
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    dst[i] = dst[i] + scale * src[i];
    dst[i + 1ULL] = dst[i + 1ULL] + scale * src[i + 1ULL];
    dst[i + 2ULL] = dst[i + 2ULL] + scale * src[i + 2ULL];
    dst[i + 3ULL] = dst[i + 3ULL] + scale * src[i + 3ULL];
    i = i + 4ULL;
  }
  while (i < n) { dst[i] = dst[i] + scale * src[i]; i = i + 1ULL; }
#endif
}

/* Exact residual refresh: r = y - X * beta (sparse-aware over beta[j] != 0) */
BWEN_FN void bwen_refresh_residual(const BwenProb *prob,
                                   const f64 *beta, f64 *r) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 i = 0ULL;
  while (i < n) { r[i] = prob->y[i]; i = i + 1ULL; }
  u64 j = 0ULL;
  while (j < p) {
    f64 bj = beta[j];
    if (bj != 0.0) { bwen_fast_axpy(r, prob->X + j * n, -bj, n); }
    j = j + 1ULL;
  }
}

/* Fast RN-even primal objective evaluation (for monotone safeguard) */
BWEN_FN f64 bwen_eval_primal_fast(const BwenProb *prob,
                                  const f64 *beta, const f64 *r) {
  u64 n = prob->n;
  f64 obj = 0.5 * bwen_fast_dot(r, r, n);
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    f64 l1 = 0.0;
    f64 l2sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 bj = beta[j];
      if (bj > 0.0) {
        obj = obj + prob->lam_pos[j] * bj;
      } else if (bj < 0.0) {
        obj = obj + prob->lam_neg[j] * (-bj);
      }
      if (prob->rho[j] > 0.0 && bj != 0.0) { obj = obj + 0.5 * prob->rho[j] * bj * bj; }
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        l1 = l1 + iv_abs(bj);
      } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        l2sq = l2sq + bj * bj;
      }
      j = j + 1ULL;
    }
    if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
      obj = obj + 0.5 * gw * l1 * l1;
    } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
      obj = obj + gw * c0_f64_sqrt(l2sq);
    }
    g = g + 1ULL;
  }
  return obj;
}

/* Exact 1D scalar coordinate update with effective (lp, ln, rho_eff) */
static inline f64 bwen_scalar_prox_step(f64 c_j, f64 a_j, f64 lp, f64 ln,
                                        f64 lo_j, f64 hi_j) {
  if (!(a_j > 0.0)) { return iv_clamp(0.0, lo_j, hi_j); }
  f64 x_unc = 0.0;
  if (c_j > lp) {
    x_unc = (c_j - lp) / a_j;
  } else if (c_j < -ln) {
    x_unc = (c_j + ln) / a_j;
  }
  return iv_clamp(x_unc, lo_j, hi_j);
}

/*
 * Standalone exact duplicate-free covering CCD cycle over j = 0 .. p-1.
 * Directly implements `ccdCycle` for the safeguarded monotone tier
 * (`BwenConvergence.certifiedSafeguarded_contractive_floor`).
 */
BWEN_FN f64 bwen_monotone_ccd_cycle(const BwenProb *prob, f64 *beta,
                                    f64 *r, const f64 *col_norm2) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 max_diff = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 old_b = beta[j];
    f64 lj2 = col_norm2[j];
    f64 a_j = lj2 + prob->rho[j];
    f64 c_j = bwen_fast_dot(xj, r, n) + lj2 * old_b;
    f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                      prob->lam_neg[j], prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      beta[j] = new_b;
      bwen_fast_axpy(r, xj, -diff, n);
      f64 ad = iv_abs(diff);
      if (ad > max_diff) { max_diff = ad; }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* Soft-threshold helper for asymmetric L1 */
static inline f64 bwen_st(f64 z, f64 lp, f64 ln) {
  if (z > lp) { return z - lp; }
  if (z < -ln) { return z + ln; }
  return 0.0;
}

/* Full p-column X^T vec using 4-way AVX2 bwen_fast_dot4 + scalar tail */
BWEN_FN void bwen_fill_xt_vec(const BwenProb *prob, const f64 *vec, f64 *dst) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j + 4ULL <= p) { bwen_fast_dot4(prob->X + j * n, n, vec, dst + j); j = j + 4ULL; }
  while (j < p) { dst[j] = bwen_fast_dot(prob->X + j * n, vec, n); j = j + 1ULL; }
}

/* Fill symmetric dg x dg Gram matrix G_g = X_g^T X_g into dst */
BWEN_FN void bwen_fill_grp_gram(const BwenProb *prob, const BwenSolveState *st,
                                u64 g, f64 *Gg) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 dg = bwen_grp_end(prob, g) - g0;
  u64 a = 0ULL;
  while (a < dg) {
    const f64 *xa = prob->X + (g0 + a) * n;
    Gg[a * dg + a] = st->col_norm2[g0 + a];
    u64 b = 0ULL;
    while (b + 4ULL <= a) {
      f64 *row = Gg + a * dg + b;
      bwen_fast_dot4(prob->X + (g0 + b) * n, n, xa, row);
      Gg[b * dg + a] = row[0ULL];
      Gg[(b + 1ULL) * dg + a] = row[1ULL];
      Gg[(b + 2ULL) * dg + a] = row[2ULL];
      Gg[(b + 3ULL) * dg + a] = row[3ULL];
      b = b + 4ULL;
    }
    while (b < a) {
      f64 dot = bwen_fast_dot(xa, prob->X + (g0 + b) * n, n);
      Gg[a * dg + b] = dot;
      Gg[b * dg + a] = dot;
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }
}

/* 3-probe spectral upper bound ||G_g||_2 with max_diag & Frobenius floors */
BWEN_FN f64 bwen_gram_power_lip(const f64 *Gg, u64 dg, f64 frob, f64 *v, f64 *w) {
  f64 eig = 0.0;
  f64 max_diag = 0.0;
  u64 a = 0ULL;
  while (a < dg) {
    if (Gg[a * dg + a] > max_diag) { max_diag = Gg[a * dg + a]; }
    a = a + 1ULL;
  }
  f64 inv_s = 1.0 / c0_f64_sqrt((f64)dg);
  u32 probe = 0u;
  while (probe < 3u) {
    if (probe < 2u) {
      a = 0ULL;
      while (a < dg) {
        v[a] = (probe == 1u && (a & 1ULL) != 0ULL) ? -inv_s : inv_s;
        a = a + 1ULL;
      }
    } else {
      f64 vn2 = 0.0;
      a = 0ULL;
      while (a < dg) {
        f64 va = (f64)(a + 1ULL) * (((a % 3ULL) == 0ULL) ? -1.0 : 1.0);
        v[a] = va;
        vn2 = vn2 + va * va;
        a = a + 1ULL;
      }
      f64 inv_v = 1.0 / c0_f64_sqrt(vn2);
      a = 0ULL;
      while (a < dg) { v[a] = v[a] * inv_v; a = a + 1ULL; }
    }
    f64 p_eig = frob;
    u32 it = 0u;
    while (it < 24u) {
      f64 w2 = 0.0;
      f64 vw = 0.0;
      a = 0ULL;
      while (a < dg) {
        f64 s = bwen_fast_dot(Gg + a * dg, v, dg);
        w[a] = s; w2 = w2 + s * s; vw = vw + v[a] * s;
        a = a + 1ULL;
      }
      if (!(w2 > 0.0)) { p_eig = 0.0; break; }
      p_eig = (vw > 0.0) ? vw : c0_f64_sqrt(w2);
      f64 inv_w = 1.0 / c0_f64_sqrt(w2);
      a = 0ULL;
      while (a < dg) { v[a] = w[a] * inv_w; a = a + 1ULL; }
      it = it + 1u;
    }
    if (p_eig > eig) { eig = p_eig; }
    probe = probe + 1u;
  }
  if (max_diag > eig) { eig = max_diag; }
  f64 est = 1.02 * eig;
  if (est < 1e-12 * frob) { est = frob; }
  return (est < frob) ? est : frob;
}

/* Build symmetric dg x dg Gram G_g in st->work_2n and return ||G_g||_2 (dg <= 16) */
BWEN_FN f64 bwen_build_grp_gram_and_lip(const BwenProb *prob,
                                        BwenSolveState *st, u64 g) {
  u64 dg = bwen_grp_end(prob, g) - bwen_grp_start(prob, g);
  f64 *Gg = st->work_2n;
  bwen_fill_grp_gram(prob, st, g, Gg);
  return bwen_gram_power_lip(Gg, dg, st->grp_frob[g], Gg + dg * dg, Gg + dg * dg + dg);
}

/* Lazy spectral norm ||X_g||_2^2 on GROUP_SGL blocks (exact dg x dg Gram for dg <= 16) */
BWEN_FN f64 bwen_compute_grp_lip(const BwenProb *prob,
                                 BwenSolveState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u64 dg = g1 - g0;
  f64 frob = st->grp_frob[g];
  if (dg <= 1ULL || !(frob > 0.0)) { return frob; }
  if (dg <= 16ULL && dg * dg + 2ULL * dg <= 2ULL * n) {
    return bwen_build_grp_gram_and_lip(prob, st, g);
  }
  f64 *v = st->beta_tmp + g0;
  f64 *u = st->r_tmp;
  f64 eig = 0.0;
  f64 max_diag = 0.0;
  u64 k = 0ULL;
  while (k < dg) {
    if (st->col_norm2[g0 + k] > max_diag) { max_diag = st->col_norm2[g0 + k]; }
    k = k + 1ULL;
  }
  f64 inv_s = 1.0 / c0_f64_sqrt((f64)dg);
  u32 probe = 0u;
  while (probe < 3u) {
    if (probe < 2u) {
      k = 0ULL;
      while (k < dg) {
        v[k] = (probe == 1u && (k & 1ULL) != 0ULL) ? -inv_s : inv_s;
        k = k + 1ULL;
      }
    } else {
      f64 vn2 = 0.0;
      k = 0ULL;
      while (k < dg) {
        f64 vk = (f64)(k + 1ULL) * (((k % 3ULL) == 0ULL) ? -1.0 : 1.0);
        v[k] = vk;
        vn2 = vn2 + vk * vk;
        k = k + 1ULL;
      }
      f64 inv_v = 1.0 / c0_f64_sqrt(vn2);
      k = 0ULL;
      while (k < dg) { v[k] = v[k] * inv_v; k = k + 1ULL; }
    }
    f64 p_eig = frob;
    u32 it = 0u;
    while (it < 16u) {
      u64 i = 0ULL;
      while (i < n) { u[i] = 0.0; i = i + 1ULL; }
      k = 0ULL;
      while (k < dg) {
        if (v[k] != 0.0) { bwen_fast_axpy(u, prob->X + (g0 + k) * n, v[k], n); }
        k = k + 1ULL;
      }
      f64 u2 = bwen_fast_dot(u, u, n);
      if (!(u2 > 0.0)) {
        p_eig = 0.0;
        break;
      }
      p_eig = u2;
      f64 w2 = 0.0;
      k = 0ULL;
      while (k + 4ULL <= dg) {
        bwen_fast_dot4(prob->X + (g0 + k) * n, n, u, v + k);
        w2 = w2 + v[k] * v[k] + v[k + 1ULL] * v[k + 1ULL] +
             v[k + 2ULL] * v[k + 2ULL] + v[k + 3ULL] * v[k + 3ULL];
        k = k + 4ULL;
      }
      while (k < dg) {
        f64 wk = bwen_fast_dot(prob->X + (g0 + k) * n, u, n);
        v[k] = wk;
        w2 = w2 + wk * wk;
        k = k + 1ULL;
      }
      if (!(w2 > 0.0)) { break; }
      f64 inv_w = 1.0 / c0_f64_sqrt(w2);
      k = 0ULL;
      while (k < dg) { v[k] = v[k] * inv_w; k = k + 1ULL; }
      it = it + 1u;
    }
    if (p_eig > eig) { eig = p_eig; }
    probe = probe + 1u;
  }
  if (max_diag > eig) { eig = max_diag; }
  f64 est = 1.02 * eig;
  if (est < 1e-12 * frob) { est = frob; }
  return (est < frob) ? est : frob;
}

/* Exact BWEN coordinate j update (respecting screen mask); returns |delta| */
static inline f64 bwen_update_coord_bwen(const BwenProb *prob,
                                         BwenSolveState *st, u64 j) {
  if (st->screen[j] != BWEN_SCREEN_ACTIVE) { return 0.0; }
  u64 n = prob->n;
  const f64 *xj = prob->X + j * n;
  f64 old_b = st->beta[j];
  f64 lj2 = st->col_norm2[j];
  f64 a_j = lj2 + prob->rho[j];
  f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
  f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                    prob->lam_neg[j], prob->lo[j], prob->hi[j]);
  f64 diff = new_b - old_b;
  if (diff != 0.0) {
    st->beta[j] = new_b;
    bwen_fast_axpy(st->r, xj, -diff, n);
  }
  return iv_abs(diff);
}

/* Exact O(dg^2) sorted Elitist L12 block-prox step (dg <= 32, pure group) */
BWEN_FN f64 bwen_elitist_prox_step(const BwenProb *prob, BwenSolveState *st,
                                   u64 g, u32 ignore_screen,
                                   const f64 *grad_neg, f64 *d_step) {
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u64 dg = g1 - g0;
  f64 gw = bwen_grp_weight(prob, g);
  f64 Lg = st->grp_lip[g];
  f64 *u_val = d_step + dg;
  f64 *u_sort = u_val + dg;
  f64 *s_sgn = u_sort + dg;

  u64 k = 0ULL;
  while (k < dg) {
    u64 jj = g0 + k;
    f64 uk = 0.0;
    f64 sk = 0.0;
    if (ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE) {
      f64 zj = Lg * st->beta[jj] + grad_neg[k];
      if (zj > prob->lam_pos[jj]) {
        sk = 1.0;
        uk = zj - prob->lam_pos[jj];
      } else if (zj < -prob->lam_neg[jj]) {
        sk = -1.0;
        uk = -zj - prob->lam_neg[jj];
      }
    }
    u_val[k] = uk;
    s_sgn[k] = sk;
    /* Insertion-sort descending into u_sort[0..k] */
    u64 pos = k;
    while (pos > 0ULL && u_sort[pos - 1ULL] < uk) {
      u_sort[pos] = u_sort[pos - 1ULL];
      pos = pos - 1ULL;
    }
    u_sort[pos] = uk;
    k = k + 1ULL;
  }

  f64 psum = 0.0;
  f64 tau = 0.0;
  u64 m = 0ULL;
  while (m < dg) {
    f64 um = u_sort[m];
    if (!(um > 0.0)) { break; }
    psum = psum + um;
    f64 t_cand = (gw * psum) / (Lg + gw * (f64)(m + 1ULL));
    if (um > t_cand) {
      tau = t_cand;
    } else {
      break;
    }
    m = m + 1ULL;
  }

  f64 inv_L = 1.0 / Lg;
  f64 step_md = 0.0;
  k = 0ULL;
  while (k < dg) {
    u64 jj = g0 + k;
    f64 diff = 0.0;
    if (ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE) {
      f64 nb = (u_val[k] > tau) ? (s_sgn[k] * (u_val[k] - tau) * inv_L) : 0.0;
      diff = nb - st->beta[jj];
      st->beta[jj] = nb;
      f64 ad = iv_abs(diff);
      if (ad > step_md) { step_md = ad; }
    }
    d_step[k] = diff;
    k = k + 1ULL;
  }
  return step_md;
}

/* Exact block-prox (pure dg <= 32) or scalar CCD update for ELITIST_L12 block g */
BWEN_FN f64 bwen_update_group_elitist(const BwenProb *prob,
                                      BwenSolveState *st, u64 g,
                                      u32 ignore_screen) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u64 dg = g1 - g0;
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) {
    f64 md = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        const f64 *xj = prob->X + j * n;
        f64 ob = st->beta[j];
        f64 lj2 = st->col_norm2[j];
        f64 cj = bwen_fast_dot(xj, st->r, n) + lj2 * ob;
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[j], prob->lam_pos[j],
                                       prob->lam_neg[j], prob->lo[j], prob->hi[j]);
        f64 d = nb - ob;
        if (d != 0.0) {
          st->beta[j] = nb;
          bwen_fast_axpy(st->r, xj, -d, n);
          f64 ad = iv_abs(d);
          if (ad > md) { md = ad; }
        }
      }
      j = j + 1ULL;
    }
    return md;
  }

  /* Fast exact O(|g| log |g|) block-prox + lazy dg x dg Gram micro-steps */
  if (dg >= 2ULL && dg <= 32ULL && dg * dg + 5ULL * dg <= 2ULL * n &&
      st->grp_frob[g] > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
    bool any_act = false;
    u64 k = 0ULL;
    while (k < dg) {
      if (ignore_screen != 0u || st->screen[g0 + k] == BWEN_SCREEN_ACTIVE) {
        any_act = true;
        break;
      }
      k = k + 1ULL;
    }
    if (!any_act) { return 0.0; }
    bool built_gram = false;
    if (st->grp_lip[g] < 0.0) {
      st->grp_lip[g] = bwen_build_grp_gram_and_lip(prob, st, g);
      built_gram = true;
    }
    if (st->grp_lip[g] > 0.0) {
      f64 *grad_neg = st->beta_tmp + g0;
      k = 0ULL;
      while (k + 4ULL <= dg) {
        u64 jj = g0 + k;
        if (ignore_screen != 0u ||
            (st->screen[jj] | st->screen[jj + 1ULL] |
             st->screen[jj + 2ULL] | st->screen[jj + 3ULL]) == 0u) {
          bwen_fast_dot4(prob->X + jj * n, n, st->r, grad_neg + k);
        } else {
          u64 q = 0ULL;
          while (q < 4ULL) {
            if (st->screen[jj + q] == BWEN_SCREEN_ACTIVE) {
              grad_neg[k + q] = bwen_fast_dot(prob->X + (jj + q) * n, st->r, n);
            } else {
              grad_neg[k + q] = 0.0;
            }
            q = q + 1ULL;
          }
        }
        k = k + 4ULL;
      }
      while (k < dg) {
        u64 jj = g0 + k;
        if (ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE) {
          grad_neg[k] = bwen_fast_dot(prob->X + jj * n, st->r, n);
        } else {
          grad_neg[k] = 0.0;
        }
        k = k + 1ULL;
      }

      if (built_gram) {
        const f64 *Gg = st->work_2n;
        f64 *b_old = st->work_2n + dg * dg;
        f64 *d_step = b_old + dg;
        k = 0ULL;
        while (k < dg) { b_old[k] = st->beta[g0 + k]; k = k + 1ULL; }
        u32 ms = 0u;
        while (ms < 3u) {
          f64 smd = bwen_elitist_prox_step(prob, st, g, ignore_screen,
                                           grad_neg, d_step);
          if (smd <= 1e-15) { break; }
          if (ms + 1u < 3u) {
            k = 0ULL;
            while (k < dg) {
              if (d_step[k] != 0.0) { bwen_fast_axpy(grad_neg, Gg + k * dg, -d_step[k], dg); }
              k = k + 1ULL;
            }
          }
          ms = ms + 1u;
        }
        f64 max_diff = 0.0;
        k = 0ULL;
        while (k < dg) {
          f64 diff = st->beta[g0 + k] - b_old[k];
          if (diff != 0.0) {
            bwen_fast_axpy(st->r, prob->X + (g0 + k) * n, -diff, n);
            f64 ad = iv_abs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
          k = k + 1ULL;
        }
        return max_diff;
      }

      f64 *d_step = st->work_2n;
      f64 s_g = 0.0;
      k = 0ULL;
      while (k < dg) {
        s_g = s_g + iv_abs(st->beta[g0 + k]);
        d_step[k] = 0.0;
        k = k + 1ULL;
      }
      f64 max_diff = 0.0;
      bool r_chg = false;
      /* Pass 1: zero coords using precomputed dot4 grad_neg (skips ~75% in O(1)!) */
      k = 0ULL;
      while (k < dg) {
        u64 jj = g0 + k;
        if ((ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE) &&
            st->beta[jj] == 0.0) {
          f64 cj = r_chg ? bwen_fast_dot(prob->X + jj * n, st->r, n) : grad_neg[k];
          f64 add_l1 = gw * s_g;
          if (cj > prob->lam_pos[jj] + add_l1 || -cj > prob->lam_neg[jj] + add_l1) {
            f64 lj2 = st->col_norm2[jj];
            f64 nb = bwen_scalar_prox_step(cj, lj2 + gw, prob->lam_pos[jj] + add_l1,
                                           prob->lam_neg[jj] + add_l1,
                                           prob->lo[jj], prob->hi[jj]);
            if (nb != 0.0) {
              st->beta[jj] = nb;
              bwen_fast_axpy(st->r, prob->X + jj * n, -nb, n);
              s_g = s_g + iv_abs(nb);
              r_chg = true;
              d_step[k] = 1.0;
              f64 ad = iv_abs(nb);
              if (ad > max_diff) { max_diff = ad; }
            }
          }
        }
        k = k + 1ULL;
      }
      /* Pass 2: previously nonzero coords (only ~2-3 per group) */
      k = 0ULL;
      while (k < dg) {
        u64 jj = g0 + k;
        if ((ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE) &&
            st->beta[jj] != 0.0 && d_step[k] == 0.0) {
          f64 ob = st->beta[jj];
          f64 s_other = s_g - iv_abs(ob);
          if (s_other < 0.0) { s_other = 0.0; }
          f64 lj2 = st->col_norm2[jj];
          f64 gj = r_chg ? bwen_fast_dot(prob->X + jj * n, st->r, n) : grad_neg[k];
          f64 cj = gj + lj2 * ob;
          f64 add_l1 = gw * s_other;
          f64 nb = bwen_scalar_prox_step(cj, lj2 + gw, prob->lam_pos[jj] + add_l1,
                                         prob->lam_neg[jj] + add_l1,
                                         prob->lo[jj], prob->hi[jj]);
          f64 diff = nb - ob;
          if (diff != 0.0) {
            st->beta[jj] = nb;
            bwen_fast_axpy(st->r, prob->X + jj * n, -diff, n);
            s_g = s_other + iv_abs(nb);
            r_chg = true;
            f64 ad = iv_abs(diff);
            if (ad > max_diff) { max_diff = ad; }
          }
        }
        k = k + 1ULL;
      }
      return max_diff;
    }
  }

  f64 s_g = 0.0;
  u64 j = g0;
  while (j < g1) { s_g = s_g + iv_abs(st->beta[j]); j = j + 1ULL; }

  f64 max_diff = 0.0;
  j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
      const f64 *xj = prob->X + j * n;
      f64 old_b = st->beta[j];
      f64 s_other = s_g - iv_abs(old_b);
      if (s_other < 0.0) { s_other = 0.0; }
      f64 lj2 = st->col_norm2[j];
      f64 a_j = lj2 + prob->rho[j] + gw;
      f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
      f64 add_l1 = gw * s_other;
      f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + add_l1,
                                        prob->lam_neg[j] + add_l1,
                                        prob->lo[j], prob->hi[j]);
      f64 diff = new_b - old_b;
      if (diff != 0.0) {
        st->beta[j] = new_b;
        bwen_fast_axpy(st->r, xj, -diff, n);
        s_g = s_other + iv_abs(new_b);
      }
      f64 ad = iv_abs(diff);
      if (ad > max_diff) { max_diff = ad; }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

/* Scale-normalized tolerance helper: rel_tol * max(1.0, 0.5 * ||y||_2^2) */
BWEN_FN f64 bwen_scale_norm_tol(const f64 *y, u64 n, f64 rel_tol) {
  if (!iv_is_finite(rel_tol) || !(rel_tol > 0.0) || y == NULL || n == 0ULL) { return rel_tol; }
  f64 h = 0.5 * bwen_fast_dot(y, y, n);
  if (!iv_is_finite(h) || !(h > 1.0)) { h = 1.0; }
  return rel_tol * h;
}

/* Cyclic Jacobi eigendecomp for small d x d SPD matrix (d <= 32, caller scratch A[d*d]) */
BWEN_FN void bwen_jacobi_sym_eig(u64 d, const f64 *A_in, f64 *Q_col,
                                 f64 *evals, f64 *A) {
  u64 i = 0ULL;
  while (i < d * d) { A[i] = A_in[i]; Q_col[i] = 0.0; i = i + 1ULL; }
  i = 0ULL;
  while (i < d) { Q_col[i * d + i] = 1.0; i = i + 1ULL; }
  u32 sw = 0u;
  while (sw < 20u) {
    f64 off = 0.0;
    i = 0ULL;
    while (i < d) {
      u64 j = i + 1ULL;
      while (j < d) { f64 v = A[i * d + j]; off = off + v * v; j = j + 1ULL; }
      i = i + 1ULL;
    }
    if (off <= 1e-28) { break; }
    u64 p = 0ULL;
    while (p < d) {
      u64 q = p + 1ULL;
      while (q < d) {
        f64 apq = A[p * d + q];
        if (iv_abs(apq) > 1e-16) {
          f64 app = A[p * d + p];
          f64 aqq = A[q * d + q];
          f64 tau = (aqq - app) / (2.0 * apq);
          f64 t = (tau >= 0.0) ? (1.0 / (tau + c0_f64_sqrt(1.0 + tau * tau)))
                               : (-1.0 / (-tau + c0_f64_sqrt(1.0 + tau * tau)));
          f64 c = 1.0 / c0_f64_sqrt(1.0 + t * t);
          f64 s = t * c;
          f64 h = t * apq;
          A[p * d + p] = app - h;
          A[q * d + q] = aqq + h;
          A[p * d + q] = 0.0;
          A[q * d + p] = 0.0;
          u64 r = 0ULL;
          while (r < d) {
            if (r != p && r != q) {
              f64 arp = A[r * d + p];
              f64 arq = A[r * d + q];
              f64 nrp = c * arp - s * arq;
              f64 nrq = s * arp + c * arq;
              A[r * d + p] = nrp; A[p * d + r] = nrp;
              A[r * d + q] = nrq; A[q * d + r] = nrq;
            }
            r = r + 1ULL;
          }
          f64 *qp = Q_col + p * d;
          f64 *qq = Q_col + q * d;
          r = 0ULL;
          while (r < d) {
            f64 vp = qp[r];
            f64 vq = qq[r];
            qp[r] = c * vp - s * vq;
            qq[r] = s * vp + c * vq;
            r = r + 1ULL;
          }
        }
        q = q + 1ULL;
      }
      p = p + 1ULL;
    }
    sw = sw + 1u;
  }
  i = 0ULL;
  while (i < d) {
    f64 ev = A[i * d + i];
    evals[i] = (ev > 0.0) ? ev : 0.0;
    i = i + 1ULL;
  }
}

/* Lazy cached per-group Gram G_g (+ optional Q_g, eval, emin, emax) inside extra_pool */
BWEN_FN const f64 *bwen_gcache_get(const BwenProb *prob, BwenSolveState *st,
                                   u64 g, u32 need_eig) {
  u64 gcb = bwen_pool_gcache_bytes(prob, st);
  if (gcb == 0ULL) { return NULL; }
  u64 n = prob->n;
  u64 ng = prob->n_groups;
  u8 *base = st->extra_pool + bwen_pool_cov_off(st, n, prob->p);
  u64 *hdr = (u64 *)base;
  u64 tbl_bytes = bwen_align8(ng * 4ULL);
  u64 cap_f64 = (gcb - 24ULL - tbl_bytes) / 8ULL;
  if (hdr[0ULL] != BWEN_GCACHE_MAGIC || hdr[2ULL] != cap_f64) { return NULL; }
  u32 *slots = (u32 *)(base + 24ULL);
  f64 *arena = (f64 *)(base + 24ULL + tbl_bytes);
  u32 tag = slots[g];
  if (tag != 0xFFFFFFFFu) {
    if (need_eig != 0u && (tag & 0x80000000u) == 0u) { return NULL; }
    return arena + (u64)(tag & 0x7FFFFFFFu);
  }
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u64 dg = g1 - g0;
  u64 need_f64 = (need_eig != 0u) ? (2ULL * dg * dg + dg + 2ULL) : (dg * dg);
  u64 used = hdr[1ULL];
  if (used > 0x7FFFFFFEu || need_f64 > cap_f64 || used > cap_f64 - need_f64) { return NULL; }
  f64 *Gg = arena + used;
  bwen_fill_grp_gram(prob, st, g, Gg);
  if (need_eig != 0u) {
    f64 *Q = Gg + dg * dg;
    f64 *ev = Q + dg * dg;
    bwen_jacobi_sym_eig(dg, Gg, Q, ev, st->work_2n);
    f64 emin = ev[0ULL];
    f64 emax = ev[0ULL];
    u64 i = 1ULL;
    while (i < dg) {
      if (ev[i] < emin) { emin = ev[i]; }
      if (ev[i] > emax) { emax = ev[i]; }
      i = i + 1ULL;
    }
    ev[dg] = emin;
    ev[dg + 1ULL] = emax;
    f64 ls = emax * (1.0 + 1e-12);
    st->grp_lip[g] = (ls > 1e-15) ? ls : 1e-15;
    slots[g] = ((u32)used) | 0x80000000u;
  } else {
    if (dg <= 32ULL && 2ULL * dg * dg + dg <= 2ULL * n) {
      f64 *Q = st->work_2n + dg * dg;
      f64 *ev = Q + dg * dg;
      bwen_jacobi_sym_eig(dg, Gg, Q, ev, st->work_2n);
      f64 emax = ev[0ULL];
      u64 i = 1ULL;
      while (i < dg) {
        if (ev[i] > emax) { emax = ev[i]; }
        i = i + 1ULL;
      }
      f64 ls = emax * (1.0 + 1e-12);
      if (ls > st->grp_frob[g]) { ls = st->grp_frob[g]; }
      st->grp_lip[g] = (ls > 1e-15) ? ls : 1e-15;
    } else {
      /* R2 P1-4: 3-probe power iter + max_diag floor + Frobenius cap (never collapses) */
      f64 ls = bwen_gram_power_lip(Gg, dg, st->grp_frob[g], st->work_2n, st->work_2n + dg);
      st->grp_lip[g] = (ls > 1e-15) ? ls : 1e-15;
    }
    slots[g] = (u32)used;
  }
  hdr[1ULL] = used + need_f64;
  return Gg;
}

/* Exact pure Group-Lasso block solve via Q diag(ev) Q^T + 1D safeguarded Newton */
BWEN_FN void bwen_solve_pure_group_exact(const f64 *slot, u64 dg, f64 rho0,
                                         f64 gw, f64 *cg_x, f64 *tmp) {
  f64 cn2 = 0.0;
  u64 k = 0ULL;
  while (k < dg) { cn2 = cn2 + cg_x[k] * cg_x[k]; k = k + 1ULL; }
  f64 c_norm = c0_f64_sqrt(cn2);
  if (c_norm <= gw) {
    k = 0ULL;
    while (k < dg) { cg_x[k] = 0.0; k = k + 1ULL; }
    return;
  }
  const f64 *Q = slot + dg * dg;
  const f64 *ev = Q + dg * dg;
  f64 emin = ev[dg];
  f64 emax = ev[dg + 1ULL];
  f64 *ct = tmp;
  f64 *ye = tmp + dg;
  k = 0ULL;
  while (k < dg) { ct[k] = bwen_fast_dot(Q + k * dg, cg_x, dg); k = k + 1ULL; }
  f64 denom_c = c_norm - gw;
  f64 a_lo = (gw * (emin + rho0)) / denom_c;
  f64 a_hi = (gw * (emax + rho0)) / denom_c;
  if (!(a_lo >= 0.0)) { a_lo = 0.0; }
  if (!(a_hi > a_lo)) { a_hi = iv_max(a_lo + 1e-12, c_norm); }
  f64 a = 0.5 * (a_lo + a_hi);
  u32 it = 0u;
  while (it < 20u) {
    f64 S = 0.0;
    f64 dS = 0.0;
    k = 0ULL;
    while (k < dg) {
      f64 dk = ev[k] + rho0 + a;
      if (dk <= 0.0) { S = 1e300; break; }
      f64 inv = 1.0 / dk;
      f64 t = ct[k] * inv;
      f64 t2 = t * t;
      S = S + t2;
      dS = dS - 2.0 * t2 * inv;
      k = k + 1ULL;
    }
    if (!(S > 0.0)) { a_hi = a; a = 0.5 * (a_lo + a_hi); it = it + 1u; continue; }
    f64 inv_s = 1.0 / c0_f64_sqrt(S);
    f64 F = inv_s - a / gw;
    if (F > 0.0) { a_lo = a; } else { a_hi = a; }
    if (iv_abs(F) <= 1e-15 * (inv_s + a / gw) || (a_hi - a_lo) <= 1e-15 * (1.0 + a)) { break; }
    f64 dF = -0.5 * (inv_s / S) * dS - 1.0 / gw;
    f64 a_new = a - F / dF;
    a = (a_new > a_lo && a_new < a_hi) ? a_new : (0.5 * (a_lo + a_hi));
    it = it + 1u;
  }
  k = 0ULL;
  while (k < dg) {
    f64 dk = ev[k] + rho0 + a;
    ye[k] = (dk > 0.0) ? (ct[k] / dk) : 0.0;
    cg_x[k] = 0.0;
    k = k + 1ULL;
  }
  k = 0ULL;
  while (k < dg) {
    const f64 *qk = Q + k * dg;
    f64 yk = ye[k];
    u64 i = 0ULL;
    while (i < dg) { cg_x[i] = cg_x[i] + yk * qk[i]; i = i + 1ULL; }
    k = k + 1ULL;
  }
}

/* SGL Gram-space accelerated FISTA with adaptive gradient restart (0 len-n ops) */
BWEN_FN void bwen_solve_sgl_gram_fista(const BwenProb *prob, BwenSolveState *st,
                                       u64 g, const f64 *Gg, f64 rho0, f64 *ws) {
  u64 g0 = bwen_grp_start(prob, g);
  u64 dg = bwen_grp_end(prob, g) - g0;
  f64 gw = bwen_grp_weight(prob, g);
  const f64 *c_g = ws;
  f64 *x = ws + dg;
  f64 *y = x + dg;
  f64 *xp = y + dg;
  f64 *sv = xp + dg;
  f64 s0_sq = 0.0;
  u64 k = 0ULL;
  while (k < dg) {
    u64 jj = g0 + k;
    if (st->screen[jj] == BWEN_SCREEN_ACTIVE) {
      f64 sk = bwen_st(c_g[k], prob->lam_pos[jj], prob->lam_neg[jj]);
      s0_sq = s0_sq + sk * sk;
    }
    k = k + 1ULL;
  }
  if (c0_f64_sqrt(s0_sq) <= gw) {
    k = 0ULL;
    while (k < dg) { x[k] = 0.0; k = k + 1ULL; }
    return;
  }
  f64 L = st->grp_lip[g];
  f64 inv_lr = 1.0 / (L + rho0);
  k = 0ULL;
  while (k < dg) {
    f64 xk = (st->screen[g0 + k] == BWEN_SCREEN_ACTIVE) ? st->beta[g0 + k] : 0.0;
    x[k] = xk; y[k] = xk; xp[k] = xk;
    k = k + 1ULL;
  }
  f64 tf = 1.0;
  u32 it = 0u;
  while (it < 32u) {
    f64 s_sq = 0.0;
    k = 0ULL;
    while (k < dg) {
      u64 jj = g0 + k;
      if (st->screen[jj] != BWEN_SCREEN_ACTIVE) {
        sv[k] = 0.0;
      } else {
        f64 zk = L * y[k] + (c_g[k] - bwen_fast_dot(Gg + k * dg, y, dg));
        f64 sk = bwen_st(zk, prob->lam_pos[jj], prob->lam_neg[jj]);
        sv[k] = sk;
        s_sq = s_sq + sk * sk;
      }
      k = k + 1ULL;
    }
    f64 sn = c0_f64_sqrt(s_sq);
    f64 sc = (sn > gw) ? ((1.0 - gw / sn) * inv_lr) : 0.0;
    f64 md = 0.0;
    f64 rdot = 0.0;
    k = 0ULL;
    while (k < dg) {
      f64 xn = sc * sv[k];
      f64 dx = xn - x[k];
      rdot = rdot + (y[k] - xn) * dx;
      f64 ad = iv_abs(dx);
      if (ad > md) { md = ad; }
      xp[k] = x[k];
      x[k] = xn;
      k = k + 1ULL;
    }
    if (md <= 1e-14) { break; }
    if (rdot > 0.0) {
      tf = 1.0;
      k = 0ULL;
      while (k < dg) { y[k] = x[k]; k = k + 1ULL; }
    } else {
      f64 tn = 0.5 * (1.0 + c0_f64_sqrt(1.0 + 4.0 * tf * tf));
      f64 mom = (tf - 1.0) / tn;
      k = 0ULL;
      while (k < dg) { y[k] = x[k] + mom * (x[k] - xp[k]); k = k + 1ULL; }
      tf = tn;
    }
    it = it + 1u;
  }
}

/* Proximal block majorization update for GROUP_SGL_L2 block g (cached G_g exact + fallback) */
BWEN_FN f64 bwen_update_group_sgl(const BwenProb *prob,
                                  BwenSolveState *st, u64 g,
                                  u32 ignore_screen) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  if (gw == 0.0) { return bwen_update_group_elitist(prob, st, g, ignore_screen); }
  if (g1 - g0 == 1ULL) {
    u64 j = g0;
    if (ignore_screen == 0u && st->screen[j] != BWEN_SCREEN_ACTIVE) { return 0.0; }
    const f64 *xj = prob->X + j * n;
    f64 old_b = st->beta[j];
    f64 lj2 = st->col_norm2[j];
    f64 c_j = bwen_fast_dot(xj, st->r, n) + lj2 * old_b;
    f64 new_b = bwen_scalar_prox_step(c_j, lj2 + prob->rho[j], prob->lam_pos[j] + gw,
                                      prob->lam_neg[j] + gw, prob->lo[j], prob->hi[j]);
    f64 diff = new_b - old_b;
    if (diff != 0.0) {
      st->beta[j] = new_b;
      bwen_fast_axpy(st->r, xj, -diff, n);
    }
    return iv_abs(diff);
  }

  bool any_active = false;
  bool all_active = true;
  bool all_zero_old = true;
  bool uniform_unb = true;
  bool zero_lam = true;
  f64 rho0 = prob->rho[g0];
  u64 j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) { any_active = true; }
    else { all_active = false; }
    if (st->beta[j] != 0.0) { all_zero_old = false; }
    if (prob->rho[j] != rho0 || iv_is_finite(prob->lo[j]) || iv_is_finite(prob->hi[j])) {
      uniform_unb = false;
    }
    if (prob->lam_pos[j] > 0.0 || prob->lam_neg[j] > 0.0) { zero_lam = false; }
    j = j + 1ULL;
  }
  if (!any_active) { return 0.0; }

  u64 dg = g1 - g0;
  f64 *grad_neg = st->beta_tmp + g0;
  u64 k0 = 0ULL;
  while (k0 + 4ULL <= dg) {
    u64 jj = g0 + k0;
    if (ignore_screen != 0u ||
        (st->screen[jj] | st->screen[jj + 1ULL] |
         st->screen[jj + 2ULL] | st->screen[jj + 3ULL]) == 0u) {
      bwen_fast_dot4(prob->X + jj * n, n, st->r, grad_neg + k0);
    } else {
      u64 q = 0ULL;
      while (q < 4ULL) {
        grad_neg[k0 + q] = (st->screen[jj + q] == BWEN_SCREEN_ACTIVE)
            ? bwen_fast_dot(prob->X + (jj + q) * n, st->r, n) : 0.0;
        q = q + 1ULL;
      }
    }
    k0 = k0 + 4ULL;
  }
  while (k0 < dg) {
    u64 jj = g0 + k0;
    grad_neg[k0] = (ignore_screen != 0u || st->screen[jj] == BWEN_SCREEN_ACTIVE)
        ? bwen_fast_dot(prob->X + jj * n, st->r, n) : 0.0;
    k0 = k0 + 1ULL;
  }

  /* Exact zero-skip BEFORE building Gram/Lip: if beta_g == 0 and ||ST(X_g^T r, lam)||_2 <= gw */
  if (uniform_unb && all_zero_old) {
    f64 zsq = 0.0;
    j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 gj = grad_neg[j - g0];
        f64 sj = iv_max(0.0, iv_max(gj - prob->lam_pos[j], -gj - prob->lam_neg[j]));
        zsq = zsq + sj * sj;
      }
      j = j + 1ULL;
    }
    if (c0_f64_sqrt(zsq) <= gw) { return 0.0; }
  }

  /* Cached-G_g exact Group-Newton (lam==0) / Gram-FISTA (SGL) for uniform unbounded dg <= 32 */
  if (ignore_screen == 0u && uniform_unb && dg <= 32ULL &&
      dg * dg <= 2ULL * n && 5ULL * dg <= 2ULL * n && st->grp_frob[g] > 0.0) {
    u32 need_eig = (zero_lam && all_active) ? 1u : 0u;
    const f64 *slot = bwen_gcache_get(prob, st, g, need_eig);
    if (slot != NULL) {
      f64 *ws = st->work_2n;
      u64 k = 0ULL;
      while (k < dg) {
        ws[k] = grad_neg[k] + bwen_fast_dot(slot + k * dg, st->beta + g0, dg);
        k = k + 1ULL;
      }
      f64 *x_new = ws;
      if (need_eig != 0u) {
        bwen_solve_pure_group_exact(slot, dg, rho0, gw, ws, ws + dg);
      } else {
        x_new = ws + dg;
        bwen_solve_sgl_gram_fista(prob, st, g, slot, rho0, ws);
      }
      f64 max_diff = 0.0;
      k = 0ULL;
      while (k < dg) {
        f64 diff = x_new[k] - st->beta[g0 + k];
        if (diff != 0.0) {
          st->beta[g0 + k] = x_new[k];
          bwen_fast_axpy(st->r, prob->X + (g0 + k) * n, -diff, n);
          f64 ad = iv_abs(diff);
          if (ad > max_diff) { max_diff = ad; }
        }
        k = k + 1ULL;
      }
      return max_diff;
    }
  }

  if (st->grp_lip[g] < 0.0) { st->grp_lip[g] = bwen_compute_grp_lip(prob, st, g); }
  f64 frob = st->grp_frob[g];
  f64 Lg = st->grp_lip[g];
  if (!(Lg > 0.0)) {
    f64 max_diff = 0.0;
    j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 nb = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        f64 d = iv_abs(nb - st->beta[j]);
        st->beta[j] = nb;
        if (d > max_diff) { max_diff = d; }
      }
      j = j + 1ULL;
    }
    return max_diff;
  }

  f64 s_sq0 = 0.0;
  j = g0;
  while (j < g1) {
    if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
      f64 sj = iv_max(0.0, iv_max(zj - prob->lam_pos[j], -zj - prob->lam_neg[j]));
      s_sq0 = s_sq0 + sj * sj;
    }
    j = j + 1ULL;
  }

  if (!iv_is_finite(frob)) { return 0.0; }
  u32 retry = 0u;
  while (retry < 7u) {
    f64 s_sq = s_sq0;
    if (retry > 0u) {
      s_sq = 0.0;
      j = g0;
      while (j < g1) {
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 sj = bwen_st(Lg * st->beta[j] + grad_neg[j - g0],
                           prob->lam_pos[j], prob->lam_neg[j]);
          s_sq = s_sq + sj * sj;
        }
        j = j + 1ULL;
      }
    }
    f64 s_norm = c0_f64_sqrt(s_sq);
    u64 i = 0ULL;
    while (i < n) { st->r_tmp[i] = 0.0; i = i + 1ULL; }
    f64 d_sq = 0.0;
    f64 max_diff = 0.0;
    f64 scale = 0.0;
    f64 t_star = 0.0;
    if (uniform_unb) {
      if (s_norm > gw) { scale = (1.0 - gw / s_norm) / (Lg + rho0); }
    } else {
      bool zero_in_box = true;
      f64 t_hi = 0.0;
      j = g0;
      while (j < g1) {
        if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0) { zero_in_box = false; }
        f64 xi = st->beta[j];
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          xi = bwen_scalar_prox_step(Lg * st->beta[j] + grad_neg[j - g0], Lg + prob->rho[j],
                                     prob->lam_pos[j], prob->lam_neg[j], prob->lo[j], prob->hi[j]);
        }
        t_hi = t_hi + xi * xi;
        j = j + 1ULL;
      }
      t_hi = c0_f64_sqrt(t_hi);
      if (!(zero_in_box && s_norm <= gw) && t_hi > 0.0) {
        f64 t_lo = 0.0;
        u32 bi = 0u;
        while (bi < 52u) {
          f64 tm = 0.5 * (t_lo + t_hi);
          if (tm <= t_lo || tm >= t_hi) { break; }
          f64 x2 = 0.0;
          j = g0;
          while (j < g1) {
            f64 xj = st->beta[j];
            if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
              xj = bwen_scalar_prox_step(Lg * st->beta[j] + grad_neg[j - g0],
                                         Lg + prob->rho[j] + gw / tm, prob->lam_pos[j],
                                         prob->lam_neg[j], prob->lo[j], prob->hi[j]);
            }
            x2 = x2 + xj * xj;
            j = j + 1ULL;
          }
          if (c0_f64_sqrt(x2) > tm) { t_lo = tm; } else { t_hi = tm; }
          bi = bi + 1u;
        }
        t_star = 0.5 * (t_lo + t_hi);
      }
    }
    j = g0;
    while (j < g1) {
      if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
        f64 nb = uniform_unb
            ? (scale * bwen_st(zj, prob->lam_pos[j], prob->lam_neg[j]))
            : ((t_star > 0.0)
                   ? bwen_scalar_prox_step(zj, Lg + prob->rho[j] + gw / t_star,
                                           prob->lam_pos[j], prob->lam_neg[j],
                                           prob->lo[j], prob->hi[j])
                   : iv_clamp(0.0, prob->lo[j], prob->hi[j]));
        f64 diff = nb - st->beta[j];
        d_sq = d_sq + diff * diff;
        if (iv_abs(diff) > max_diff) { max_diff = iv_abs(diff); }
        if (diff != 0.0) { bwen_fast_axpy(st->r_tmp, prob->X + j * n, diff, n); }
      }
      j = j + 1ULL;
    }
    f64 u_sq = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
    if (d_sq == 0.0 || u_sq <= (Lg * (1.0 + 1e-12)) * d_sq || Lg >= frob) {
      j = g0;
      while (j < g1) {
        if (ignore_screen != 0u || st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 zj = Lg * st->beta[j] + grad_neg[j - g0];
          st->beta[j] = uniform_unb
              ? (scale * bwen_st(zj, prob->lam_pos[j], prob->lam_neg[j]))
              : ((t_star > 0.0)
                     ? bwen_scalar_prox_step(zj, Lg + prob->rho[j] + gw / t_star,
                                             prob->lam_pos[j], prob->lam_neg[j],
                                             prob->lo[j], prob->hi[j])
                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]));
        }
        j = j + 1ULL;
      }
      if (d_sq > 0.0) { bwen_fast_axpy(st->r, st->r_tmp, -1.0, n); }
      st->grp_lip[g] = Lg;
      return max_diff;
    }
    f64 needed = 1.05 * (u_sq / d_sq);
    Lg = (2.0 * Lg > needed) ? (2.0 * Lg) : needed;
    if (Lg > frob || retry >= 5u) { Lg = frob; }
    retry = retry + 1u;
  }
  st->grp_lip[g] = frob;
  return 0.0;
}

/* Monotone covering sweep across all Tier-1 coords or all Tier-2 blocks */
BWEN_FN f64 bwen_monotone_block_cycle(const BwenProb *prob,
                                      BwenSolveState *st) {
  if (prob->n_groups == 0ULL) {
    return bwen_monotone_ccd_cycle(prob, st->beta, st->r, st->col_norm2);
  }
  u64 ng = bwen_eff_n_groups(prob);
  f64 max_diff = 0.0;
  u64 g = 0ULL;
  while (g < ng) {
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN) {
      d = bwen_update_group_elitist(prob, st, g, 1u);
    } else if (kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist(prob, st, g, 1u);
    } else {
      d = bwen_update_group_sgl(prob, st, g, 1u);
    }
    if (d > max_diff) { max_diff = d; }
    g = g + 1ULL;
  }
  return max_diff;
}


#include "bwen_solver_accel.h"

/* Initialize BwenSolveState carving disjoint aligned regions from work */
BWEN_FN bool bwen_solve_init_state(const BwenProb *prob, u8 *work,
                                   u64 wlen, u32 anderson_m,
                                   BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  u32 m = (anderson_m > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : anderson_m;

  u64 core_need = bwen_solver_core_bytes(n, p, prob->n_groups);
  if (core_need == 0ULL || wlen < core_need) { return false; }

  u64 off = BWEN_OUT_HDR_BYTES;
  st->beta = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->theta = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->screen = (u8 *)(work + off);
  off = off + bwen_align8(p);

  /* Skip prob/cfg/st struct slots reserved in wire entrypoint */
  off = off + bwen_align8((u64)sizeof(BwenProb));
  off = off + bwen_align8((u64)sizeof(BwenSolveCfg));
  off = off + bwen_align8((u64)sizeof(BwenSolveState));

  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->grp_lip = (f64 *)(work + off);
  off = off + ng * 8ULL;
  st->grp_frob = (f64 *)(work + off);
  off = off + ng * 8ULL;
  st->r = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->work_2n = (f64 *)(work + off);
  off = off + 2ULL * n * 8ULL;
  st->beta_prev = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->beta_tmp = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->r_tmp = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->ws_grp = (u8 *)(work + off);
  off = off + bwen_align8(ng);
  st->ws_coord = (u8 *)(work + off);
  off = off + bwen_align8(p);

  u64 extra = (wlen > off) ? (wlen - off) : 0ULL;
  st->extra_pool = NULL;
  st->aa_mat = NULL;
  st->v_r = st->beta_tmp;
  st->ws_list = NULL;
  st->extra_bytes = 0ULL;
  st->aa_cap = 0u;
  st->dual_k_cap = 0u;

  if (m > 0u && bwen_pool_mat_bytes(extra, p) > 0ULL) {
    st->extra_pool = work + off;
    st->extra_bytes = extra;
    st->aa_mat = (f64 *)(st->extra_pool);
    st->v_r = (f64 *)(st->extra_pool + 35ULL * 8ULL);
    st->ws_list = (u64 *)(st->extra_pool + 35ULL * 8ULL + p * 8ULL);
    st->aa_cap = m;
    st->dual_k_cap = bwen_pool_dual_k(st, n, p);
    u64 gcb = bwen_pool_gcache_bytes(prob, st);
    if (gcb > 0ULL) {
      u64 *ghdr = (u64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
      ghdr[0ULL] = 0ULL;
    }
  }

  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->alpha_tmp = 1.0;
  st->aa_len = 0u;
  st->r_hist_len = 0u;
  st->cert.D_lo = iv_ninf();
  st->cert.P_hi = iv_pinf();
  st->cert.gap_hi = iv_pinf();
  st->cert.rad_hi = iv_pinf();
  st->cert.certified = 0ULL;
  st->cert.screened_count = 0ULL;
  st->cert.err_code = BWEN_OK;
  return true;
}

/* Core safeguarded multi-tier solver + independent a posteriori checker. */
BWEN_FN bool bwen_solve_core_ex(const BwenProb *prob,
                                const BwenSolveCfg *cfg,
                                BwenSolveState *st,
                                u32 norms_ready) {
  if (prob == NULL || cfg == NULL || st == NULL) {
    if (st != NULL) { st->cert.err_code = BWEN_ERR_BAD_PROB; }
    return false;
  }
  bool proposal_only = ((cfg->enable_screen & 2u) != 0u);
  bool screen_en = ((cfg->enable_screen & 1u) != 0u);
  bool ok_prob = true;
  if (norms_ready == 0u) {
    ok_prob = proposal_only ? bwen_validate_prob_struct(prob)
                            : bwen_validate_prob_avx2(prob);
  } else {
    u64 jv = 0ULL;
    while (jv < prob->p) {
      f64 lp = prob->lam_pos[jv];
      f64 ln = prob->lam_neg[jv];
      if (!iv_is_finite(lp) || !(lp >= 0.0) || !iv_is_finite(ln) || !(ln >= 0.0)) {
        ok_prob = false;
        break;
      }
      jv = jv + 1ULL;
    }
    if (ok_prob && prob->n_groups > 0ULL && prob->group_w != NULL) {
      u64 gv = 0ULL;
      while (gv < prob->n_groups) {
        f64 gw = prob->group_w[gv];
        if (!iv_is_finite(gw) || !(gw >= 0.0)) {
          ok_prob = false;
          break;
        }
        gv = gv + 1ULL;
      }
    }
  }
  if (!ok_prob) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  if (prob->n == 0ULL || prob->p == 0ULL ||
      !iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }

  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  bool pure_bwen = (prob->n_groups == 0ULL);
  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  u32 check_freq = (cfg->check_freq == 0u) ? 10u : cfg->check_freq;

  bool all_zero_beta = true;
  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    if (cfg->warm_start != 2u) { st->ws_coord[j] = 0u; }
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    } else {
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, prob->lo[j], prob->hi[j])
                                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    if (st->beta[j] != 0.0) { all_zero_beta = false; }
    j = j + 1ULL;
  }
  u64 g = 0ULL;
  while (g < ng) { st->ws_grp[g] = 0u; g = g + 1ULL; }

  bool use_fast_tier = (cfg->anderson_m > 0u) && (st->extra_pool != NULL) &&
                       (st->extra_bytes >= 35ULL * 8ULL + 3ULL * p * 8ULL);
  bool vr_ready_outer0 = (cfg->warm_start == 2u);
  if (norms_ready == 0u) {
    f64 *xy_dst = NULL;
    if (use_fast_tier) {
      if (all_zero_beta) {
        u64 i = 0ULL;
        while (i < n) { st->r[i] = prob->y[i]; i = i + 1ULL; }
      } else {
        bwen_refresh_residual(prob, st->beta, st->r);
      }
      xy_dst = st->v_r;
      vr_ready_outer0 = true;
    }
    if (!bwen_precompute_norms_fused(prob, st, xy_dst)) {
      st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
      return false;
    }
  }

  u32 cls = bwen_classify_prob(prob);
  u32 pzc = cls & 1u;
  bool use_exact_dual = ((cls & 6u) != 0u);
  bool has_sgl = false;
  if (!pure_bwen) {
    g = 0ULL;
    while (g < ng) {
      if (bwen_grp_kind(prob, g) == BWEN_KIND_GROUP_SGL &&
          bwen_grp_weight(prob, g) > 0.0) {
        has_sgl = true;
        break;
      }
      g = g + 1ULL;
    }
  }
  bool can_polish = true;

  /* Pure monotone tier (anderson_m == 0 or core-only work buffer):
   * Runs exact duplicate-free covering cycles with periodic certified gap check. */
  if (!use_fast_tier) {
    bwen_refresh_residual(prob, st->beta, st->r);
    if (!proposal_only &&
        bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
        bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                  st->work_2n, &st->cert)) {
      return true;
    }
    f64 tol_m = 0.5 * cfg->tol;
    f64 tol_m_floor = (cfg->tol > 0.0) ? iv_min(1e-15, 1e-4 * cfg->tol) : 0.0;
    while (st->iters < max_iters) {
      u32 inner = 0u;
      while (inner < check_freq && st->iters < max_iters) {
        f64 md = bwen_monotone_block_cycle(prob, st);
        st->iters = st->iters + 1ULL;
        if (md == 0.0) { break; }
        inner = inner + 1u;
      }
      bwen_refresh_residual(prob, st->beta, st->r);
      if (use_exact_dual) {
        if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
            bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                      st->work_2n, &st->cert)) {
          return true;
        }
      } else {
        f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
        bwen_fill_xt_vec(prob, st->r, st->beta_tmp);
        f64 D = bwen_dual_from_v(prob, st->r, st->beta_tmp, pzc, st);
        f64 a_m = st->alpha_tmp;
        f64 gap = bwen_safe_gap(P, D);
        if (gap <= tol_m) {
          f64 tau_m = c0_f64_sqrt(bwen_fast_dot(st->r, st->r, n));
          f64 a_s = bwen_fill_safe_pzc_theta(prob, st, st->r, st->beta_tmp, a_m, tau_m);
          if (proposal_only && cfg->tol > 0.0) {
            f64 D_s = (a_s == a_m)
                          ? D
                          : bwen_eval_dual_at_alpha(prob, st->r, st->beta_tmp, a_s, pzc);
            f64 gap_s = bwen_safe_gap(P, D_s);
            if (iv_is_finite(P) && iv_is_finite(D_s) &&
                (gap_s <= 0.85 * cfg->tol ||
                 (tol_m <= tol_m_floor && gap_s <= cfg->tol))) {
              st->cert.D_lo = D_s;
              st->cert.P_hi = P;
              st->cert.gap_hi = gap_s;
              st->cert.rad_hi = iv_pinf();
              st->cert.certified = 1ULL;
              st->cert.screened_count = 0ULL;
              st->cert.err_code = BWEN_OK;
              return true;
            }
          } else {
            bool ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                st->work_2n, &st->cert);
            if (!ok && bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
              ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                             st->work_2n, &st->cert);
            }
            if (ok) { return true; }
          }
          tol_m = iv_max(tol_m_floor, tol_m * 0.2);
        }
      }
    }
    bwen_refresh_residual(prob, st->beta, st->r);
    if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
      return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                       st->work_2n, &st->cert);
    }
    return false;
  }

  /* Fast Tier + Code-Level Monotone Safeguard */
  f64 *v_ext = (f64 *)(st->extra_pool + 35ULL * 8ULL + 2ULL * p * 8ULL);
  f64 *theta_ext = (st->dual_k_cap > 0u)
                       ? (f64 *)(st->extra_pool + bwen_pool_dual_off(p))
                       : NULL;
  if (theta_ext != NULL) {
    u64 i = 0ULL;
    while (i < n) { theta_ext[i] = 0.0; i = i + 1ULL; }
  }

  f64 global_gap = iv_pinf();
  f64 prev_gap = iv_pinf();
  f64 tol_int = proposal_only ? (0.2 * cfg->tol) : (0.5 * cfg->tol);
  f64 tol_floor = (cfg->tol > 0.0) ? iv_min(1e-15, 1e-4 * cfg->tol) : 0.0;
  u64 cov_cap = bwen_pool_cov_cap(prob, st);
  bool tall_cov = pure_bwen && (cov_cap > 0ULL) && (p <= cov_cap) && (n >= 4ULL * p);
  if (pure_bwen && p <= 256ULL && !tall_cov && !use_exact_dual && cfg->tol > 0.0 &&
      vr_ready_outer0 && cfg->warm_start == 0u) {
    if (bwen_small_p_solve(prob, cfg, st, pzc)) { return true; }
  }
  u64 outer = 0ULL;
  u64 aa_max_dim = bwen_pool_aa_max_dim(prob, st);
  f64 prev_primal = iv_pinf();
  u64 act_len = 0ULL;
  bool xy_saved = false;
  bool cov_all_valid = false;
  f64 yy_norm2 = 0.0;
  if (cov_cap > 0ULL) {
    f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
    f64 *xy_cov = G_act + cov_cap * cov_cap + 3ULL * cov_cap;
    u32 *act_slot = (u32 *)(xy_cov + p);
    j = 0ULL;
    while (j < p) { act_slot[j] = 0xFFFFFFFFu; j = j + 1ULL; }
    if (tall_cov && all_zero_beta && vr_ready_outer0) {
      j = 0ULL;
      while (j < p) { xy_cov[j] = st->v_r[j]; j = j + 1ULL; }
      yy_norm2 = bwen_fast_dot(prob->y, prob->y, n);
      xy_saved = true;
    }
  } else {
    u64 gcb = bwen_pool_gcache_bytes(prob, st);
    if (gcb > 0ULL) {
      u8 *gbase = st->extra_pool + bwen_pool_cov_off(st, n, p);
      u64 *ghdr = (u64 *)gbase;
      u64 tbl_b = bwen_align8(prob->n_groups * 4ULL);
      ghdr[0ULL] = BWEN_GCACHE_MAGIC;
      ghdr[1ULL] = 0ULL;
      ghdr[2ULL] = (gcb - 24ULL - tbl_b) / 8ULL;
      u32 *gslots = (u32 *)(gbase + 24ULL);
      g = 0ULL;
      while (g < prob->n_groups) { gslots[g] = 0xFFFFFFFFu; g = g + 1ULL; }
    }
  }

  while (st->iters < max_iters && outer < 800ULL) {
    bool skip_outer_scan = (outer == 0ULL && vr_ready_outer0);
    bool fast_tall_outer = (outer > 0ULL) && tall_cov && xy_saved &&
                           cov_all_valid && !use_exact_dual;
    f64 P = 0.0;
    f64 tall_yt = 0.0;
    f64 tall_rr = 0.0;
    f64 p_abs = iv_is_finite(prev_primal) ? iv_abs(prev_primal) : 0.0;
    f64 p_eps = 64.0 * iv_u() * p_abs + 64.0 * (f64)(n + 1ULL) * iv_eta();
    if (fast_tall_outer) {
      f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
      const f64 *grad_act = G_act + cov_cap * cov_cap;
      const f64 *xy_cov = grad_act + 3ULL * cov_cap;
      const u32 *act_slot = (const u32 *)(xy_cov + p);
      f64 b_xy = 0.0;
      f64 b_gr = 0.0;
      f64 pen = 0.0;
      j = 0ULL;
      while (j < p) {
        f64 grj = grad_act[act_slot[j]];
        st->v_r[j] = grj;
        v_ext[j] = 0.0;
        f64 bj = st->beta[j];
        if (bj != 0.0) {
          b_xy = b_xy + bj * xy_cov[j];
          b_gr = b_gr + bj * grj;
          pen = pen + bwen_coord_pen(prob, j, bj);
        }
        j = j + 1ULL;
      }
      tall_rr = yy_norm2 - (b_xy + b_gr);
      if (tall_rr < 0.0) { tall_rr = 0.0; }
      tall_yt = yy_norm2 - b_xy;
      P = 0.5 * tall_rr + pen;
      if (!iv_is_finite(P) || P > prev_primal + p_eps) {
        fast_tall_outer = false;
        cov_all_valid = false;
      }
    }
    if (!fast_tall_outer) {
      if (!skip_outer_scan) { bwen_refresh_residual(prob, st->beta, st->r); }
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
    }

    /* If fast tier genuinely regressed beyond FP rounding noise (or non-finite),
     * roll back to beta_prev and execute one exact monotone covering cycle. */
    bool did_mono_fallback = false;
    if (outer > 0ULL && (!iv_is_finite(P) || P > prev_primal + p_eps)) {
      j = 0ULL;
      while (j < p) {
        st->beta[j] = st->beta_prev[j];
        st->screen[j] = BWEN_SCREEN_ACTIVE;
        j = j + 1ULL;
      }
      bwen_refresh_residual(prob, st->beta, st->r);
      bwen_monotone_block_cycle(prob, st);
      st->iters = st->iters + 1ULL;
      bwen_refresh_residual(prob, st->beta, st->r);
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
      did_mono_fallback = true;
      cov_all_valid = false;
      if (theta_ext != NULL) {
        u64 i = 0ULL;
        while (i < n) { theta_ext[i] = 0.0; i = i + 1ULL; }
      }
    }

    /* Single fused pass over X: computes v_r = X^T r (and v_ext = X^T theta_ext) */
    bool has_ext = (!skip_outer_scan) && (!fast_tall_outer) && (theta_ext != NULL) &&
                   (outer > 0ULL) && (bwen_fast_dot(theta_ext, theta_ext, n) > 0.0);
    if (skip_outer_scan) {
      j = 0ULL;
      while (j < p) { v_ext[j] = 0.0; j = j + 1ULL; }
    } else if (!fast_tall_outer) {
      j = 0ULL;
      if (!has_ext) {
        while (j + 4ULL <= p) {
          if ((st->screen[j] | st->screen[j + 1ULL] |
               st->screen[j + 2ULL] | st->screen[j + 3ULL]) == 0u) {
            bwen_fast_dot4(prob->X + j * n, n, st->r, st->v_r + j);
            v_ext[j] = 0.0;
            v_ext[j + 1ULL] = 0.0;
            v_ext[j + 2ULL] = 0.0;
            v_ext[j + 3ULL] = 0.0;
          } else {
            u64 q = 0ULL;
            while (q < 4ULL) {
              u64 jj = j + q;
              if (st->screen[jj] == BWEN_SCREEN_ZERO &&
                  prob->lo[jj] <= 0.0 && 0.0 <= prob->hi[jj]) {
                st->v_r[jj] = 0.0;
              } else {
                st->v_r[jj] = bwen_fast_dot(prob->X + jj * n, st->r, n);
              }
              v_ext[jj] = 0.0;
              q = q + 1ULL;
            }
          }
          j = j + 4ULL;
        }
      }
      while (j < p) {
        if (st->screen[j] == BWEN_SCREEN_ZERO && prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
          st->v_r[j] = 0.0;
          v_ext[j] = 0.0;
        } else if (has_ext) {
          bwen_fast_dot2(prob->X + j * n, st->r, theta_ext, n, st->v_r + j, v_ext + j);
        } else {
          st->v_r[j] = bwen_fast_dot(prob->X + j * n, st->r, n);
          v_ext[j] = 0.0;
        }
        j = j + 1ULL;
      }
    }

    bool screen_changed_r = false;
    if (use_exact_dual) {
      /* Exact dual witness path for NNLS (zero-lambda unbounded) or hybrid grouped blocks */
      if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert) &&
          bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                    st->work_2n, &st->cert)) {
        return true;
      }
      global_gap = st->cert.gap_hi;
    } else {
      f64 D_r = fast_tall_outer
                    ? bwen_dual_from_v_stats(prob, st->v_r, tall_yt, tall_rr, pzc, st)
                    : bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
      f64 a_r = st->alpha_tmp;
      f64 D_best = D_r;
      f64 a_best = a_r;
      bool use_ext = false;
      if (has_ext) {
        f64 D_ext = bwen_dual_from_v(prob, theta_ext, v_ext, pzc, st);
        f64 a_ext = st->alpha_tmp;
        if (D_ext > D_best) {
          D_best = D_ext;
          a_best = a_ext;
          use_ext = true;
        }
      }
      const f64 *th_src = use_ext ? theta_ext : st->r;
      const f64 *v_best = use_ext ? v_ext : st->v_r;
      f64 nudge = 1.0 - 64.0 * (f64)(n + 1ULL) * iv_u();
      if (nudge < 0.99999999) { nudge = 0.99999999; }
      f64 a_safe = (pzc != 0u) ? (a_best * nudge) : a_best;
      if (!fast_tall_outer) {
        u64 i = 0ULL;
        while (i < n) { st->theta[i] = a_safe * th_src[i]; i = i + 1ULL; }
      }
      global_gap = bwen_safe_gap(P, D_best);

      if (screen_en) {
        screen_changed_r = bwen_fast_screen(prob, st, v_best, a_best, global_gap, P);
        if (fast_tall_outer && screen_changed_r) {
          bwen_refresh_residual(prob, st->beta, st->r);
          cov_all_valid = false;
        }
      }

      if (global_gap <= tol_int ||
          (cfg->tol == 0.0 && !proposal_only && iv_is_finite(global_gap))) {
        if (fast_tall_outer) { bwen_refresh_residual(prob, st->beta, st->r); }
        const f64 *th_p = th_src;
        const f64 *v_p = v_best;
        /* Ensure dual theta and v_p cover ALL p columns (incl. screened/tall-cov) */
        if (screen_en || fast_tall_outer) {
          bwen_fill_xt_vec(prob, st->r, st->v_r);
          D_best = bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
          a_best = st->alpha_tmp;
          global_gap = bwen_safe_gap(P, D_best);
          th_p = st->r;
          v_p = st->v_r;
        }
        f64 tau_p = c0_f64_sqrt(bwen_fast_dot(th_p, th_p, n));
        f64 a_p = bwen_fill_safe_pzc_theta(prob, st, th_p, v_p, a_best, tau_p);
        if (proposal_only && cfg->tol > 0.0) {
          f64 D_p = (a_p == a_best)
                        ? D_best
                        : bwen_eval_dual_at_alpha(prob, th_p, v_p, a_p, pzc);
          f64 prop_gap = bwen_safe_gap(P, D_p);
          if (iv_is_finite(P) && iv_is_finite(D_p) &&
              (prop_gap <= 0.85 * cfg->tol ||
               (tol_int <= tol_floor && prop_gap <= cfg->tol))) {
            st->cert.D_lo = D_p;
            st->cert.P_hi = P;
            st->cert.gap_hi = prop_gap;
            st->cert.rad_hi = iv_pinf();
            st->cert.certified = 1ULL;
            st->cert.screened_count = 0ULL;
            st->cert.err_code = BWEN_OK;
            return true;
          }
        } else if (global_gap <= cfg->tol || cfg->tol == 0.0) {
          bool cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                   st->work_2n, &st->cert);
          if (!cert_ok) {
            /* Retry with exact full-p v_r and progressive interval-safe nudges */
            bwen_fill_xt_vec(prob, st->r, st->v_r);
            bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
            f64 a_full = st->alpha_tmp;
            f64 eps_b = 16.0 * (f64)(n + 1ULL) * iv_u();
            u32 nr = 0u;
            while (nr < 3u && !cert_ok) {
              f64 a_try = a_full * (1.0 - eps_b);
              u64 i = 0ULL;
              while (i < n) { st->theta[i] = a_try * st->r[i]; i = i + 1ULL; }
              cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                  st->work_2n, &st->cert);
              eps_b = eps_b * 4.0;
              nr = nr + 1u;
            }
          }
          if (!cert_ok) {
            if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
              cert_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                                  st->work_2n, &st->cert);
            }
          }
          if (cert_ok) { return true; }
        }
        if (st->cert.gap_hi > 10.0 * cfg->tol) {
          j = 0ULL;
          while (j < p) { st->screen[j] = BWEN_SCREEN_ACTIVE; j = j + 1ULL; }
        }
        cov_all_valid = false;
        tol_int = iv_max(tol_floor, tol_int * 0.2);
      }
    }

    /* Stall safeguard: if not yet certified AND BOTH primal P and duality gap
     * stalled, unscreen and run one exact monotone covering cycle. */
    if (outer > 0ULL && !did_mono_fallback &&
        !(P < prev_primal - p_eps) && !(global_gap < 0.9 * prev_gap)) {
      if (fast_tall_outer) { bwen_refresh_residual(prob, st->beta, st->r); }
      j = 0ULL;
      while (j < p) { st->screen[j] = BWEN_SCREEN_ACTIVE; j = j + 1ULL; }
      bwen_monotone_block_cycle(prob, st);
      st->iters = st->iters + 1ULL;
      bwen_refresh_residual(prob, st->beta, st->r);
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
      bwen_fill_xt_vec(prob, st->r, st->v_r);
      screen_changed_r = false;
      cov_all_valid = false;
    }
    prev_primal = P;
    prev_gap = global_gap;

    /* Save current iterate before fast epoch for code-level monotone safeguard */
    j = 0ULL;
    while (j < p) { st->beta_prev[j] = st->beta[j]; j = j + 1ULL; }

    /* Expand compact working set using already-computed st->v_r */
    bwen_expand_working_set(prob, st, outer);

    /* Persistent incremental active-set Gram cache (O(|A|) inner updates when |A| <= n/2) */
    bool use_cov = false;
    if (pure_bwen && cov_cap > 0ULL && st->ws_len > 0ULL) {
      f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
      const u32 *act_slot = (const u32 *)(G_act + cov_cap * cov_cap + 3ULL * cov_cap + p);
      u64 n_new = 0ULL;
      u64 kk = 0ULL;
      while (kk < st->ws_len) {
        if (act_slot[st->ws_list[kk]] == 0xFFFFFFFFu) { n_new = n_new + 1ULL; }
        kk = kk + 1ULL;
      }
      if (act_len + n_new <= cov_cap && act_len + n_new <= n / 2ULL) {
        use_cov = true;
        act_len = bwen_cov_sync_ws(prob, st, cov_cap, act_len,
                                   screen_changed_r ? 0u : 1u);
      }
    }

    /* Compact Working-Set-ONLY Primal Anderson (gated on n >= 128 || use_cov + backoff) */
    u64 aa_dim = st->ws_len;
    if (!pure_bwen) {
      aa_dim = 0ULL;
      j = 0ULL;
      while (j < p) { st->ws_coord[j] = 0u; j = j + 1ULL; }
      u64 s = 0ULL;
      while (s < st->ws_len) {
        u64 gg = st->ws_list[s];
        u64 g0 = bwen_grp_start(prob, gg);
        u64 g1 = bwen_grp_end(prob, gg);
        j = g0;
        while (j < g1) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
            st->ws_coord[j] = 1u;
            aa_dim = aa_dim + 1ULL;
          }
          j = j + 1ULL;
        }
        s = s + 1ULL;
      }
    }
    bool small_p_fast = pure_bwen && (p <= 256ULL) && can_polish && !use_cov;
    bool allow_aa = (aa_dim > 0ULL) && (aa_dim <= aa_max_dim) && !small_p_fast;
    u64 aa_stride = (n < 128ULL && !use_cov) ? 8ULL : 4ULL;
    u64 aa_next = aa_stride;

    st->aa_len = 0u;
    if (!use_cov) {
      st->r_hist_len = 0u;
      if (theta_ext != NULL) {
        u64 i = 0ULL;
        while (i < n) { theta_ext[i] = 0.0; i = i + 1ULL; }
      }
    } else if (theta_ext != NULL) {
      bwen_dual_hist_push(st, n, p);
      bwen_build_dual_extrap(st, n, p);
    }

    f64 ws_frac = (!pure_bwen && can_polish) ? 0.25 : 0.3;
    f64 ws_target = iv_max(ws_frac * global_gap, 0.25 * tol_int);
    if (small_p_fast || (pure_bwen && p > 256ULL && global_gap < 1e-4)) {
      ws_target = 0.25 * tol_int;
    }
    f64 inner_delta_tol = iv_max(1e-24, 1e-8 * ws_target);
    u64 n_units = pure_bwen ? p : ng;
    u64 max_inner = use_cov ? 500ULL : ((st->ws_len * 4ULL < n_units) ? 300ULL : 120ULL);
    u64 inner_chk = (u64)check_freq;
    u64 def_chk = (inner_chk <= 1ULL) ? 10ULL : ((inner_chk < 5ULL) ? 5ULL : inner_chk);
    u64 inner_gap_chk = (!pure_bwen && has_sgl) ? 4ULL : def_chk;
    u64 face_chk = small_p_fast ? 4ULL
                                : ((!pure_bwen)
                                       ? (has_sgl ? 4ULL : ((outer >= 3ULL) ? 2ULL : 5ULL))
                                       : ((inner_gap_chk > 5ULL) ? 5ULL : inner_gap_chk));
    u64 prev_face = 0ULL;
    u32 face_stable = 0u;
    u64 grp_pol0 = has_sgl ? ((outer >= 1ULL) ? 4ULL : 8ULL)
                           : ((outer >= 3ULL) ? 2ULL : 10ULL);
    u64 polish_next = small_p_fast
                          ? 4ULL
                          : ((!pure_bwen)
                                 ? grp_pol0
                                 : ((outer > 0ULL && st->ws_len <= 160ULL) ? 5ULL : 10ULL));

    u64 it = 1ULL;
    while (it <= max_inner && st->iters < max_iters) {
      if (allow_aa) {
        u64 base = bwen_pool_aa_off(prob, st);
        u64 mp1 = (u64)st->aa_cap + 1ULL;
        f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * aa_dim;
        u64 k = 0ULL;
        if (pure_bwen) {
          while (k < aa_dim) { aa_prev[k] = st->beta[st->ws_list[k]]; k = k + 1ULL; }
        } else {
          j = 0ULL;
          while (j < p && k < aa_dim) {
            if (st->ws_coord[j] != 0u) {
              aa_prev[k] = st->beta[j];
              k = k + 1ULL;
            }
            j = j + 1ULL;
          }
        }
      }

      f64 md = use_cov ? bwen_sweep_ws_cov(prob, st, cov_cap, act_len)
                       : bwen_sweep_ws_res(prob, st);
      st->iters = st->iters + 1ULL;
      if (use_cov) {
        if (md <= 1e-24 || (it >= 8ULL && md <= inner_delta_tol)) { break; }
      } else {
        if (md == 0.0 || (md <= 1e-16 && (!can_polish || it > polish_next))) { break; }
      }

      if (allow_aa && it >= 2ULL) {
        bwen_ws_aa_push(prob, st, aa_dim);
        if (st->aa_len >= 3u && it >= aa_next) {
          bool aa_ok = use_cov
                           ? bwen_ws_aa_step_cov(prob, st, aa_dim, cov_cap, act_len)
                           : bwen_ws_aa_step(prob, st, aa_dim);
          if (aa_ok) {
            aa_stride = 4ULL;
          } else {
            aa_stride = (aa_stride < 32ULL) ? (aa_stride * 2ULL) : 32ULL;
          }
          aa_next = it + aa_stride;
        }
      }

      if (can_polish && (it % face_chk) == 0ULL) {
        u64 fh = bwen_face_hash_and_count(prob, st);
        u64 fcnt = fh >> 48ULL;
        if (fcnt > 0ULL && fh == prev_face) {
          face_stable = face_stable + 1u;
        } else {
          prev_face = fh;
          face_stable = 0u;
        }
        u64 pol_min_it = 15ULL;
        if (small_p_fast) {
          pol_min_it = 4ULL;
        } else if (!pure_bwen) {
          pol_min_it = has_sgl ? ((outer >= 1ULL) ? 4ULL : 8ULL)
                               : ((outer >= 3ULL) ? 2ULL : 15ULL);
        } else if (outer > 0ULL && st->ws_len <= 160ULL) {
          pol_min_it = (global_gap > 10.0) ? 15ULL : 5ULL;
        }
        if (fcnt >= 1ULL && it >= polish_next &&
            !(outer == 0ULL && p > 512ULL && global_gap > 10.0) &&
            (face_stable >= 1u || it >= pol_min_it)) {
          bool allow_pol = true;
          if (pure_bwen && fcnt > 160ULL &&
              (4ULL * fcnt > 3ULL * n || (n < 3ULL * fcnt && outer < 8ULL))) {
            allow_pol = false;
          }
          if (allow_pol && !use_cov && !use_exact_dual && pure_bwen && fcnt > 160ULL) {
            if (bwen_ws_gap(prob, st, st->r, pzc) <= ws_target) { break; }
          }
          bool pol_ok = allow_pol
                            ? (use_cov ? bwen_active_face_polish_cov(prob, st, cov_cap, act_len)
                                       : bwen_active_face_polish_res(prob, st))
                            : false;
          if (pol_ok) {
            polish_next = it + (small_p_fast ? 4ULL : inner_gap_chk);
            face_stable = 0u;
            if (!use_cov && !use_exact_dual) {
              f64 gw_p = bwen_ws_gap(prob, st, st->r, pzc);
              if (gw_p <= ws_target) { break; }
            }
          } else {
            polish_next = it + 2ULL * inner_gap_chk;
          }
        }
      }

      if (!use_cov && (it % inner_gap_chk) == 0ULL) {
        bool got_ext = false;
        if (theta_ext != NULL && !small_p_fast) {
          bwen_dual_hist_push(st, n, p);
          got_ext = bwen_build_dual_extrap(st, n, p);
        }
        if (!use_exact_dual) {
          f64 gw = bwen_ws_gap(prob, st, st->r, pzc);
          if (got_ext && theta_ext != NULL) {
            f64 ge = bwen_ws_gap(prob, st, theta_ext, pzc);
            if (ge < gw) { gw = ge; }
          }
          if (gw <= ws_target) { break; }
        } else {
          break;
        }
      }
      it = it + 1ULL;
    }
    cov_all_valid = tall_cov && use_cov && (act_len == p);
    outer = outer + 1ULL;
  }

  /* Final exact refresh + independent certification attempt */
  bwen_refresh_residual(prob, st->beta, st->r);
  if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
    return bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                     st->work_2n, &st->cert);
  }
  return false;
}

BWEN_FN bool bwen_solve_core(const BwenProb *prob,
                             const BwenSolveCfg *cfg,
                             BwenSolveState *st) {
  return bwen_solve_core_ex(prob, cfg, st, 0u);
}

/*
 * Canonical 6-arg canon3BufAbi flat-bytes entrypoint:
 *   prob_buf : BWN1 wire problem buffer (length plen bytes)
 *   aux_buf  : optional config/warm-start buffer (length alen bytes)
 *   work     : caller-provided 8-byte aligned scratch/output buffer:
 *                [0..64)   : header [status, D_lo, P_hi, gap_hi, iters, screened, n, p]
 *                [64..64+8*p) : certified beta[p]
 *                [64+8*p..64+8*(p+n)) : certified theta[n]
 *                [64+8*(p+n)..+align8(p)) : certified screen[p]
 *   Returns 1ULL iff independently certified gap_hi <= tol, else 0ULL.
 *   NOTE (BWEN_FLAG_PROPOSAL_ONLY = 0x200): when set in aux_buf flags (word 2),
 *   skips full X validation and interval certification (rad_hi = +Inf) and
 *   returns an UNTRUSTED Stage-1 RN-even proposal (work[0] = 1 indicates fast-tier
 *   convergence only, NOT certification). Callers MUST clear 0x200 before Stage-2.
 */
BWEN_FN u64 bwen_solve_and_check_bytes(const u8 *prob_buf, u64 plen,
                                       const u8 *aux_buf, u64 alen,
                                       u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL);
  bwen_wr_f64(work, 8ULL, iv_ninf());
  bwen_wr_f64(work, 16ULL, iv_pinf());
  bwen_wr_f64(work, 24ULL, iv_pinf());
  bwen_wr_u64(work, 32ULL, 0ULL);
  bwen_wr_u64(work, 40ULL, 0ULL);
  bwen_wr_u64(work, 48ULL, 0ULL);
  bwen_wr_u64(work, 56ULL, 0ULL);

  if (prob_buf == NULL) { return 0ULL; }
  if (alen > 0ULL && (aux_buf == NULL || (((u64)aux_buf | alen) & 7ULL) != 0ULL)) { return 0ULL; }

  if (plen < BWEN_WIRE_HDR_BYTES || (((u64)prob_buf | plen) & 7ULL) != 0ULL) { return 0ULL; }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  if (bwen_prob_bytes_size(n, p, ng) != plen) { return 0ULL; }

  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 cfg_sz = bwen_align8((u64)sizeof(BwenSolveCfg));
  u64 st_sz = bwen_align8((u64)sizeof(BwenSolveState));
  if (wlen < hdr_and_out + prob_sz + cfg_sz + st_sz) { return 0ULL; }

  BwenProb *prob = (BwenProb *)(work + hdr_and_out);
  BwenSolveCfg *cfg = (BwenSolveCfg *)(work + hdr_and_out + prob_sz);
  BwenSolveState *st = (BwenSolveState *)(work + hdr_and_out + prob_sz + cfg_sz);

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob)) { return 0ULL; }

  cfg->tol = 1e-10;
  cfg->max_iters = 5000ULL;
  cfg->anderson_m = BWEN_AA_MAX_M;
  cfg->enable_screen = 1u;
  cfg->check_freq = 10u;
  cfg->warm_start = 0u;

  if (alen >= 8ULL) { cfg->tol = bwen_rd_f64(aux_buf, 0ULL); }
  if (alen >= 16ULL) {
    u64 mi = bwen_rd_u64(aux_buf, 8ULL);
    if (mi > 0ULL) { cfg->max_iters = mi; }
  }
  if (alen >= 24ULL) {
    u64 fm = bwen_rd_u64(aux_buf, 16ULL);
    u32 m_req = (u32)(fm & 0xFFULL);
    cfg->anderson_m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
    cfg->enable_screen = ((fm & BWEN_FLAG_NO_SCREEN) == 0ULL) ? 1u : 0u;
    if ((fm & BWEN_FLAG_PROPOSAL_ONLY) != 0ULL) { cfg->enable_screen = cfg->enable_screen | 2u; }
    if ((fm & BWEN_FLAG_SCALE_TOL) != 0ULL) {
      cfg->tol = bwen_scale_norm_tol(prob->y, n, cfg->tol);
    }
    u32 cf = (u32)((fm >> 16ULL) & 0xFFFFULL);
    if (cf > 0u) { cfg->check_freq = cf; }
  }

  if (!bwen_solve_init_state(prob, work, wlen, cfg->anderson_m, st)) { return 0ULL; }

  if (alen >= 24ULL + p * 8ULL) {
    cfg->warm_start = 1u;
    u64 j = 0ULL;
    while (j < p) { st->beta[j] = bwen_rd_f64(aux_buf, 24ULL + j * 8ULL); j = j + 1ULL; }
  }

  /* bwen_solve_core already ends with certified bwen_check_cert_validated on
   * validated prob (or proposal-only fast exit when BWEN_FLAG_PROPOSAL_ONLY is set). */
  bool final_cert = bwen_solve_core(prob, cfg, st);
  bool proposal_only = ((cfg->enable_screen & 2u) != 0u);
  if (final_cert && !proposal_only && ((cfg->enable_screen & 1u) != 0u) &&
      iv_is_finite(st->cert.rad_hi)) {
    f64 saved_d_lo = st->cert.D_lo;
    f64 saved_p_hi = st->cert.P_hi;
    f64 saved_gap_hi = st->cert.gap_hi;
    f64 saved_rad_hi = st->cert.rad_hi;
    u64 saved_cert = st->cert.certified;
    u64 saved_err = st->cert.err_code;
    u64 j = 0ULL;
    while (j < p) {
      st->beta_prev[j] = st->beta[j];
      st->screen[j] = BWEN_SCREEN_ACTIVE;
      j = j + 1ULL;
    }
    u64 i = 0ULL;
    while (i < n) { st->r_tmp[i] = st->theta[i]; i = i + 1ULL; }
    bwen_cert_screen(prob, st->theta, st->col_norm_hi, st->screen, &st->cert);
    u64 post_screen_cnt = st->cert.screened_count;
    if (bwen_apply_screen_pins(prob, st)) {
      /* Re-certify if snapping a certified boundary pin adjusted beta by ~1e-16 */
      bool pin_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                              st->work_2n, &st->cert);
      if (!pin_ok) {
        bwen_refresh_residual(prob, st->beta, st->r);
        if (bwen_rescale_dual_for_beta(prob, st->beta, st->r, st->theta, &st->cert)) {
          pin_ok = bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                             st->work_2n, &st->cert);
        }
      }
      if (!pin_ok) {
        j = 0ULL;
        while (j < p) { st->beta[j] = st->beta_prev[j]; j = j + 1ULL; }
        i = 0ULL;
        while (i < n) { st->theta[i] = st->r_tmp[i]; i = i + 1ULL; }
        st->cert.D_lo = saved_d_lo;
        st->cert.P_hi = saved_p_hi;
        st->cert.gap_hi = saved_gap_hi;
        st->cert.rad_hi = saved_rad_hi;
        st->cert.certified = saved_cert;
        st->cert.screened_count = post_screen_cnt;
        st->cert.err_code = saved_err;
      }
      final_cert = true;
    }
  }

  bwen_wr_u64(work, 0ULL, final_cert ? 1ULL : 0ULL);
  bwen_wr_f64(work, 8ULL, st->cert.D_lo);
  bwen_wr_f64(work, 16ULL, st->cert.P_hi);
  bwen_wr_f64(work, 24ULL, st->cert.gap_hi);
  bwen_wr_u64(work, 32ULL, st->iters);
  bwen_wr_u64(work, 40ULL, st->cert.screened_count);
  bwen_wr_u64(work, 48ULL, n);
  bwen_wr_u64(work, 56ULL, p);
  return final_cert ? 1ULL : 0ULL;
}

/*
 * Scratch + output size in bytes for bwen_solve_path_bytes:
 *   [0 .. n_lams * (64 + 8*p)) : per-point [64B header, beta_t[p]]
 *   followed by mutable lam_pos_t[p], lam_neg_t[p], group_w_t[ng], and solver work.
 */
BWEN_FN u64 bwen_path_work_bytes(u64 n, u64 p, u64 n_groups,
                                 u32 anderson_m, u64 n_lams) {
  if (n_lams == 0ULL) { return 0ULL; }
  u64 sw = bwen_solver_work_bytes(n, p, n_groups, anderson_m);
  if (sw == 0ULL) { return 0ULL; }
  u64 ng = (n_groups == 0ULL) ? 1ULL : n_groups;
  u64 rec_bytes = BWEN_OUT_HDR_BYTES + p * 8ULL;
  u64 lam_bytes = (2ULL * p + ng) * 8ULL;
  if (lam_bytes > 0xFFFFFFFFFFFFFFFFULL - sw) { return 0ULL; }
  u64 tail = lam_bytes + sw;
  if (n_lams > (0xFFFFFFFFFFFFFFFFULL - tail) / rec_bytes) { return 0ULL; }
  u64 out_bytes = n_lams * rec_bytes;
  return out_bytes + tail;
}

/*
 * Canonical 6-arg regularization path entrypoint:
 *   prob_buf : base BWN1 problem buffer (defines X, y, base lam, rho, lo, hi, groups)
 *   path_buf : [0..8) tol, [8..16) max_iters, [16..24) flags_and_m, [24..32) n_lams,
 *              [32..32+8*n_lams) lam_scales[t] (multiplier on base lam; if base lam==0,
 *              sets lam_pos=lam_neg=lam_scales[t])
 *   work     : caller buffer of >= bwen_path_work_bytes(...) bytes
 *   Returns number of certified path points (equals n_lams iff all certified).
 */
BWEN_FN u64 bwen_solve_path_bytes(const u8 *prob_buf, u64 plen,
                                  const u8 *path_buf, u64 alen,
                                  u8 *work, u64 wlen) {
  if (prob_buf == NULL || path_buf == NULL || work == NULL ||
      (((u64)prob_buf | plen | (u64)path_buf | alen | (u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (plen < BWEN_WIRE_HDR_BYTES || alen < 32ULL) { return 0ULL; }
  u64 n = bwen_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_rd_u64(prob_buf, 32ULL);
  u64 n_lams = bwen_rd_u64(path_buf, 24ULL);
  if (n_lams == 0ULL || bwen_prob_bytes_size(n, p, ng) != plen ||
      n_lams > (alen - 32ULL) / 8ULL) {
    return 0ULL;
  }

  f64 tol = bwen_rd_f64(path_buf, 0ULL);
  u64 max_iters = bwen_rd_u64(path_buf, 8ULL);
  if (max_iters == 0ULL) { max_iters = 5000ULL; }
  u64 fm = bwen_rd_u64(path_buf, 16ULL);
  u32 m_req = (u32)(fm & 0xFFULL);
  u32 anderson_m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
  u32 en_scr = ((fm & BWEN_FLAG_NO_SCREEN) == 0ULL) ? 1u : 0u;
  if ((fm & BWEN_FLAG_PROPOSAL_ONLY) != 0ULL) { en_scr = en_scr | 2u; }
  bool scale_tol_flag = ((fm & BWEN_FLAG_SCALE_TOL) != 0ULL);
  u32 check_freq = (u32)((fm >> 16ULL) & 0xFFFFULL);
  if (check_freq == 0u) { check_freq = 10u; }

  u64 need = bwen_path_work_bytes(n, p, ng, anderson_m, n_lams);
  if (need == 0ULL || wlen < need) { return 0ULL; }

  u64 rec_bytes = BWEN_OUT_HDR_BYTES + p * 8ULL;
  u64 out_bytes = n_lams * rec_bytes;
  u64 ng_eff = (ng == 0ULL) ? 1ULL : ng;
  f64 *lam_pos_t = (f64 *)(work + out_bytes);
  f64 *lam_neg_t = lam_pos_t + p;
  f64 *grp_w_t = lam_neg_t + p;
  u8 *swork = work + out_bytes + (2ULL * p + ng_eff) * 8ULL;
  u64 swlen = wlen - (out_bytes + (2ULL * p + ng_eff) * 8ULL);

  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  u64 prob_sz = bwen_align8((u64)sizeof(BwenProb));
  u64 cfg_sz = bwen_align8((u64)sizeof(BwenSolveCfg));
  BwenProb *prob = (BwenProb *)(swork + hdr_and_out);
  BwenSolveCfg *cfg = (BwenSolveCfg *)(swork + hdr_and_out + prob_sz);
  BwenSolveState *st = (BwenSolveState *)(swork + hdr_and_out + prob_sz + cfg_sz);

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob)) { return 0ULL; }
  bool prop_only = ((fm & BWEN_FLAG_PROPOSAL_ONLY) != 0ULL);
  if (prop_only ? !bwen_validate_prob_struct(prob) : !bwen_validate_prob_avx2(prob)) {
    return 0ULL;
  }
  if (!bwen_solve_init_state(prob, swork, swlen, anderson_m, st)) { return 0ULL; }

  const f64 *base_lp = prob->lam_pos;
  const f64 *base_ln = prob->lam_neg;
  const f64 *base_gw = prob->group_w;
  bool use_direct_lam = (ng == 0ULL);
  if (use_direct_lam) {
    u64 jz = 0ULL;
    while (jz < p) {
      if (base_lp[jz] != 0.0 || base_ln[jz] != 0.0) {
        use_direct_lam = false;
        break;
      }
      jz = jz + 1ULL;
    }
  }

  /* Precompute norms + xy = X^T y ONCE for the entire path! */
  u64 i = 0ULL;
  while (i < n) { st->r[i] = prob->y[i]; i = i + 1ULL; }
  f64 *xy_init = (st->extra_pool != NULL) ? st->v_r : NULL;
  if (!bwen_precompute_norms_fused(prob, st, xy_init)) { return 0ULL; }
  bool all_zero_init = true;
  u64 j = 0ULL;
  while (j < p) {
    st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    if (st->beta[j] != 0.0) { all_zero_init = false; }
    j = j + 1ULL;
  }

  prob->lam_pos = lam_pos_t;
  prob->lam_neg = lam_neg_t;
  if (ng > 0ULL) { prob->group_w = grp_w_t; }

  cfg->tol = scale_tol_flag ? bwen_scale_norm_tol(prob->y, n, tol) : tol;
  cfg->max_iters = max_iters;
  cfg->anderson_m = anderson_m;
  cfg->enable_screen = en_scr;
  cfg->check_freq = check_freq;

  u64 n_cert = 0ULL;
  f64 prev_scale = 0.0;
  bool prev_any_screened = false;
  u64 t = 0ULL;
  while (t < n_lams) {
    f64 sc = bwen_rd_f64(path_buf, 32ULL + t * 8ULL);
    bool scale_ok = iv_is_finite(sc) && (sc >= 0.0);
    if (scale_ok) {
      j = 0ULL;
      while (j < p) {
        f64 lp = use_direct_lam ? sc : (base_lp[j] * sc);
        f64 ln = use_direct_lam ? sc : (base_ln[j] * sc);
        lam_pos_t[j] = lp;
        lam_neg_t[j] = ln;
        if (!iv_is_finite(lp) || !(lp >= 0.0) || !iv_is_finite(ln) || !(ln >= 0.0)) {
          scale_ok = false;
        }
        j = j + 1ULL;
      }
      if (ng > 0ULL && base_gw != NULL) {
        u64 g = 0ULL;
        while (g < ng) {
          f64 gw = base_gw[g] * sc;
          grp_w_t[g] = gw;
          if (!iv_is_finite(gw) || !(gw >= 0.0)) { scale_ok = false; }
          g = g + 1ULL;
        }
      }
    }

    st->iters = 0ULL;
    st->cert.D_lo = iv_ninf();
    st->cert.P_hi = iv_pinf();
    st->cert.gap_hi = iv_pinf();
    st->cert.rad_hi = iv_pinf();
    st->cert.certified = 0ULL;
    st->cert.screened_count = 0ULL;
    st->cert.err_code = scale_ok ? BWEN_OK : BWEN_ERR_BAD_PROB;

    bool ok = false;
    if (scale_ok) {
      if (t == 0ULL) {
        cfg->warm_start = (xy_init != NULL && all_zero_init) ? 2u : 0u;
        j = 0ULL;
        while (j < p) { st->ws_coord[j] = 0u; j = j + 1ULL; }
      } else if (!prev_any_screened && st->extra_pool != NULL) {
        /* Refresh r and v_r = X^T r on warm-start before Strong-Rule seeding */
        bwen_refresh_residual(prob, st->beta, st->r);
        bwen_fill_xt_vec(prob, st->r, st->v_r);
        cfg->warm_start = 2u;
        if (ng == 0ULL) {
          j = 0ULL;
          while (j < p) {
            f64 lp_now = lam_pos_t[j];
            f64 ln_now = lam_neg_t[j];
            f64 lp_prev = use_direct_lam ? prev_scale : (base_lp[j] * prev_scale);
            f64 ln_prev = use_direct_lam ? prev_scale : (base_ln[j] * prev_scale);
            f64 sr_pos = 2.0 * lp_now - lp_prev;
            f64 sr_neg = 2.0 * ln_now - ln_prev;
            if (st->beta[j] != 0.0 || st->v_r[j] >= sr_pos ||
                -st->v_r[j] >= sr_neg) {
              st->ws_coord[j] = 1u;
            } else {
              st->ws_coord[j] = 0u;
            }
            j = j + 1ULL;
          }
        }
      } else {
        cfg->warm_start = 1u;
      }
      ok = bwen_solve_core_ex(prob, cfg, st, 1u);
    }
    if (ok) { n_cert = n_cert + 1ULL; }
    prev_any_screened = !scale_ok;
    if (scale_ok) {
      j = 0ULL;
      while (j < p) {
        if (st->screen[j] != BWEN_SCREEN_ACTIVE) {
          prev_any_screened = true;
          break;
        }
        j = j + 1ULL;
      }
    }

    u8 *rec = work + t * rec_bytes;
    bwen_wr_u64(rec, 0ULL, ok ? 1ULL : 0ULL);
    bwen_wr_f64(rec, 8ULL, st->cert.D_lo);
    bwen_wr_f64(rec, 16ULL, st->cert.P_hi);
    bwen_wr_f64(rec, 24ULL, st->cert.gap_hi);
    bwen_wr_u64(rec, 32ULL, st->iters);
    bwen_wr_u64(rec, 40ULL, st->cert.screened_count);
    bwen_wr_u64(rec, 48ULL, n);
    bwen_wr_u64(rec, 56ULL, p);
    j = 0ULL;
    while (j < p) { bwen_wr_f64(rec, BWEN_OUT_HDR_BYTES + j * 8ULL, st->beta[j]); j = j + 1ULL; }
    prev_scale = sc;
    t = t + 1ULL;
  }
  return n_cert;
}

#endif /* LEANQBE_NUMOPT_BWEN_SOLVER_H */
