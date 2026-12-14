/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Thin C11 wrapper exposing ONLY `flint_vr_*` symbols over the LeanQbe-verified
 * FLINT QqbarCert + Groebner C0 stack. Compiled and linked with `ld -r` +
 * `objcopy --keep-global-symbols` so all internal `bn_*`/`bi_*`/`br_*`/`qqbar_*`
 * symbols stay strictly local with zero collision against `brep_exact_core.c`.
 */
#include "flint_valid_range.h"

#include <limits.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "c0.h"
#include "flint_qqbar_types.h"

/* Verified Std.BigNum externs */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_add(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern i64 br_cmp(BiPool *pool, const BigRat *a, const BigRat *b);

/* Verified FmpzPoly / FmpzMpoly / Groebner externs */
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);
extern void fmpz_mpoly_zero(fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp);
extern u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64 gb_check_ideal_mem(FlintPolyCtx *ctx, const fmpz_mpoly_t *f,
                              const fmpz_mpoly_t *gens, const fmpz_mpoly_t *qs,
                              ulong ngens, u64 scale);
extern u64 fmpz_mpoly_divrem_ideal_q(FlintPolyCtx *ctx, u64 *scale_out, fmpz_mpoly_t *r,
                                     const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens, ulong ngens);
extern u64 fmpz_mpoly_buchberger(FlintPolyCtx *ctx, fmpz_mpoly_t *out_gens, ulong *out_len,
                                 const fmpz_mpoly_t *in_gens, ulong in_len, ulong max_gens);

/* Verified QqbarCert externs */
extern i64 qqbar_equal_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_re_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpz_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out, const fmpz_poly_t *p);

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx poly;
  ArbCtx arb;
  QqbarCtx qctx;
  u8 *pool_mem;
  u8 *arena_mem;
  u8 *arb_mem;
} VrEnv;

static int vr_env_init(VrEnv *e) {
  size_t pool_words = 2u * 1024u * 1024u;
  size_t arena_bytes = 8u * 1024u * 1024u;
  size_t arb_bytes = 4u * 1024u * 1024u;
  memset(e, 0, sizeof(*e));
  e->pool_mem = (u8 *)calloc(pool_words, 8u);
  e->arena_mem = (u8 *)calloc(arena_bytes, 1u);
  e->arb_mem = (u8 *)calloc(arb_bytes, 1u);
  if (!e->pool_mem || !e->arena_mem || !e->arb_mem) {
    free(e->pool_mem);
    free(e->arena_mem);
    free(e->arb_mem);
    memset(e, 0, sizeof(*e));
    return 0;
  }
  if (bi_pool_init(&e->pool, (u64 *)e->pool_mem, (u64)pool_words, 65536ULL) != 1ULL) {
    free(e->pool_mem);
    free(e->arena_mem);
    free(e->arb_mem);
    memset(e, 0, sizeof(*e));
    return 0;
  }
  e->arena.buf = e->arena_mem;
  e->arena.top = 0ULL;
  e->arena.cap = (u64)arena_bytes;
  e->poly.pool = &e->pool;
  e->poly.arena = &e->arena;
  e->arb.pool = &e->pool;
  e->arb.scratch = e->arb_mem;
  e->arb.scratch_cap = (u64)arb_bytes;
  e->qctx.poly = &e->poly;
  e->qctx.arb = &e->arb;
  return 1;
}

static void vr_env_free(VrEnv *e) {
  free(e->pool_mem);
  free(e->arena_mem);
  free(e->arb_mem);
  memset(e, 0, sizeof(*e));
}

static int bi_to_i64_exact(BiPool *pool, u64 h, int64_t *out) {
  if (h == BI_ZERO) {
    *out = 0;
    return 1;
  }
  u64 neg = bi_is_neg(pool, h);
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) {
    *out = 0;
    return 1;
  }
  if (nlimbs > 1ULL) {
    return 0;
  }
  u64 limb = 0ULL;
  bi_unpack_mag(pool, h, &limb);
  if (neg == 0ULL) {
    if (limb > (u64)INT64_MAX) return 0;
    *out = (int64_t)limb;
    return 1;
  } else {
    if (limb > (u64)INT64_MAX) return 0; /* keep symmetric [-INT64_MAX, INT64_MAX] */
    *out = -(int64_t)limb;
    return 1;
  }
}

static double bi_to_double(BiPool *pool, u64 h) {
  if (h == BI_ZERO) return 0.0;
  u64 neg = bi_is_neg(pool, h);
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) return 0.0;
  u64 stack_buf[64];
  u64 *limbs = stack_buf;
  if (nlimbs > 64ULL) {
    limbs = (u64 *)malloc((size_t)nlimbs * sizeof(u64));
    if (!limbs) return 0.0;
  }
  bi_unpack_mag(pool, h, limbs);
  double val = 0.0;
  for (u64 i = nlimbs; i > 0ULL; i--) {
    val = ldexp(val, 64) + (double)limbs[i - 1ULL];
  }
  if (limbs != stack_buf) free(limbs);
  return neg ? -val : val;
}

static FlintVrRat bigrat_to_vr(BiPool *pool, const BigRat *r) {
  FlintVrRat out;
  memset(&out, 0, sizeof(out));
  int64_t n = 0, d = 1;
  int ok_n = bi_to_i64_exact(pool, r->num, &n);
  int ok_d = bi_to_i64_exact(pool, r->den, &d);
  if (ok_n && ok_d && d > 0) {
    out.num = n;
    out.den = d;
    out.exact_i64 = 1;
    out.approx = (double)n / (double)d;
  } else {
    double dn = bi_to_double(pool, r->num);
    double dd = bi_to_double(pool, r->den);
    out.exact_i64 = 0;
    out.approx = (dd != 0.0) ? (dn / dd) : 0.0;
  }
  return out;
}

static int bigrat_sign(BiPool *pool, const BigRat *r) {
  if (r->num == BI_ZERO) return 0;
  return bi_is_neg(pool, r->num) ? -1 : 1;
}

/* Shrink an IVT-certified interval [lo, hi] for a single root of squarefree p by one bisection step. */
static int bisect_iso_interval(BiPool *pool, const fmpz_poly_t *p, QqbarIsoInterval *iv) {
  if (br_cmp(pool, &iv->lo, &iv->hi) == 0) {
    return 1;
  }
  BigRat sum, half, mid, vlo, vmid;
  if (br_from_i64_pair(pool, &half, 1, 2) != 1ULL) return 0;
  if (br_add(pool, &sum, &iv->lo, &iv->hi) != 1ULL) return 0;
  if (br_mul(pool, &mid, &sum, &half) != 1ULL) return 0;
  if (fmpz_poly_evaluate_fmpq(pool, &vlo, p, &iv->lo) != 1ULL) return 0;
  if (fmpz_poly_evaluate_fmpq(pool, &vmid, p, &mid) != 1ULL) return 0;
  int slo = bigrat_sign(pool, &vlo);
  int smid = bigrat_sign(pool, &vmid);
  if (smid == 0) {
    iv->lo = mid;
    iv->hi = mid;
    return 1;
  }
  if (slo == 0) {
    iv->hi = iv->lo;
    return 1;
  }
  if ((slo < 0 && smid > 0) || (slo > 0 && smid < 0)) {
    iv->hi = mid;
  } else {
    iv->lo = mid;
  }
  return 1;
}

/* If the unique root of p inside [iv->lo, iv->hi] is an exact rational with small denominator
 * (<= 1e9), snap iv->lo = iv->hi = cand ONLY when verified `fmpz_poly_evaluate_fmpq(p, cand) == 0`! */
static void try_snap_exact_rational_root(BiPool *pool, const fmpz_poly_t *p,
                                         QqbarIsoInterval *iv) {
  if (br_cmp(pool, &iv->lo, &iv->hi) == 0) return;
  /* First refine a few steps so midpoint has >= 48 bits of precision */
  QqbarIsoInterval cur = *iv;
  for (int it = 0; it < 48; it++) {
    if (br_cmp(pool, &cur.lo, &cur.hi) == 0) {
      *iv = cur;
      return;
    }
    double dlo = bigrat_to_vr(pool, &cur.lo).approx;
    double dhi = bigrat_to_vr(pool, &cur.hi).approx;
    if (isfinite(dlo) && isfinite(dhi) && (dhi - dlo) <= 1e-13 * (1.0 + fabs(dlo))) {
      break;
    }
    if (!bisect_iso_interval(pool, p, &cur)) break;
  }
  double mid_d = 0.5 * (bigrat_to_vr(pool, &cur.lo).approx + bigrat_to_vr(pool, &cur.hi).approx);
  if (!isfinite(mid_d) || fabs(mid_d) > 1e14) {
    *iv = cur;
    return;
  }
  int neg = (mid_d < 0.0);
  double ad = fabs(mid_d);
  /* Continued fraction convergents up to denominator 10^9, tested EXACTLY via fmpz_poly_evaluate_fmpq */
  int64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  double x = ad;
  for (int iter = 0; iter < 40; iter++) {
    double fl = floor(x);
    if (fl > 4e15) break;
    int64_t a = (int64_t)fl;
    if (a < 0) break;
    if (q1 > 0 && a > (1000000000LL - q0) / q1) break;
    if (p1 > 0 && a > (4000000000000000000LL - p0) / p1) break;
    int64_t p2 = a * p1 + p0;
    int64_t q2 = a * q1 + q0;
    BigRat cand, val;
    if (br_from_i64_pair(pool, &cand, neg ? -p2 : p2, q2) == 1ULL) {
      if (br_cmp(pool, &cur.lo, &cand) <= 0 && br_cmp(pool, &cand, &cur.hi) <= 0) {
        if (fmpz_poly_evaluate_fmpq(pool, &val, p, &cand) == 1ULL && val.num == BI_ZERO) {
          iv->lo = cand;
          iv->hi = cand;
          return;
        }
      }
    }
    p0 = p1; q0 = q1;
    p1 = p2; q1 = q2;
    double rem = x - fl;
    if (rem <= 1e-15) break;
    x = 1.0 / rem;
  }
  *iv = cur;
}

/* Choose a simple exact rational strictly inside (a, b) with a < b (preferring integer, then
 * smallest power-of-2 dyadic rational, else exact midpoint (a + b) / 2). */
static int pick_simple_sample_between(BiPool *pool, const BigRat *a, const BigRat *b,
                                      BigRat *out) {
  double da = bigrat_to_vr(pool, a).approx;
  double db = bigrat_to_vr(pool, b).approx;
  if (isfinite(da) && isfinite(db) && db > da && fabs(da) < 1e15 && fabs(db) < 1e15) {
    /* Try an integer strictly between da and db first */
    double c = floor(da) + 1.0;
    if (c < db && fabs(c) < 4e18) {
      BigRat cand;
      if (br_from_i64_pair(pool, &cand, (int64_t)c, 1) == 1ULL) {
        if (br_cmp(pool, a, &cand) < 0 && br_cmp(pool, &cand, b) < 0) {
          *out = cand;
          return 1;
        }
      }
    }
    /* Try simplest dyadic rational k / 2^s for s = 1..52 */
    for (int s = 1; s <= 52; s++) {
      double scale = ldexp(1.0, s);
      double lo_s = floor(da * scale) + 1.0;
      double hi_s = ceil(db * scale) - 1.0;
      if (lo_s <= hi_s) {
        double mid_k = floor(0.5 * (lo_s + hi_s));
        if (fabs(mid_k) < 4e18) {
          BigRat cand;
          int64_t den = (int64_t)1LL << s;
          if (br_from_i64_pair(pool, &cand, (int64_t)mid_k, den) == 1ULL) {
            if (br_cmp(pool, a, &cand) < 0 && br_cmp(pool, &cand, b) < 0) {
              *out = cand;
              return 1;
            }
          }
        }
      }
    }
  }
  /* Fallback: exact BigRat midpoint (a + b) / 2 */
  BigRat sum, half;
  if (br_from_i64_pair(pool, &half, 1, 2) != 1ULL) return 0;
  if (br_add(pool, &sum, a, b) != 1ULL) return 0;
  return br_mul(pool, out, &sum, &half) == 1ULL;
}

typedef struct {
  qqbar_t          q;
  QqbarIsoInterval iv;
  uint64_t         mask;
} MergedRoot;

int flint_vr_isolate_factors_i64(const FlintVrPolyI64 *factors, size_t n_factors,
                                 FlintVrResult *out) {
  if (!out || !out->samples || (out->max_roots > 0 && !out->roots)) {
    return FLINT_VR_ERR_INPUT;
  }
  if (n_factors > 0 && !factors) {
    return FLINT_VR_ERR_INPUT;
  }
  out->n_roots = 0;
  out->n_samples = 0;

  VrEnv env;
  if (!vr_env_init(&env)) {
    return FLINT_VR_ERR_OOM;
  }

  size_t cap_merged = 64u;
  size_t n_merged = 0u;
  MergedRoot *merged = (MergedRoot *)calloc(cap_merged, sizeof(MergedRoot));
  if (!merged) {
    vr_env_free(&env);
    return FLINT_VR_ERR_OOM;
  }

  int rc = FLINT_VR_OK;
  for (size_t f = 0; f < n_factors; f++) {
    if (!factors[f].coeffs) {
      rc = FLINT_VR_ERR_INPUT;
      goto cleanup;
    }
    size_t len = factors[f].deg + 1u;
    while (len > 0u && factors[f].coeffs[len - 1u] == 0) {
      len--;
    }
    if (len == 0u) {
      /* Identically zero factor has all of R as critical set -> invalid border factor */
      rc = FLINT_VR_ERR_INPUT;
      goto cleanup;
    }
    if (len == 1u) {
      /* Nonzero constant factor contributes 0 roots */
      continue;
    }

    u64 *arr = (u64 *)fmpz_poly_arena_alloc(&env.arena, (u64)len * (u64)sizeof(u64));
    if (!arr) {
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
    for (size_t k = 0; k < len; k++) {
      u64 h = bi_from_i64(&env.pool, factors[f].coeffs[k]);
      if (h == BI_OOM) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
      arr[k] = h;
    }
    fmpz_poly_t zp;
    zp.coeffs = arr;
    zp.length = (ulong)len;
    zp.alloc = (ulong)len;

    size_t max_deg = len - 1u;
    qqbar_t *froots = (qqbar_t *)calloc(max_deg, sizeof(qqbar_t));
    QqbarIsoInterval *fivals = (QqbarIsoInterval *)calloc(max_deg, sizeof(QqbarIsoInterval));
    if (!froots || !fivals) {
      free(froots);
      free(fivals);
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
    ulong nr = qqbar_roots_fmpz_poly_real_cert(&env.qctx, froots, fivals, &zp);
    if (nr == QQBAR_ERR_COUNT) {
      free(froots);
      free(fivals);
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }

    uint64_t fbit = (f < 64u) ? (1ULL << f) : 0ULL;
    for (ulong i = 0; i < nr; i++) {
      try_snap_exact_rational_root(&env.pool, &froots[i].poly, &fivals[i]);
      /* Insert into sorted merged[] with exact deduplication via qqbar_equal_cert & cmp_re_cert */
      int found_dup = 0;
      size_t pos = n_merged;
      for (size_t j = 0; j < n_merged; j++) {
        i64 eq = qqbar_equal_cert(&env.qctx, &froots[i], &merged[j].q);
        if (eq == -2) {
          free(froots);
          free(fivals);
          rc = FLINT_VR_ERR_OOM;
          goto cleanup;
        }
        if (eq == 1) {
          merged[j].mask |= fbit;
          /* Keep tighter interval if exact rational */
          if (br_cmp(&env.pool, &fivals[i].lo, &fivals[i].hi) == 0) {
            merged[j].iv = fivals[i];
          }
          found_dup = 1;
          break;
        }
        i64 cmp = qqbar_cmp_re_cert(&env.qctx, &froots[i], &merged[j].q);
        if (cmp == -2) {
          free(froots);
          free(fivals);
          rc = FLINT_VR_ERR_OOM;
          goto cleanup;
        }
        if (cmp < 0) {
          pos = j;
          break;
        }
      }
      if (!found_dup) {
        if (n_merged == cap_merged) {
          size_t new_cap = cap_merged * 2u;
          MergedRoot *nm = (MergedRoot *)realloc(merged, new_cap * sizeof(MergedRoot));
          if (!nm) {
            free(froots);
            free(fivals);
            rc = FLINT_VR_ERR_OOM;
            goto cleanup;
          }
          merged = nm;
          cap_merged = new_cap;
        }
        if (pos < n_merged) {
          memmove(&merged[pos + 1u], &merged[pos], (n_merged - pos) * sizeof(MergedRoot));
        }
        merged[pos].q = froots[i];
        merged[pos].iv = fivals[i];
        merged[pos].mask = fbit;
        n_merged++;
      }
    }
    free(froots);
    free(fivals);
  }

  if (n_merged > out->max_roots) {
    rc = FLINT_VR_ERR_CAP;
    goto cleanup;
  }

  /* Guarantee strictly disjoint isolating intervals across distinct merged roots */
  for (size_t i = 1u; i < n_merged; i++) {
    int guard = 0;
    while (br_cmp(&env.pool, &merged[i - 1u].iv.hi, &merged[i].iv.lo) >= 0) {
      if (++guard > 256) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
      if (!bisect_iso_interval(&env.pool, &merged[i - 1u].q.poly, &merged[i - 1u].iv) ||
          !bisect_iso_interval(&env.pool, &merged[i].q.poly, &merged[i].iv)) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
    }
  }

  /* Populate output roots */
  out->n_roots = n_merged;
  for (size_t i = 0; i < n_merged; i++) {
    FlintVrRoot r;
    r.lo = bigrat_to_vr(&env.pool, &merged[i].iv.lo);
    r.hi = bigrat_to_vr(&env.pool, &merged[i].iv.hi);
    r.mid_f64 = 0.5 * (r.lo.approx + r.hi.approx);
    r.is_exact_rat = (br_cmp(&env.pool, &merged[i].iv.lo, &merged[i].iv.hi) == 0) ? 1 : 0;
    r.factor_mask = merged[i].mask;
    out->roots[i] = r;
  }

  /* Populate exact rational sample points q_0 < r_0 < q_1 < ... < r_{K-1} < q_K */
  out->n_samples = n_merged + 1u;
  if (n_merged == 0u) {
    out->samples[0].num = 0;
    out->samples[0].den = 1;
    out->samples[0].exact_i64 = 1;
    out->samples[0].approx = 0.0;
  } else {
    BigRat one, q0, qk;
    if (br_from_i64_pair(&env.pool, &one, 1, 1) != 1ULL) {
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
    /* Left exterior sample: floor(lo_0) - 1 (or lo_0 - 1) */
    double lo0_d = out->roots[0].lo.approx;
    int got_q0 = 0;
    if (isfinite(lo0_d) && fabs(lo0_d) < 1e15) {
      int64_t iv0 = (int64_t)floor(lo0_d) - 1;
      if (br_from_i64_pair(&env.pool, &q0, iv0, 1) == 1ULL &&
          br_cmp(&env.pool, &q0, &merged[0].iv.lo) < 0) {
        got_q0 = 1;
      }
    }
    if (!got_q0) {
      BigRat neg_one;
      if (br_from_i64_pair(&env.pool, &neg_one, -1, 1) != 1ULL ||
          br_add(&env.pool, &q0, &merged[0].iv.lo, &neg_one) != 1ULL) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
    }
    out->samples[0] = bigrat_to_vr(&env.pool, &q0);

    /* Interior samples q_1..q_{K-1} strictly inside (hi_{i-1}, lo_i) */
    for (size_t i = 1u; i < n_merged; i++) {
      BigRat qi;
      if (!pick_simple_sample_between(&env.pool, &merged[i - 1u].iv.hi, &merged[i].iv.lo, &qi)) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
      out->samples[i] = bigrat_to_vr(&env.pool, &qi);
    }

    /* Right exterior sample: ceil(hi_{K-1}) + 1 (or hi_{K-1} + 1) */
    double hik_d = out->roots[n_merged - 1u].hi.approx;
    int got_qk = 0;
    if (isfinite(hik_d) && fabs(hik_d) < 1e15) {
      int64_t ivk = (int64_t)ceil(hik_d) + 1;
      if (br_from_i64_pair(&env.pool, &qk, ivk, 1) == 1ULL &&
          br_cmp(&env.pool, &merged[n_merged - 1u].iv.hi, &qk) < 0) {
        got_qk = 1;
      }
    }
    if (!got_qk) {
      if (br_add(&env.pool, &qk, &merged[n_merged - 1u].iv.hi, &one) != 1ULL) {
        rc = FLINT_VR_ERR_OOM;
        goto cleanup;
      }
    }
    out->samples[n_merged] = bigrat_to_vr(&env.pool, &qk);
  }

cleanup:
  free(merged);
  vr_env_free(&env);
  return rc;
}

int flint_vr_isolate_poly_i64(const int64_t *coeffs, size_t deg, FlintVrResult *out) {
  FlintVrPolyI64 fac;
  fac.coeffs = coeffs;
  fac.deg = deg;
  return flint_vr_isolate_factors_i64(&fac, 1u, out);
}

static int build_mpoly(VrEnv *e, uint32_t nvars, const FlintVrMpolyI64 *src, fmpz_mpoly_t *dst) {
  memset(dst, 0, sizeof(*dst));
  dst->nvars = (ulong)nvars;
  if (src->n_terms > 0u && !src->terms) return 0;
  for (size_t i = 0; i < src->n_terms; i++) {
    u64 ch = bi_from_i64(&e->pool, src->terms[i].coeff);
    if (ch == BI_OOM) return 0;
    u32 ex[4] = { src->terms[i].exp[0], src->terms[i].exp[1],
                  src->terms[i].exp[2], src->terms[i].exp[3] };
    if (fmpz_mpoly_push_term(&e->arena, dst, ch, ex) != 1ULL) return 0;
  }
  return fmpz_mpoly_sort_combine(&e->poly, dst) == 1ULL;
}

int flint_vr_check_ideal_mem_i64(uint32_t nvars,
                                 const FlintVrMpolyI64 *target,
                                 const FlintVrMpolyI64 *gens,
                                 const FlintVrMpolyI64 *qs,
                                 size_t ngens,
                                 int64_t scale) {
  if (nvars < 1u || nvars > 4u || !target || scale <= 0 || ngens == 0u || !gens || !qs) {
    return FLINT_VR_ERR_INPUT;
  }
  VrEnv env;
  if (!vr_env_init(&env)) return FLINT_VR_ERR_OOM;

  int rc = FLINT_VR_ERR_OOM;
  fmpz_mpoly_t f_mp;
  fmpz_mpoly_t *g_mp = (fmpz_mpoly_t *)calloc(ngens, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *q_mp = (fmpz_mpoly_t *)calloc(ngens, sizeof(fmpz_mpoly_t));
  if (!g_mp || !q_mp) goto cleanup;

  if (!build_mpoly(&env, nvars, target, &f_mp)) goto cleanup;
  for (size_t i = 0; i < ngens; i++) {
    if (!build_mpoly(&env, nvars, &gens[i], &g_mp[i]) ||
        !build_mpoly(&env, nvars, &qs[i], &q_mp[i])) {
      goto cleanup;
    }
  }
  u64 sc = bi_from_i64(&env.pool, scale);
  if (sc == BI_OOM) goto cleanup;
  u64 ok = gb_check_ideal_mem(&env.poly, &f_mp, g_mp, q_mp, (ulong)ngens, sc);
  rc = (ok == 1ULL) ? FLINT_VR_OK : FLINT_VR_REJECT;

cleanup:
  free(g_mp);
  free(q_mp);
  vr_env_free(&env);
  return rc;
}

int flint_vr_buchberger_elim_i64(uint32_t nvars,
                                 const FlintVrMpolyI64 *in_gens, size_t in_len,
                                 const FlintVrMpolyI64 *probe,
                                 int64_t *uni_coeffs_out, size_t max_uni_deg,
                                 FlintVrGbInfo *info_out) {
  if (nvars < 1u || nvars > 4u || in_len == 0u || !in_gens || !info_out) {
    return FLINT_VR_ERR_INPUT;
  }
  memset(info_out, 0, sizeof(*info_out));

  VrEnv env;
  if (!vr_env_init(&env)) return FLINT_VR_ERR_OOM;

  int rc = FLINT_VR_OK;
  const ulong max_gb = 64ULL;
  fmpz_mpoly_t *gs = (fmpz_mpoly_t *)calloc(in_len, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *gb = (fmpz_mpoly_t *)calloc((size_t)max_gb, sizeof(fmpz_mpoly_t));
  if (!gs || !gb) {
    rc = FLINT_VR_ERR_OOM;
    goto cleanup;
  }
  for (size_t i = 0; i < in_len; i++) {
    if (!build_mpoly(&env, nvars, &in_gens[i], &gs[i])) {
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
  }
  ulong glen = 0ULL;
  if (fmpz_mpoly_buchberger(&env.poly, gb, &glen, gs, (ulong)in_len, max_gb) != 1ULL) {
    rc = FLINT_VR_ERR_OOM;
    goto cleanup;
  }
  info_out->gb_len = (size_t)glen;

  /* Check unit ideal (1 in <in_gens>) */
  fmpz_mpoly_t one_p, rem;
  memset(&one_p, 0, sizeof(one_p));
  memset(&rem, 0, sizeof(rem));
  one_p.nvars = (ulong)nvars;
  if (fmpz_mpoly_one(&env.arena, &one_p) != 1ULL) {
    rc = FLINT_VR_ERR_OOM;
    goto cleanup;
  }
  if (fmpz_mpoly_divrem_ideal_q(&env.poly, NULL, &rem, &one_p, gb, glen) != 1ULL) {
    rc = FLINT_VR_ERR_OOM;
    goto cleanup;
  }
  info_out->is_unit_ideal = (rem.length == 0ULL) ? 1 : 0;

  /* Optional probe membership check */
  if (probe != NULL) {
    fmpz_mpoly_t p_mp;
    if (!build_mpoly(&env, nvars, probe, &p_mp)) {
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
    memset(&rem, 0, sizeof(rem));
    if (fmpz_mpoly_divrem_ideal_q(&env.poly, NULL, &rem, &p_mp, gb, glen) != 1ULL) {
      rc = FLINT_VR_ERR_OOM;
      goto cleanup;
    }
    info_out->probe_in_ideal = (rem.length == 0ULL) ? 1 : 0;
  }

  /* Optional univariate elimination polynomial extraction in last variable x_{nvars-1} */
  if (uni_coeffs_out != NULL) {
    ulong best_idx = glen;
    size_t best_deg = SIZE_MAX;
    for (ulong gi = 0; gi < glen; gi++) {
      if (gb[gi].length == 0ULL) continue;
      int is_uni = 1;
      size_t deg = 0u;
      for (ulong t = 0; t < gb[gi].length; t++) {
        const u32 *ex = gb[gi].exps + t * (ulong)nvars;
        for (uint32_t v = 0; v + 1u < nvars; v++) {
          if (ex[v] != 0u) {
            is_uni = 0;
            break;
          }
        }
        if (!is_uni) break;
        if ((size_t)ex[nvars - 1u] > deg) deg = (size_t)ex[nvars - 1u];
      }
      if (is_uni && deg > 0u && deg <= max_uni_deg && deg < best_deg) {
        int all_fit = 1;
        for (ulong t = 0; t < gb[gi].length; t++) {
          int64_t tmp_c = 0;
          if (!bi_to_i64_exact(&env.pool, gb[gi].coeffs[t], &tmp_c)) {
            all_fit = 0;
            break;
          }
        }
        if (all_fit) {
          best_deg = deg;
          best_idx = gi;
        }
      }
    }
    if (best_idx < glen) {
      memset(uni_coeffs_out, 0, (best_deg + 1u) * sizeof(int64_t));
      for (ulong t = 0; t < gb[best_idx].length; t++) {
        const u32 *ex = gb[best_idx].exps + t * (ulong)nvars;
        int64_t c = 0;
        bi_to_i64_exact(&env.pool, gb[best_idx].coeffs[t], &c);
        uni_coeffs_out[ex[nvars - 1u]] = c;
      }
      info_out->has_uni_poly = 1;
      info_out->uni_deg = best_deg;
    }
  }

cleanup:
  free(gs);
  free(gb);
  vr_env_free(&env);
  return rc;
}
