/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Rouillier Trace RUR solver + verified QqbarCert real root isolation + exact
 * semi-algebraic inequality filtering for 0-D polynomial systems.
 */
#include "flint_solve_internal.h"

/* ============================================================================
 * 1. Exact Evaluation of FlintSolvePoly at x_v = h_coords[v] in Q[t]/(mod_q)
 * ============================================================================ */

static int fs_fmpq_poly_powmod(FsEnv *e, fmpq_poly_t *res, const fmpq_poly_t *base,
                               uint32_t exp, const fmpq_poly_t *mod_q) {
  if (fmpq_poly_one(&e->arena, res) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  if (exp == 0u) {
    if (fmpq_poly_rem(&e->poly, res, res, mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    return FLINT_SOLVE_OK;
  }
  fmpq_poly_t cur;
  memset(&cur, 0, sizeof(cur));
  cur.den = BI_ONE;
  if (fmpq_poly_rem(&e->poly, &cur, base, mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;

  uint32_t p = exp;
  while (p != 0u) {
    if ((p & 1u) != 0u) {
      if (fmpq_poly_mul(&e->poly, res, res, &cur) != 1ULL ||
          fmpq_poly_rem(&e->poly, res, res, mod_q) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
    }
    p >>= 1;
    if (p != 0u) {
      if (fmpq_poly_mul(&e->poly, &cur, &cur, &cur) != 1ULL ||
          fmpq_poly_rem(&e->poly, &cur, &cur, mod_q) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }
  return FLINT_SOLVE_OK;
}

int fs_eval_solve_poly_mod(FsEnv *e, const FlintSolvePoly *poly, uint32_t nvars,
                           const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                           fmpq_poly_t *out) {
  memset(out, 0, sizeof(*out));
  out->den = BI_ONE;
  if (!poly) return FLINT_SOLVE_ERR_INPUT;
  if (poly->n_terms == 0u) return FLINT_SOLVE_OK;
  if (!poly->terms) return FLINT_SOLVE_ERR_INPUT;

  fmpq_poly_t acc;
  memset(&acc, 0, sizeof(acc));
  acc.den = BI_ONE;

  for (size_t t = 0; t < poly->n_terms; t++) {
    BigRat cbr;
    int rc = fs_br_from_term(&e->pool, &poly->terms[t], &cbr);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (cbr.num == BI_ZERO) continue;

    fmpq_poly_t term_p;
    memset(&term_p, 0, sizeof(term_p));
    if (fmpq_poly_fit_length(&e->arena, &term_p, 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    term_p.coeffs[0ULL] = cbr.num;
    term_p.den = cbr.den;
    term_p.length = 1ULL;
    if (fmpq_poly_rem(&e->poly, &term_p, &term_p, mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;

    for (uint32_t v = 0; v < nvars && term_p.length > 0ULL; v++) {
      uint32_t ex = poly->terms[t].exp[v];
      if (ex == 0u) continue;
      fmpq_poly_t pw;
      memset(&pw, 0, sizeof(pw));
      pw.den = BI_ONE;
      rc = fs_fmpq_poly_powmod(e, &pw, &h_coords[v], ex, mod_q);
      if (rc != FLINT_SOLVE_OK) return rc;
      if (fmpq_poly_mul(&e->poly, &term_p, &term_p, &pw) != 1ULL ||
          fmpq_poly_rem(&e->poly, &term_p, &term_p, mod_q) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
    }
    if (term_p.length > 0ULL) {
      if (fmpq_poly_add(&e->poly, &acc, &acc, &term_p) != 1ULL ||
          fmpq_poly_rem(&e->poly, &acc, &acc, mod_q) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }
  *out = acc;
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 2. Multiplication Matrices & Rouillier Trace RUR Helpers
 * ============================================================================ */

static int fs_find_basis_index(const u32 *B, size_t D, const u32 *mon, uint32_t nvars,
                               size_t *idx_out) {
  size_t lo = 0u, hi = D;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2u;
    int cmp = fs_exp_cmp_degrevlex(mon, B + mid * (size_t)nvars, nvars);
    if (cmp == 0) {
      *idx_out = mid;
      return 1;
    } else if (cmp < 0) {
      hi = mid;
    } else {
      lo = mid + 1u;
    }
  }
  return 0;
}

static int fs_build_mul_matrices(FsEnv *e, uint32_t nvars,
                                 const FsMpoly *gb, size_t n_gb,
                                 const u32 *B, size_t D,
                                 fmpq_mat_t *mats) {
  u32 cand[FLINT_SOLVE_MAX_VARS];
  for (uint32_t v = 0; v < nvars; v++) {
    mats[v].r = (u64)D;
    mats[v].c = (u64)D;
    mats[v].entries = (BigRat *)calloc(D * D, sizeof(BigRat));
    if (!mats[v].entries) return FLINT_SOLVE_ERR_OOM;
    fmpq_mat_zero(&mats[v]);

    for (size_t j = 0; j < D; j++) {
      memcpy(cand, B + j * (size_t)nvars, (size_t)nvars * sizeof(u32));
      cand[v]++;
      size_t idx = 0u;
      if (fs_find_basis_index(B, D, cand, nvars, &idx)) {
        mats[v].entries[idx * D + j].num = BI_ONE;
        mats[v].entries[idx * D + j].den = BI_ONE;
      } else {
        FsMpoly mono, rem;
        fs_mpoly_init(&mono, nvars);
        mono.coeffs = (u64 *)malloc(sizeof(u64));
        mono.exps = (u32 *)malloc((size_t)nvars * sizeof(u32));
        if (!mono.coeffs || !mono.exps) {
          fs_mpoly_free(&mono);
          return FLINT_SOLVE_ERR_OOM;
        }
        mono.cap = 1u;
        mono.len = 1u;
        mono.coeffs[0] = BI_ONE;
        memcpy(mono.exps, cand, (size_t)nvars * sizeof(u32));

        u64 den = BI_ONE;
        int rc = fs_gb_normal_form_q(e, &mono, gb, n_gb, &rem, &den);
        fs_mpoly_free(&mono);
        if (rc != FLINT_SOLVE_OK) return rc;

        for (size_t t = 0; t < rem.len; t++) {
          size_t bi = 0u;
          if (!fs_find_basis_index(B, D, rem.exps + t * (size_t)nvars, nvars, &bi)) {
            fs_mpoly_free(&rem);
            return FLINT_SOLVE_ERR_CAP;
          }
          BigRat val;
          if (br_normalize(&e->pool, &val, rem.coeffs[t], den) != 1ULL) {
            fs_mpoly_free(&rem);
            return FLINT_SOLVE_ERR_OOM;
          }
          mats[v].entries[bi * D + j] = val;
        }
        fs_mpoly_free(&rem);
      }
    }
  }
  return FLINT_SOLVE_OK;
}

/* Compute exact trace tr(A * B) = sum_{r,c} A[r,c] * B[c,r] in O(D^2). */
static int fs_mat_mul_trace(BiPool *pool, const fmpq_mat_t *A, const fmpq_mat_t *B, BigRat *out) {
  u64 D = A->r;
  BigRat acc, prod;
  acc.num = BI_ZERO;
  acc.den = BI_ONE;
  for (u64 r = 0ULL; r < D; r++) {
    for (u64 c = 0ULL; c < D; c++) {
      const BigRat *a = &A->entries[r * D + c];
      const BigRat *b = &B->entries[c * D + r];
      if (a->num != BI_ZERO && b->num != BI_ZERO) {
        if (br_mul(pool, &prod, a, b) != 1ULL || br_add(pool, &acc, &acc, &prod) != 1ULL) {
          return FLINT_SOLVE_ERR_OOM;
        }
      }
    }
  }
  *out = acc;
  return FLINT_SOLVE_OK;
}

/* Build Rouillier polynomial H_v(t) = sum_{i=0}^{d-1} (sum_{j=0}^{d-1-i} s[j] * f_z[i+j+1]) t^i */
static int fs_build_rouillier_H(FsEnv *e, const fmpz_poly_t *f_z,
                                const BigRat *s, size_t d, fmpq_poly_t *H_out) {
  memset(H_out, 0, sizeof(*H_out));
  H_out->den = BI_ONE;
  BigRat *coeffs = (BigRat *)calloc(d, sizeof(BigRat));
  if (!coeffs) return FLINT_SOLVE_ERR_OOM;

  u64 lcm_d = BI_ONE;
  for (size_t i = 0; i < d; i++) {
    BigRat acc;
    acc.num = BI_ZERO;
    acc.den = BI_ONE;
    for (size_t j = 0; j < d - i; j++) {
      u64 am = f_z->coeffs[i + j + 1u];
      if (am == BI_ZERO || s[j].num == BI_ZERO) continue;
      BigRat ar, prod;
      ar.num = am;
      ar.den = BI_ONE;
      if (br_mul(&e->pool, &prod, &s[j], &ar) != 1ULL ||
          br_add(&e->pool, &acc, &acc, &prod) != 1ULL) {
        free(coeffs);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
    coeffs[i] = acc;
    if (acc.den != BI_ONE) {
      u64 g = bi_gcd(&e->pool, lcm_d, acc.den);
      u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(&e->pool, lcm_d, g, NULL);
      lcm_d = (q == BI_OOM) ? BI_OOM : bi_mul(&e->pool, q, acc.den);
      if (lcm_d == BI_OOM) {
        free(coeffs);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }

  if (fmpq_poly_fit_length(&e->arena, H_out, (u64)d) != 1ULL) {
    free(coeffs);
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t i = 0; i < d; i++) {
    if (coeffs[i].num == BI_ZERO) {
      H_out->coeffs[i] = BI_ZERO;
    } else {
      u64 sc = (coeffs[i].den == lcm_d) ? BI_ONE : bi_divmod(&e->pool, lcm_d, coeffs[i].den, NULL);
      u64 c = (sc == BI_OOM) ? BI_OOM : bi_mul(&e->pool, coeffs[i].num, sc);
      if (c == BI_OOM) {
        free(coeffs);
        return FLINT_SOLVE_ERR_OOM;
      }
      H_out->coeffs[i] = c;
    }
  }
  free(coeffs);
  H_out->den = lcm_d;
  H_out->length = (u64)d;
  if (fmpq_poly_canonicalise(&e->pool, H_out) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  return FLINT_SOLVE_OK;
}

static int fs_mat_is_zero(const fmpq_mat_t *M) {
  u64 cnt = M->r * M->c;
  for (u64 i = 0ULL; i < cnt; i++) {
    if (M->entries[i].num != BI_ZERO) return 0;
  }
  return 1;
}

/* Certify M_v - h_v(M_u) is nilpotent (exact necessary & sufficient condition for separation!). */
static int fs_check_nilpotent_diff(FsEnv *e, const fmpq_mat_t *Mv, const fmpq_poly_t *hv,
                                   const fmpq_mat_t *P, size_t d, size_t D, int *is_nilp_out) {
  *is_nilp_out = 0;
  fmpq_mat_t A, B;
  A.r = (u64)D; A.c = (u64)D;
  B.r = (u64)D; B.c = (u64)D;
  A.entries = (BigRat *)calloc(D * D, sizeof(BigRat));
  B.entries = (BigRat *)calloc(D * D, sizeof(BigRat));
  if (!A.entries || !B.entries) {
    free(A.entries);
    free(B.entries);
    return FLINT_SOLVE_ERR_OOM;
  }
  fmpq_mat_set(&A, Mv);

  /* Subtract sum_{k=0}^{d-1} coeff(hv, k) * P[k] from A */
  for (size_t k = 0; k < d && (u64)k < hv->length; k++) {
    if (hv->coeffs[k] == BI_ZERO) continue;
    BigRat ck;
    int rc = fs_fmpq_poly_coeff_br(&e->pool, hv, k, &ck);
    if (rc != FLINT_SOLVE_OK) {
      free(A.entries);
      free(B.entries);
      return rc;
    }
    for (size_t i = 0; i < D * D; i++) {
      if (P[k].entries[i].num == BI_ZERO) continue;
      BigRat prod;
      if (br_mul(&e->pool, &prod, &ck, &P[k].entries[i]) != 1ULL ||
          br_sub(&e->pool, &A.entries[i], &A.entries[i], &prod) != 1ULL) {
        free(A.entries);
        free(B.entries);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }

  if (fs_mat_is_zero(&A)) {
    *is_nilp_out = 1;
    free(A.entries);
    free(B.entries);
    return FLINT_SOLVE_OK;
  }

  /* Non-radical ideal case: repeatedly square A until power >= D. */
  size_t pw = 1u;
  while (pw < D) {
    if (fmpq_mat_mul(&e->poly, &B, &A, &A) != 1ULL) {
      free(A.entries);
      free(B.entries);
      return FLINT_SOLVE_ERR_OOM;
    }
    fmpq_mat_t sw = A; A = B; B = sw;
    pw *= 2u;
    if (fs_mat_is_zero(&A)) {
      *is_nilp_out = 1;
      break;
    }
  }

  free(A.entries);
  free(B.entries);
  return FLINT_SOLVE_OK;
}

/* Generate deterministic separating linear form candidate index `cand_idx`. */
static void fs_gen_linear_form(uint32_t nvars, size_t cand_idx, int64_t *c_out) {
  static const int64_t kPrimes[16] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
  };
  memset(c_out, 0, (size_t)nvars * sizeof(int64_t));
  if (cand_idx < (size_t)nvars) {
    /* Phase 1: coordinate axes x_0, x_1, ..., x_{n-1} */
    c_out[cand_idx] = 1;
    return;
  }
  size_t k = cand_idx - (size_t)nvars;
  if (k == 0u) {
    /* Sum of all variables */
    for (uint32_t v = 0; v < nvars; v++) c_out[v] = 1;
    return;
  }
  k--;
  /* Phase 2: pairwise x_i +- x_j */
  size_t npairs = (size_t)nvars * ((size_t)nvars - 1u) / 2u;
  if (k < 2u * npairs) {
    int sign = ((k & 1u) == 0u) ? 1 : -1;
    size_t pidx = k >> 1;
    size_t cur = 0u;
    for (uint32_t i = 0; i < nvars; i++) {
      for (uint32_t j = i + 1u; j < nvars; j++) {
        if (cur == pidx) {
          c_out[i] = 1;
          c_out[j] = sign;
          return;
        }
        cur++;
      }
    }
  }
  k -= 2u * npairs;
  /* Phase 3: deterministic small integer vectors avoiding hyperplanes */
  int64_t t = (int64_t)(k + 1u);
  int64_t mod = 2 * t + 5;
  int all_zero = 1;
  for (uint32_t v = 0; v < nvars; v++) {
    int64_t val = ((t * kPrimes[v] + (int64_t)(v + 1u) * (t + 2)) % mod) - (mod / 2);
    if (val == 0) val = (v % 2u == 0u) ? 1 : -1;
    c_out[v] = val;
    if (val != 0) all_zero = 0;
  }
  if (all_zero) c_out[0] = 1;
}

/* Try one candidate separating linear form u = sum c[v] * x_v.
 * Returns FLINT_SOLVE_OK with *sep_ok = 1 if certified separating, *sep_ok = 0 otherwise. */
static int fs_try_rur_form(FsEnv *e, const FlintPolySystem *sys,
                           const fmpq_mat_t *M, size_t D, const int64_t *c,
                           fmpz_poly_t *f_z_out, fmpq_poly_t *h_out, int *sep_ok) {
  *sep_ok = 0;
  uint32_t nvars = sys->nvars;

  fmpq_mat_t Mu;
  Mu.r = (u64)D;
  Mu.c = (u64)D;
  Mu.entries = (BigRat *)calloc(D * D, sizeof(BigRat));
  if (!Mu.entries) return FLINT_SOLVE_ERR_OOM;
  fmpq_mat_zero(&Mu);

  for (uint32_t v = 0; v < nvars; v++) {
    if (c[v] == 0) continue;
    BigRat cv;
    if (br_from_i64(&e->pool, &cv, c[v]) != 1ULL) {
      free(Mu.entries);
      return FLINT_SOLVE_ERR_OOM;
    }
    for (size_t i = 0; i < D * D; i++) {
      if (M[v].entries[i].num == BI_ZERO) continue;
      BigRat prod;
      if (br_mul(&e->pool, &prod, &cv, &M[v].entries[i]) != 1ULL ||
          br_add(&e->pool, &Mu.entries[i], &Mu.entries[i], &prod) != 1ULL) {
        free(Mu.entries);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }

  fmpq_poly_t chi, fq;
  fmpz_poly_t fz;
  memset(&chi, 0, sizeof(chi));
  memset(&fq, 0, sizeof(fq));
  memset(&fz, 0, sizeof(fz));
  chi.den = BI_ONE;
  fq.den = BI_ONE;

  if (fmpq_mat_charpoly(&e->poly, &chi, &Mu) != 1ULL ||
      qqbar_fmpq_poly_to_sqfree_z(&e->poly, &fz, &chi) != 1ULL) {
    free(Mu.entries);
    return FLINT_SOLVE_ERR_OOM;
  }
  if (fz.length < 2ULL) {
    free(Mu.entries);
    return FLINT_SOLVE_ERR_CAP;
  }
  int rc = fs_fmpz_poly_to_fmpq(e, &fz, &fq);
  if (rc != FLINT_SOLVE_OK) {
    free(Mu.entries);
    return rc;
  }
  size_t d = (size_t)(fz.length - 1ULL);

  /* Compute matrix powers P[0..d-1] = M_u^k */
  fmpq_mat_t *P = (fmpq_mat_t *)calloc(d, sizeof(fmpq_mat_t));
  BigRat *traces = (BigRat *)calloc(d, sizeof(BigRat));
  if (!P || !traces) {
    free(Mu.entries);
    free(P);
    free(traces);
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t k = 0; k < d; k++) {
    P[k].r = (u64)D;
    P[k].c = (u64)D;
    P[k].entries = (BigRat *)calloc(D * D, sizeof(BigRat));
    if (!P[k].entries) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
    if (k == 0u) {
      fmpq_mat_one(&P[0]);
    } else if (k == 1u) {
      fmpq_mat_set(&P[1], &Mu);
    } else {
      if (fmpq_mat_mul(&e->poly, &P[k], &P[k - 1u], &Mu) != 1ULL) {
        rc = FLINT_SOLVE_ERR_OOM;
        goto done;
      }
    }
  }

  /* H_1(t) from tr(M_u^k) */
  for (size_t k = 0; k < d; k++) {
    if (fmpq_mat_trace(&e->poly, &traces[k], &P[k]) != 1ULL) {
      rc = FLINT_SOLVE_ERR_OOM;
      goto done;
    }
  }
  fmpq_poly_t H1, inv_H1, xg, xs;
  memset(&H1, 0, sizeof(H1));
  memset(&inv_H1, 0, sizeof(inv_H1));
  memset(&xg, 0, sizeof(xg));
  memset(&xs, 0, sizeof(xs));
  H1.den = BI_ONE;
  inv_H1.den = BI_ONE;
  xg.den = BI_ONE;
  xs.den = BI_ONE;
  rc = fs_build_rouillier_H(e, &fz, traces, d, &H1);
  if (rc != FLINT_SOLVE_OK) goto done;
  if (H1.length == 0ULL) {
    rc = FLINT_SOLVE_OK; /* degenerate; retry another form */
    goto done;
  }
  if (fmpq_poly_xgcd(&e->poly, &xg, &xs, NULL, &H1, &fq) != 1ULL) {
    rc = FLINT_SOLVE_ERR_OOM;
    goto done;
  }
  if (xg.length != 1ULL ||
      bi_cmp(&e->pool, xg.coeffs[0ULL], BI_ONE) != 0 ||
      bi_cmp(&e->pool, xg.den, BI_ONE) != 0) {
    rc = FLINT_SOLVE_OK; /* non-coprime; retry another form */
    goto done;
  }
  if (fmpq_poly_rem(&e->poly, &inv_H1, &xs, &fq) != 1ULL) {
    rc = FLINT_SOLVE_ERR_OOM;
    goto done;
  }

  /* H_{x_v}(t) and h_v(t) = H_{x_v}(t) * H_1(t)^{-1} mod f(t) */
  for (uint32_t v = 0; v < nvars; v++) {
    for (size_t k = 0; k < d; k++) {
      rc = fs_mat_mul_trace(&e->pool, &M[v], &P[k], &traces[k]);
      if (rc != FLINT_SOLVE_OK) goto done;
    }
    fmpq_poly_t Hv;
    memset(&Hv, 0, sizeof(Hv));
    Hv.den = BI_ONE;
    rc = fs_build_rouillier_H(e, &fz, traces, d, &Hv);
    if (rc != FLINT_SOLVE_OK) goto done;
    memset(&h_out[v], 0, sizeof(h_out[v]));
    h_out[v].den = BI_ONE;
    if (fmpq_poly_mul(&e->poly, &h_out[v], &Hv, &inv_H1) != 1ULL ||
        fmpq_poly_rem(&e->poly, &h_out[v], &h_out[v], &fq) != 1ULL) {
      rc = FLINT_SOLVE_ERR_OOM;
      goto done;
    }
  }

  /* Exact separation certificate: M_{x_v} - h_v(M_u) must be nilpotent for ALL v! */
  for (uint32_t v = 0; v < nvars; v++) {
    int nilp = 0;
    rc = fs_check_nilpotent_diff(e, &M[v], &h_out[v], P, d, D, &nilp);
    if (rc != FLINT_SOLVE_OK) goto done;
    if (!nilp) {
      rc = FLINT_SOLVE_OK;
      goto done;
    }
  }

  /* Belt-and-suspenders verification: all original equations vanish mod f(t). */
  for (size_t j = 0; j < sys->n_eqs; j++) {
    fmpq_poly_t ev;
    rc = fs_eval_solve_poly_mod(e, &sys->eqs[j], nvars, h_out, &fq, &ev);
    if (rc != FLINT_SOLVE_OK) goto done;
    if (ev.length != 0ULL) {
      rc = FLINT_SOLVE_OK;
      goto done;
    }
  }

  *f_z_out = fz;
  *sep_ok = 1;
  rc = FLINT_SOLVE_OK;

done:
  for (size_t k = 0; k < d; k++) free(P[k].entries);
  free(P);
  free(traces);
  free(Mu.entries);
  return rc;
}

/* ============================================================================
 * 3. Full 0-D Semi-Algebraic System Solver Implementation
 * ============================================================================ */

static void fs_free_root_elem(FlintSolveRoot *r) {
  if (!r) return;
  size_t deg = r->field.deg;
  if (r->coords) {
    size_t n = r->nvars * deg;
    for (size_t i = 0; i < n; i++) fs_bigrat_clear(&r->coords[i]);
    free(r->coords);
  }
  free(r->approx_vals);
  fs_nf_field_clear(&r->field);
  memset(r, 0, sizeof(*r));
}

int fs_solve_system_impl(FsEnv *e, const FlintPolySystem *sys, FlintSolveResult *out) {
  uint32_t nvars = sys->nvars;
  size_t eff_max_deg = (sys->max_deg == 0u) ? (size_t)FLINT_SOLVE_MAX_DEG : sys->max_deg;
  if (eff_max_deg > FLINT_SOLVE_MAX_DEG) return FLINT_SOLVE_ERR_INPUT;

  /* 1. Parse all input equations into primitive ORD_DEGREVLEX FsMpoly. */
  if (sys->n_eqs == 0u) {
    out->is_zero_dim = 0;
    return FLINT_SOLVE_POS_DIM;
  }
  FsMpoly *in_gens = (FsMpoly *)calloc(sys->n_eqs, sizeof(FsMpoly));
  if (!in_gens) return FLINT_SOLVE_ERR_OOM;
  for (size_t i = 0; i < sys->n_eqs; i++) fs_mpoly_init(&in_gens[i], nvars);

  int rc = FLINT_SOLVE_OK;
  for (size_t i = 0; i < sys->n_eqs; i++) {
    rc = fs_mpoly_from_solve_poly(e, nvars, &sys->eqs[i], &in_gens[i]);
    if (rc != FLINT_SOLVE_OK) {
      for (size_t j = 0; j < sys->n_eqs; j++) fs_mpoly_free(&in_gens[j]);
      free(in_gens);
      return rc;
    }
  }

  /* Validate inequalities early so bad inputs fail even on unit ideals. */
  for (size_t m = 0; m < sys->n_ineqs; m++) {
    if (sys->ineqs[m].kind != FLINT_INEQ_GT &&
        sys->ineqs[m].kind != FLINT_INEQ_GE &&
        sys->ineqs[m].kind != FLINT_INEQ_NE) {
      for (size_t j = 0; j < sys->n_eqs; j++) fs_mpoly_free(&in_gens[j]);
      free(in_gens);
      return FLINT_SOLVE_ERR_INPUT;
    }
    if (sys->ineqs[m].poly.n_terms > 0u && !sys->ineqs[m].poly.terms) {
      for (size_t j = 0; j < sys->n_eqs; j++) fs_mpoly_free(&in_gens[j]);
      free(in_gens);
      return FLINT_SOLVE_ERR_INPUT;
    }
  }

  /* 2. Compute reduced ORD_DEGREVLEX Groebner basis. */
  FsMpoly *gb = NULL;
  size_t n_gb = 0u;
  int is_unit = 0;
  rc = fs_gb_compute(e, nvars, in_gens, sys->n_eqs, &gb, &n_gb, &is_unit);
  for (size_t j = 0; j < sys->n_eqs; j++) fs_mpoly_free(&in_gens[j]);
  free(in_gens);
  if (rc != FLINT_SOLVE_OK) return rc;

  /* Unit ideal: inconsistent system -> certified 0-D, quotient_dim = 0, 0 roots. */
  if (is_unit) {
    for (size_t j = 0; j < n_gb; j++) fs_mpoly_free(&gb[j]);
    free(gb);
    out->is_zero_dim = 1;
    out->quotient_dim = 0u;
    out->n_roots = 0u;
    out->roots = NULL;
    return FLINT_SOLVE_OK;
  }

  /* 3. Certified 0-D pure-power LM check & staircase monomial basis enumeration. */
  int is_0d = 0;
  u32 *B = NULL;
  size_t D = 0u;
  rc = fs_gb_check_0d_and_basis(gb, n_gb, nvars, &is_0d, &B, &D);
  if (rc != FLINT_SOLVE_OK) {
    for (size_t j = 0; j < n_gb; j++) fs_mpoly_free(&gb[j]);
    free(gb);
    out->is_zero_dim = 0;
    return rc;
  }
  out->is_zero_dim = 1;
  out->quotient_dim = D;

  /* 4. Build multiplication matrices M_{x_0}, ..., M_{x_{n-1}} on Q[x]/I. */
  fmpq_mat_t *M = (fmpq_mat_t *)calloc(nvars, sizeof(fmpq_mat_t));
  if (!M) {
    for (size_t j = 0; j < n_gb; j++) fs_mpoly_free(&gb[j]);
    free(gb);
    free(B);
    return FLINT_SOLVE_ERR_OOM;
  }
  rc = fs_build_mul_matrices(e, nvars, gb, n_gb, B, D, M);
  for (size_t j = 0; j < n_gb; j++) fs_mpoly_free(&gb[j]);
  free(gb);
  free(B);
  if (rc != FLINT_SOLVE_OK) {
    for (uint32_t v = 0; v < nvars; v++) free(M[v].entries);
    free(M);
    return rc;
  }

  /* 5. Deterministic separating linear form search + Rouillier trace RUR. */
  fmpz_poly_t fz;
  fmpq_poly_t h_coords[FLINT_SOLVE_MAX_VARS];
  memset(&fz, 0, sizeof(fz));
  memset(h_coords, 0, sizeof(h_coords));
  int sep_ok = 0;
  int64_t lin_c[FLINT_SOLVE_MAX_VARS];
  size_t max_tries = (size_t)nvars + (size_t)nvars * (size_t)nvars + 128u;

  for (size_t ti = 0; ti < max_tries && !sep_ok; ti++) {
    u64 saved_top = e->arena.top;
    fs_gen_linear_form(nvars, ti, lin_c);
    rc = fs_try_rur_form(e, sys, M, D, lin_c, &fz, h_coords, &sep_ok);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      for (uint32_t v = 0; v < nvars; v++) free(M[v].entries);
      free(M);
      return rc;
    }
    if (!sep_ok) {
      e->arena.top = saved_top;
    }
  }
  for (uint32_t v = 0; v < nvars; v++) free(M[v].entries);
  free(M);

  if (!sep_ok) return FLINT_SOLVE_ERR_CAP;

  /* 6. Isolate all real roots of squarefree fz(t) via verified qqbar_roots_fmpz_poly_real_cert. */
  size_t d_sqf = (size_t)(fz.length - 1ULL);
  qqbar_t *qroots = (qqbar_t *)calloc(d_sqf, sizeof(qqbar_t));
  QqbarIsoInterval *qivals = (QqbarIsoInterval *)calloc(d_sqf, sizeof(QqbarIsoInterval));
  if (!qroots || !qivals) {
    free(qroots);
    free(qivals);
    return FLINT_SOLVE_ERR_OOM;
  }
  ulong nr = qqbar_roots_fmpz_poly_real_cert(&e->qctx, qroots, qivals, &fz);
  if (nr == QQBAR_ERR_COUNT) {
    free(qroots);
    free(qivals);
    return FLINT_SOLVE_ERR_OOM;
  }
  if (nr == 0ULL) {
    free(qroots);
    free(qivals);
    out->n_roots = 0u;
    out->roots = NULL;
    return FLINT_SOLVE_OK;
  }

  /* 7. Filter real roots by exact inequalities, shrink minpoly, enforce eff_max_deg, export. */
  FlintSolveRoot *out_roots = (FlintSolveRoot *)calloc((size_t)nr, sizeof(FlintSolveRoot));
  if (!out_roots) {
    free(qroots);
    free(qivals);
    return FLINT_SOLVE_ERR_OOM;
  }
  size_t n_kept = 0u;

  for (ulong r = 0ULL; r < nr; r++) {
    FsNf rnf;
    memset(&rnf, 0, sizeof(rnf));
    if (fmpz_poly_set(&e->arena, &rnf.minpoly, &qroots[r].poly) != 1ULL) {
      rc = FLINT_SOLVE_ERR_OOM;
      goto roots_fail;
    }
    acb_set(&rnf.enc, &qroots[r].enclosure);
    rnf.has_enc = 1;
    if (rnf.minpoly.length == 2ULL) {
      if (qqbar_get_fmpq(&e->qctx, &rnf.lo, &qroots[r]) != 1ULL) {
        rc = FLINT_SOLVE_ERR_OOM;
        goto roots_fail;
      }
      rnf.hi = rnf.lo;
    } else {
      rnf.lo = qivals[r].lo;
      rnf.hi = qivals[r].hi;
    }

    /* Reduce coordinates mod rnf.minpoly and test all semi-algebraic inequalities FIRST. */
    fmpq_poly_t rmod_q;
    fmpq_poly_t h_red[FLINT_SOLVE_MAX_VARS];
    memset(h_red, 0, sizeof(h_red));
    rc = fs_fmpz_poly_to_fmpq(e, &rnf.minpoly, &rmod_q);
    if (rc != FLINT_SOLVE_OK) goto roots_fail;
    for (uint32_t v = 0; v < nvars; v++) {
      h_red[v].den = BI_ONE;
      if (fmpq_poly_rem(&e->poly, &h_red[v], &h_coords[v], &rmod_q) != 1ULL) {
        rc = FLINT_SOLVE_ERR_OOM;
        goto roots_fail;
      }
    }

    int pass_ineqs = 1;
    for (size_t m = 0; m < sys->n_ineqs; m++) {
      u64 prev_len = rnf.minpoly.length;
      fmpq_poly_t qpoly;
      rc = fs_eval_solve_poly_mod(e, &sys->ineqs[m].poly, nvars, h_red, &rmod_q, &qpoly);
      if (rc != FLINT_SOLVE_OK) goto roots_fail;
      int sgn = 0;
      rc = fs_nf_eval_sign_poly(e, &rnf, &qpoly, &sgn);
      if (rc != FLINT_SOLVE_OK) goto roots_fail;

      /* If D5 split shrank rnf.minpoly during sign eval, refresh rmod_q and h_red. */
      if (rnf.minpoly.length != prev_len) {
        rc = fs_fmpz_poly_to_fmpq(e, &rnf.minpoly, &rmod_q);
        if (rc != FLINT_SOLVE_OK) goto roots_fail;
        for (uint32_t v = 0; v < nvars; v++) {
          if (fmpq_poly_rem(&e->poly, &h_red[v], &h_red[v], &rmod_q) != 1ULL) {
            rc = FLINT_SOLVE_ERR_OOM;
            goto roots_fail;
          }
        }
      }

      if ((sys->ineqs[m].kind == FLINT_INEQ_GT && sgn <= 0) ||
          (sys->ineqs[m].kind == FLINT_INEQ_GE && sgn < 0) ||
          (sys->ineqs[m].kind == FLINT_INEQ_NE && sgn == 0)) {
        pass_ineqs = 0;
        break;
      }
    }
    if (!pass_ineqs) continue;

    /* Shrink surviving root's minpoly to its exact irreducible factor via LLL + divexact. */
    if (rnf.minpoly.length > 2ULL) {
      u64 prev_len = rnf.minpoly.length;
      rc = fs_nf_shrink_minpoly(e, &rnf, eff_max_deg);
      if (rc != FLINT_SOLVE_OK) goto roots_fail;
      if (rnf.minpoly.length != prev_len) {
        rc = fs_fmpz_poly_to_fmpq(e, &rnf.minpoly, &rmod_q);
        if (rc != FLINT_SOLVE_OK) goto roots_fail;
        for (uint32_t v = 0; v < nvars; v++) {
          if (fmpq_poly_rem(&e->poly, &h_red[v], &h_red[v], &rmod_q) != 1ULL) {
            rc = FLINT_SOLVE_ERR_OOM;
            goto roots_fail;
          }
        }
      }
    }

    /* Enforce effective maximum algebraic degree bound on surviving root. */
    size_t rdeg = (size_t)(rnf.minpoly.length - 1ULL);
    if (rdeg < 1u || rdeg > eff_max_deg) {
      rc = FLINT_SOLVE_DEG_EXCEEDED;
      goto roots_fail;
    }

    /* Export certified root */
    FlintSolveRoot *dst = &out_roots[n_kept];
    rc = fs_nf_ensure_enc(e, &rnf, QQBAR_DEFAULT_PREC);
    if (rc != FLINT_SOLVE_OK) goto roots_fail;
    rc = fs_nf_export_field(e, &rnf, &dst->field);
    if (rc != FLINT_SOLVE_OK) goto roots_fail;

    dst->nvars = (size_t)nvars;
    dst->coords = (FlintBigRat *)calloc((size_t)nvars * rdeg, sizeof(FlintBigRat));
    dst->approx_vals = (double *)calloc((size_t)nvars, sizeof(double));
    if (!dst->coords || !dst->approx_vals) {
      fs_free_root_elem(dst);
      rc = FLINT_SOLVE_ERR_OOM;
      goto roots_fail;
    }
    for (uint32_t v = 0; v < nvars; v++) {
      for (size_t j = 0; j < rdeg; j++) {
        BigRat br;
        rc = fs_fmpq_poly_coeff_br(&e->pool, &h_red[v], j, &br);
        if (rc == FLINT_SOLVE_OK) {
          rc = fs_br_to_flint(&e->pool, &br, &dst->coords[(size_t)v * rdeg + j]);
        }
        if (rc != FLINT_SOLVE_OK) {
          fs_free_root_elem(dst);
          goto roots_fail;
        }
      }
      rc = fs_nf_eval_double_poly(e, &rnf, &h_red[v], &dst->approx_vals[v]);
      if (rc != FLINT_SOLVE_OK) {
        fs_free_root_elem(dst);
        goto roots_fail;
      }
    }
    n_kept++;
  }

  free(qroots);
  free(qivals);
  if (n_kept == 0u) {
    free(out_roots);
    out->roots = NULL;
    out->n_roots = 0u;
  } else {
    out->roots = out_roots;
    out->n_roots = n_kept;
  }
  return FLINT_SOLVE_OK;

roots_fail:
  for (size_t i = 0; i < n_kept; i++) fs_free_root_elem(&out_roots[i]);
  free(out_roots);
  free(qroots);
  free(qivals);
  return rc;
}
