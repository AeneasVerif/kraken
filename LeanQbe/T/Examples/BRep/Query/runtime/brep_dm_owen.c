/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Arbitrary-nvars (<= BREP_DM_MAX_VARS = 256) Dulmage-Mendelsohn
 * block-triangular SCC decomposition solver and sparse RUR certificate verifier.
 * Linked inside symbol-isolated libflint_vr_pic.a alongside verified NativeBRepRurNfp.
 */
#include "flint_solve_internal.h"
#include "brep_dm_owen.h"

#define DM_OK  FLINT_SOLVE_OK
#define DM_REJ FLINT_SOLVE_REJECT
#define DM_POS FLINT_SOLVE_POS_DIM
#define DM_DEG FLINT_SOLVE_DEG_EXCEEDED
#define DM_INP FLINT_SOLVE_ERR_INPUT
#define DM_OOM FLINT_SOLVE_ERR_OOM
#define DM_CAP FLINT_SOLVE_ERR_CAP
#define DM_MAX_EXP 64u

/* ================================
 * 1. Modular Exponentiation, Sparse Eval Mod M(t), & Verified Sparse RUR Check
 * ================================ */

static int dm_ineq_ok(FlintIneqKind k, int sgn) {
  return !((k == FLINT_INEQ_GT && sgn <= 0) || (k == FLINT_INEQ_GE && sgn < 0) ||
           (k == FLINT_INEQ_NE && sgn == 0));
}

static int dm_const_poly(FsEnv *e, fmpq_poly_t *p, u64 num, u64 den, const fmpq_poly_t *mod_q) {
  memset(p, 0, sizeof(*p));
  if (fmpq_poly_fit_length(&e->arena, p, 1ULL) != 1ULL) return DM_OOM;
  p->coeffs[0ULL] = num; p->den = den; p->length = 1ULL;
  return (mod_q && fmpq_poly_rem(&e->poly, p, p, mod_q) != 1ULL) ? DM_OOM : DM_OK;
}

static int dm_fmpq_poly_powmod(FsEnv *e, fmpq_poly_t *res, const fmpq_poly_t *base,
                               uint32_t exp, const fmpq_poly_t *mod_q) {
  memset(res, 0, sizeof(*res)); res->den = BI_ONE;
  if (fmpq_poly_one(&e->arena, res) != 1ULL || fmpq_poly_rem(&e->poly, res, res, mod_q) != 1ULL) return DM_OOM;
  if (exp == 0u) return DM_OK;
  fmpq_poly_t cur = {0}; cur.den = BI_ONE;
  if (fmpq_poly_rem(&e->poly, &cur, base, mod_q) != 1ULL) return DM_OOM;
  for (uint32_t p = exp; p > 0u; p >>= 1) {
    if ((p & 1u) && (fmpq_poly_mul(&e->poly, res, res, &cur) != 1ULL || fmpq_poly_rem(&e->poly, res, res, mod_q) != 1ULL)) return DM_OOM;
    if (p > 1u && (fmpq_poly_mul(&e->poly, &cur, &cur, &cur) != 1ULL || fmpq_poly_rem(&e->poly, &cur, &cur, mod_q) != 1ULL)) return DM_OOM;
  }
  return DM_OK;
}

static int dm_br_from_sparse_term(BiPool *pool, const BrepSparseTerm *t, BigRat *out) {
  if (!t) return DM_INP;
  if (t->num_str && t->num_str[0] != '\0') {
    u64 n = BI_ZERO, d = BI_ONE;
    int rc = fs_bi_from_dec_str(pool, t->num_str, &n);
    if (rc != DM_OK) return rc;
    if (t->den_str && t->den_str[0] != '\0') {
      rc = fs_bi_from_dec_str(pool, t->den_str, &d);
      if (rc != DM_OK) return rc;
      if (d == BI_ZERO || bi_is_neg(pool, d)) return DM_INP;
    }
    return (br_normalize(pool, out, n, d) == 1ULL) ? DM_OK : DM_OOM;
  }
  int64_t den = (t->den == 0) ? 1 : t->den;
  return (den < 0) ? DM_INP : ((br_from_i64_pair(pool, out, t->num, den) == 1ULL) ? DM_OK : DM_OOM);
}

#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
typedef struct {
  BrepRurTerm   *terms;
  BrepRurVarPow *vps;
} DmRurPolyBuf;

static void dm_rur_poly_buf_free(DmRurPolyBuf *b) {
  free(b->terms);
  free(b->vps);
  b->terms = NULL;
  b->vps = NULL;
}

static int dm_rur_sparse_marshal(FsEnv *e, const BrepSparsePoly *src, uint32_t nvars,
                                 BrepRurPoly *dst, DmRurPolyBuf *buf) {
  memset(dst, 0, sizeof(*dst)); memset(buf, 0, sizeof(*buf));
  if (!src || (src->n_terms > 0u && !src->terms)) return DM_INP;
  if (src->n_terms == 0u) return DM_OK;
  size_t tot_vp = 0u, vp_off = 0u;
  for (size_t i = 0; i < src->n_terms; i++) tot_vp += src->terms[i].n_exps;
  buf->terms = (BrepRurTerm *)calloc(src->n_terms, sizeof(BrepRurTerm));
  buf->vps = (tot_vp > 0u) ? (BrepRurVarPow *)calloc(tot_vp, sizeof(BrepRurVarPow)) : NULL;
  if (!buf->terms || (tot_vp > 0u && !buf->vps)) { dm_rur_poly_buf_free(buf); return DM_OOM; }
  for (size_t i = 0; i < src->n_terms; i++) {
    const BrepSparseTerm *st = &src->terms[i];
    if (st->n_exps > 0u && !st->exps) { dm_rur_poly_buf_free(buf); return DM_INP; }
    int rc = dm_br_from_sparse_term(&e->pool, st, &buf->terms[i].coeff);
    if (rc != DM_OK) { dm_rur_poly_buf_free(buf); return rc; }
    size_t n_e = 0u; BrepRurVarPow *base = (st->n_exps > 0u) ? (buf->vps + vp_off) : NULL;
    for (size_t k = 0; k < st->n_exps; k++) {
      if (st->exps[k].var >= nvars || st->exps[k].exp > DM_MAX_EXP) { dm_rur_poly_buf_free(buf); return DM_INP; }
      if (st->exps[k].exp == 0u) continue;
      buf->vps[vp_off + n_e].var_idx = (u64)st->exps[k].var;
      buf->vps[vp_off + n_e++].exp = (u64)st->exps[k].exp;
    }
    buf->terms[i].exps = (n_e > 0u) ? base : NULL;
    buf->terms[i].n_exps = (u64)n_e; vp_off += n_e;
  }
  dst->terms = buf->terms; dst->n_terms = (u64)src->n_terms; return DM_OK;
}
static int dm_check_rur_sparse_x64(FsEnv *e, const BrepSparsePolySystem *sys, FsNf *nf,
                                   const fmpq_poly_t *mod_q, const fmpq_poly_t *h_coords,
                                   uint32_t nvars, size_t deg, int *handled_out) {
  *handled_out = 0;
  int rc = fs_nf_ensure_enc(e, nf, QQBAR_DEFAULT_PREC);
  if (rc != DM_OK) { *handled_out = 1; return rc; }
  BrepRurField rnf = {0};
  if (fmpq_poly_make_monic(&e->poly, &rnf.min_poly, mod_q) != 1ULL) { *handled_out = 1; return DM_OOM; }
  rnf.theta.poly = nf->minpoly; rnf.theta.enclosure = nf->enc;
  rnf.lo = nf->lo; rnf.hi = nf->hi; rnf.deg = (u64)deg;
  BrepRurPoly *eqs = NULL; DmRurPolyBuf *eq_bufs = NULL, *iq_bufs = NULL; BrepRurIneq *ineqs = NULL;
  if (sys->n_eqs > 0u) {
    eqs = (BrepRurPoly *)calloc(sys->n_eqs, sizeof(BrepRurPoly));
    eq_bufs = (DmRurPolyBuf *)calloc(sys->n_eqs, sizeof(DmRurPolyBuf));
    if (!eqs || !eq_bufs) { rc = DM_OOM; goto cleanup; }
    for (size_t j = 0; j < sys->n_eqs && rc == DM_OK; j++) rc = dm_rur_sparse_marshal(e, &sys->eqs[j], nvars, &eqs[j], &eq_bufs[j]);
    if (rc != DM_OK) goto cleanup;
  }
  if (sys->n_ineqs > 0u) {
    ineqs = (BrepRurIneq *)calloc(sys->n_ineqs, sizeof(BrepRurIneq));
    iq_bufs = (DmRurPolyBuf *)calloc(sys->n_ineqs, sizeof(DmRurPolyBuf));
    if (!ineqs || !iq_bufs) { rc = DM_OOM; goto cleanup; }
    for (size_t m = 0; m < sys->n_ineqs && rc == DM_OK; m++) {
      if (sys->ineqs[m].kind != FLINT_INEQ_GT && sys->ineqs[m].kind != FLINT_INEQ_GE && sys->ineqs[m].kind != FLINT_INEQ_NE) { rc = DM_INP; break; }
      rc = dm_rur_sparse_marshal(e, &sys->ineqs[m].poly, nvars, &ineqs[m].poly, &iq_bufs[m]);
      ineqs[m].kind = (sys->ineqs[m].kind == FLINT_INEQ_GT) ? BREP_RUR_INEQ_GT :
                      ((sys->ineqs[m].kind == FLINT_INEQ_GE) ? BREP_RUR_INEQ_GE : BREP_RUR_INEQ_NE);
    }
    if (rc != DM_OK) goto cleanup;
  }
  {
    BrepRurCert cert = { eqs, (u64)sys->n_eqs, ineqs, (u64)sys->n_ineqs, h_coords, (u64)nvars };
    u64 vrc = leanqbe_brep_rur_check_root(&e->qctx, &rnf, &cert, QQBAR_MAX_PREC);
    if (vrc == BREP_RUR_OK) { *handled_out = 1; rc = DM_OK; }
    else if (vrc == BREP_RUR_REJECT) { *handled_out = 1; rc = DM_REJ; }
    else if (vrc == BREP_RUR_ERR_OOM) { *handled_out = 1; rc = DM_OOM; }
    else { *handled_out = 0; rc = DM_OK; }
  }
cleanup:
  if (eq_bufs) for (size_t j = 0; j < sys->n_eqs; j++) dm_rur_poly_buf_free(&eq_bufs[j]);
  if (iq_bufs) for (size_t m = 0; m < sys->n_ineqs; m++) dm_rur_poly_buf_free(&iq_bufs[m]);
  free(eqs); free(eq_bufs); free(ineqs); free(iq_bufs);
  if (rc != DM_OK) *handled_out = 1;
  return rc;
}
#endif /* FLINT_SOLVE_LINK_VERIFIED_RUR_X64 */

static int dm_eval_sparse_poly_mod(FsEnv *e, const BrepSparsePoly *poly, uint32_t nvars,
                                   const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                                   fmpq_poly_t *out);

static int dm_check_rur_cert_sparse_impl(FsEnv *e, const BrepSparsePolySystem *sys,
                                         const FlintSolveRoot *root) {
  uint32_t nvars = sys->nvars;
  size_t eff_max_deg = (sys->max_deg == 0u) ? (size_t)FLINT_SOLVE_MAX_DEG : sys->max_deg;
  if (eff_max_deg > FLINT_SOLVE_MAX_DEG) return DM_INP;
  if (root->nvars != (size_t)nvars) return DM_REJ;
  if (root->field.deg < 1u || root->field.deg > eff_max_deg) return DM_REJ;
  if (!root->coords) return DM_INP;

  FsNf nf;
  int rc = fs_nf_parse_field(e, &root->field, 1, &nf);
  if (rc != DM_OK) return rc;
  fmpq_poly_t mod_q;
  rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != DM_OK) return rc;

  size_t deg = root->field.deg;
  fmpq_poly_t *h_coords = (fmpq_poly_t *)calloc((size_t)nvars, sizeof(fmpq_poly_t));
  if (!h_coords) return DM_OOM;
  for (uint32_t v = 0; v < nvars; v++) {
    rc = fs_fmpq_poly_from_flint_arr(e, root->coords + (size_t)v * deg, deg, &h_coords[v]);
    if (rc != DM_OK) { free(h_coords); return rc; }
  }

#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
  {
    u64 saved_top = e->arena.top;
    int handled = 0;
    int vrc = dm_check_rur_sparse_x64(e, sys, &nf, &mod_q, h_coords, nvars, deg, &handled);
    if (handled) { free(h_coords); return vrc; }
    e->arena.top = saved_top;
  }
#endif

  for (size_t j = 0; j < sys->n_eqs; j++) {
    u64 saved_top = e->arena.top;
    fmpq_poly_t ev;
    rc = dm_eval_sparse_poly_mod(e, &sys->eqs[j], nvars, h_coords, &mod_q, &ev);
    e->arena.top = saved_top;
    if (rc != DM_OK) { free(h_coords); return rc; }
    if (ev.length != 0ULL) { free(h_coords); return DM_REJ; }
  }
  for (size_t m = 0; m < sys->n_ineqs; m++) {
    if (sys->ineqs[m].kind != FLINT_INEQ_GT &&
        sys->ineqs[m].kind != FLINT_INEQ_GE &&
        sys->ineqs[m].kind != FLINT_INEQ_NE) { free(h_coords); return DM_INP; }
    u64 saved_top = e->arena.top;
    fmpq_poly_t qp;
    rc = dm_eval_sparse_poly_mod(e, &sys->ineqs[m].poly, nvars, h_coords, &mod_q, &qp);
    int sgn = 0;
    if (rc == DM_OK) rc = fs_nf_eval_sign_poly(e, &nf, &qp, &sgn);
    e->arena.top = saved_top;
    if (rc != DM_OK) { free(h_coords); return rc; }
    if (!dm_ineq_ok(sys->ineqs[m].kind, sgn)) { free(h_coords); return DM_REJ; }
  }
  free(h_coords);
  return DM_OK;
}

int brep_dm_check_rur_cert_sparse(const BrepSparsePolySystem *sys, const FlintSolveRoot *root) {
  if (!sys || !root || sys->nvars < 1u || sys->nvars > BREP_DM_MAX_VARS || sys->max_deg > FLINT_SOLVE_MAX_DEG ||
      (sys->n_eqs > 0u && !sys->eqs) || (sys->n_ineqs > 0u && !sys->ineqs)) return DM_INP;
  static const size_t kP[2] = { 1u << 20, 16u << 20 }, kA[2] = { 4u << 20, 64u << 20 }, kR[2] = { 2u << 20, 16u << 20 };
  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kP[attempt], kA[attempt], kR[attempt])) return DM_OOM;
    int rc = dm_check_rur_cert_sparse_impl(&env, sys, root);
    fs_env_free(&env);
    if (rc != DM_OOM) return rc;
  }
  return DM_OOM;
}

/* ================================
 * 2. Internal Sparse Polynomial Over Exact BigRat (`DmPoly`)
 * ================================ */

typedef struct { uint32_t var; uint32_t exp; } DmVP;
typedef struct { BigRat coeff; DmVP *exps; size_t n_exps; } DmTerm;
typedef struct { DmTerm *terms; size_t len; size_t cap; } DmPoly;
typedef struct { DmPoly poly; FlintIneqKind kind; int checked; } DmIneq;

static void dm_poly_init(DmPoly *p) { p->terms = NULL; p->len = 0u; p->cap = 0u; }

static void dm_poly_free(DmPoly *p) {
  if (!p) return;
  for (size_t i = 0; i < p->len; i++) free(p->terms[i].exps);
  free(p->terms);
  p->terms = NULL; p->len = 0u; p->cap = 0u;
}

static int dm_vp_cmp(const DmVP *a, size_t na, const DmVP *b, size_t nb) {
  if (na != nb) return (na < nb) ? -1 : 1;
  for (size_t i = 0; i < na; i++) {
    if (a[i].var != b[i].var) return (a[i].var < b[i].var) ? -1 : 1;
    if (a[i].exp != b[i].exp) return (a[i].exp < b[i].exp) ? -1 : 1;
  }
  return 0;
}

static int dm_vp_normalize(const DmVP *in, size_t n_in, DmVP **out, size_t *n_out) {
  *out = NULL; *n_out = 0u;
  if (n_in == 0u) return DM_OK;
  DmVP *buf = (DmVP *)malloc(n_in * sizeof(DmVP));
  if (!buf) return DM_OOM;
  size_t m = 0u;
  for (size_t i = 0; i < n_in; i++) {
    if (in[i].exp == 0u) continue;
    if (in[i].exp > DM_MAX_EXP) { free(buf); return DM_INP; }
    size_t pos = 0u;
    while (pos < m && buf[pos].var < in[i].var) pos++;
    if (pos < m && buf[pos].var == in[i].var) {
      if (buf[pos].exp > DM_MAX_EXP - in[i].exp) { free(buf); return DM_INP; }
      buf[pos].exp += in[i].exp;
    } else {
      for (size_t k = m; k > pos; k--) buf[k] = buf[k - 1u];
      buf[pos] = in[i];
      m++;
    }
  }
  if (m == 0u) { free(buf); return DM_OK; }
  *out = buf; *n_out = m;
  return DM_OK;
}

static int dm_poly_add_term(FsEnv *e, DmPoly *p, const BigRat *c,
                            const DmVP *exps, size_t n_exps) {
  if (c->num == BI_ZERO) return DM_OK;
  DmVP *norm = NULL; size_t nn = 0u;
  int rc = dm_vp_normalize(exps, n_exps, &norm, &nn);
  if (rc != DM_OK) return rc;

  size_t lo = 0u, hi = p->len;
  int found = 0;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2u;
    int cmp = dm_vp_cmp(norm, nn, p->terms[mid].exps, p->terms[mid].n_exps);
    if (cmp == 0) { lo = mid; found = 1; break; }
    if (cmp < 0) hi = mid; else lo = mid + 1u;
  }
  if (found) {
    free(norm);
    BigRat sum;
    if (br_add(&e->pool, &sum, &p->terms[lo].coeff, c) != 1ULL) return DM_OOM;
    if (sum.num == BI_ZERO) {
      free(p->terms[lo].exps);
      for (size_t k = lo + 1u; k < p->len; k++) p->terms[k - 1u] = p->terms[k];
      p->len--;
    } else {
      p->terms[lo].coeff = sum;
    }
    return DM_OK;
  }
  if (p->len == p->cap) {
    size_t ncap = (p->cap == 0u) ? 8u : p->cap * 2u;
    DmTerm *nt = (DmTerm *)realloc(p->terms, ncap * sizeof(DmTerm));
    if (!nt) { free(norm); return DM_OOM; }
    p->terms = nt; p->cap = ncap;
  }
  for (size_t k = p->len; k > lo; k--) p->terms[k] = p->terms[k - 1u];
  p->terms[lo].coeff = *c;
  p->terms[lo].exps = norm;
  p->terms[lo].n_exps = nn;
  p->len++;
  return DM_OK;
}

static int dm_poly_copy(DmPoly *dst, const DmPoly *src) {
  dm_poly_init(dst);
  if (src->len == 0u) return DM_OK;
  if (!(dst->terms = (DmTerm *)calloc(src->len, sizeof(DmTerm)))) return DM_OOM;
  dst->cap = src->len;
  for (size_t i = 0; i < src->len; i++) {
    dst->terms[i].coeff = src->terms[i].coeff; dst->terms[i].n_exps = src->terms[i].n_exps;
    if (src->terms[i].n_exps > 0u) {
      if (!(dst->terms[i].exps = (DmVP *)malloc(src->terms[i].n_exps * sizeof(DmVP)))) {
        dst->len = i; dm_poly_free(dst); return DM_OOM;
      }
      memcpy(dst->terms[i].exps, src->terms[i].exps, src->terms[i].n_exps * sizeof(DmVP));
    }
    dst->len = i + 1u;
  }
  return DM_OK;
}
static int dm_poly_from_sparse(FsEnv *e, const BrepSparsePoly *src, uint32_t nvars, DmPoly *out) {
  dm_poly_init(out);
  if (!src || (src->n_terms > 0u && !src->terms)) return DM_INP;
  for (size_t i = 0; i < src->n_terms; i++) {
    const BrepSparseTerm *tm = &src->terms[i];
    if (tm->n_exps > 0u && !tm->exps) { dm_poly_free(out); return DM_INP; }
    BigRat c; int rc = dm_br_from_sparse_term(&e->pool, tm, &c);
    if (rc != DM_OK) { dm_poly_free(out); return rc; }
    DmVP *vps = NULL;
    if (tm->n_exps > 0u) {
      if (!(vps = (DmVP *)malloc(tm->n_exps * sizeof(DmVP)))) { dm_poly_free(out); return DM_OOM; }
      for (size_t k = 0; k < tm->n_exps; k++) {
        if (tm->exps[k].var >= nvars || tm->exps[k].exp > DM_MAX_EXP) { free(vps); dm_poly_free(out); return DM_INP; }
        vps[k].var = tm->exps[k].var; vps[k].exp = tm->exps[k].exp;
      }
    }
    rc = dm_poly_add_term(e, out, &c, vps, tm->n_exps); free(vps);
    if (rc != DM_OK) { dm_poly_free(out); return rc; }
  }
  return DM_OK;
}
static int dm_poly_scale(FsEnv *e, const DmPoly *p, const BigRat *s, DmPoly *out) {
  dm_poly_init(out);
  if (s->num == BI_ZERO || p->len == 0u) return DM_OK;
  for (size_t i = 0; i < p->len; i++) {
    BigRat prod;
    if (br_mul(&e->pool, &prod, &p->terms[i].coeff, s) != 1ULL) { dm_poly_free(out); return DM_OOM; }
    int rc = dm_poly_add_term(e, out, &prod, p->terms[i].exps, p->terms[i].n_exps);
    if (rc != DM_OK) { dm_poly_free(out); return rc; }
  }
  return DM_OK;
}
static int dm_poly_mul(FsEnv *e, const DmPoly *a, const DmPoly *b, DmPoly *out) {
  dm_poly_init(out);
  if (a->len == 0u || b->len == 0u) return DM_OK;
  for (size_t i = 0; i < a->len; i++) {
    for (size_t j = 0; j < b->len; j++) {
      BigRat prod;
      if (br_mul(&e->pool, &prod, &a->terms[i].coeff, &b->terms[j].coeff) != 1ULL) { dm_poly_free(out); return DM_OOM; }
      size_t na = a->terms[i].n_exps, nb = b->terms[j].n_exps, nt = na + nb;
      DmVP *comb = nt > 0u ? (DmVP *)malloc(nt * sizeof(DmVP)) : NULL;
      if (nt > 0u && !comb) { dm_poly_free(out); return DM_OOM; }
      if (na > 0u) memcpy(comb, a->terms[i].exps, na * sizeof(DmVP));
      if (nb > 0u) memcpy(comb + na, b->terms[j].exps, nb * sizeof(DmVP));
      int rc = dm_poly_add_term(e, out, &prod, comb, nt); free(comb);
      if (rc != DM_OK) { dm_poly_free(out); return rc; }
    }
  }
  return DM_OK;
}
static int dm_poly_pow(FsEnv *e, const DmPoly *base, uint32_t exp, DmPoly *out) {
  dm_poly_init(out); BigRat one = { BI_ONE, BI_ONE };
  int rc = dm_poly_add_term(e, out, &one, NULL, 0u);
  if (rc != DM_OK || exp == 0u) return rc;
  DmPoly cur; rc = dm_poly_copy(&cur, base);
  if (rc != DM_OK) { dm_poly_free(out); return rc; }
  for (uint32_t p = exp; p > 0u; p >>= 1) {
    if (p & 1u) {
      DmPoly t; rc = dm_poly_mul(e, out, &cur, &t);
      if (rc != DM_OK) { dm_poly_free(&cur); dm_poly_free(out); return rc; }
      dm_poly_free(out); *out = t;
    }
    if (p > 1u) {
      DmPoly s; rc = dm_poly_mul(e, &cur, &cur, &s);
      if (rc != DM_OK) { dm_poly_free(&cur); dm_poly_free(out); return rc; }
      dm_poly_free(&cur); cur = s;
    }
  }
  dm_poly_free(&cur); return DM_OK;
}

static uint32_t dm_term_exp_in(const DmTerm *t, uint32_t var) {
  for (size_t k = 0; k < t->n_exps; k++) if (t->exps[k].var == var) return t->exps[k].exp;
  return 0u;
}

static uint32_t dm_poly_deg_in(const DmPoly *p, uint32_t var) {
  uint32_t mx = 0u;
  for (size_t i = 0; i < p->len; i++) {
    uint32_t ex = dm_term_exp_in(&p->terms[i], var);
    if (ex > mx) mx = ex;
  }
  return mx;
}

static uint32_t dm_poly_total_deg(const DmPoly *p) {
  uint64_t mx = 0ULL;
  for (size_t i = 0; i < p->len; i++) {
    uint64_t s = 0ULL;
    for (size_t k = 0; k < p->terms[i].n_exps; k++) s += (uint64_t)p->terms[i].exps[k].exp;
    if (s > mx) mx = s;
  }
  return (mx > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)mx;
}

static int dm_poly_subst(FsEnv *e, const DmPoly *p, uint32_t var,
                         const DmPoly *rhs, DmPoly *out) {
  dm_poly_init(out);
  for (size_t i = 0; i < p->len; i++) {
    const DmTerm *t = &p->terms[i];
    uint32_t ex = dm_term_exp_in(t, var);
    if (ex == 0u) {
      int rc = dm_poly_add_term(e, out, &t->coeff, t->exps, t->n_exps);
      if (rc != DM_OK) { dm_poly_free(out); return rc; }
      continue;
    }
    DmPoly base; dm_poly_init(&base);
    DmVP *rest = NULL; size_t nr = 0u;
    if (t->n_exps > 1u) {
      rest = (DmVP *)malloc((t->n_exps - 1u) * sizeof(DmVP));
      if (!rest) { dm_poly_free(out); return DM_OOM; }
      for (size_t k = 0; k < t->n_exps; k++) if (t->exps[k].var != var) rest[nr++] = t->exps[k];
    }
    int rc = dm_poly_add_term(e, &base, &t->coeff, rest, nr);
    free(rest);
    DmPoly pw, prod;
    if (rc == DM_OK) rc = dm_poly_pow(e, rhs, ex, &pw);
    else dm_poly_init(&pw);
    if (rc == DM_OK) rc = dm_poly_mul(e, &base, &pw, &prod);
    else dm_poly_init(&prod);
    dm_poly_free(&base); dm_poly_free(&pw);
    for (size_t j = 0; j < prod.len && rc == DM_OK; j++) {
      rc = dm_poly_add_term(e, out, &prod.terms[j].coeff, prod.terms[j].exps, prod.terms[j].n_exps);
    }
    dm_poly_free(&prod);
    if (rc != DM_OK) { dm_poly_free(out); return rc; }
  }
  return DM_OK;
}

static int dm_poly_is_nonzero_const(const DmPoly *p) {
  return (p->len == 1u && p->terms[0].n_exps == 0u && p->terms[0].coeff.num != BI_ZERO);
}

static void dm_poly_mark_vars(const DmPoly *p, uint8_t *mask) {
  for (size_t i = 0; i < p->len; i++) {
    for (size_t k = 0; k < p->terms[i].n_exps; k++) mask[p->terms[i].exps[k].var] = 1u;
  }
}

static int dm_poly_split_linear(FsEnv *e, const DmPoly *p, uint32_t var,
                                BigRat *q_out, DmPoly *r_out, int *ok_out) {
  *ok_out = 0;
  dm_poly_init(r_out);
  BigRat q = { BI_ZERO, BI_ONE };
  for (size_t i = 0; i < p->len; i++) {
    const DmTerm *t = &p->terms[i];
    uint32_t ex = dm_term_exp_in(t, var);
    if (ex == 0u) {
      int rc = dm_poly_add_term(e, r_out, &t->coeff, t->exps, t->n_exps);
      if (rc != DM_OK) { dm_poly_free(r_out); return rc; }
    } else if (ex == 1u && t->n_exps == 1u) {
      if (br_add(&e->pool, &q, &q, &t->coeff) != 1ULL) { dm_poly_free(r_out); return DM_OOM; }
    } else {
      dm_poly_free(r_out);
      return DM_OK;
    }
  }
  if (q.num == BI_ZERO) { dm_poly_free(r_out); return DM_OK; }
  *q_out = q; *ok_out = 1;
  return DM_OK;
}

/* ================================
 * 3. Iterative Linear Elimination (Matching Decompose.lean:elimLinear)
 * ================================ */

typedef struct { uint32_t var; DmPoly rhs; } DmSubst;

static void dm_substs_free(DmSubst *substs, size_t n) {
  for (size_t k = 0; k < n; k++) dm_poly_free(&substs[k].rhs);
  free(substs);
}

static int dm_elim_linear(FsEnv *e, uint32_t nvars,
                          DmPoly **eqs_io, size_t *n_eqs_io,
                          DmIneq *ineqs, size_t n_ineqs,
                          DmSubst **substs_out, size_t *n_substs_out,
                          uint8_t *eliminated_out, int *inconsistent_out) {
  *substs_out = NULL; *n_substs_out = 0u; *inconsistent_out = 0;
  memset(eliminated_out, 0, (size_t)nvars);
  DmPoly *eqs = *eqs_io;
  size_t m = *n_eqs_io, max_steps = (m < (size_t)nvars) ? m : (size_t)nvars, n_sub = 0u;
  DmSubst *substs = (DmSubst *)calloc(max_steps + 1u, sizeof(DmSubst));
  if (!substs) return DM_OOM;

  {
    size_t w = 0u;
    for (size_t i = 0; i < m; i++) {
      if (eqs[i].len == 0u) { dm_poly_free(&eqs[i]); continue; }
      if (dm_poly_is_nonzero_const(&eqs[i])) {
        for (size_t j = i; j < m; j++) dm_poly_free(&eqs[j]);
        *inconsistent_out = 1; *substs_out = substs; *n_substs_out = n_sub; *n_eqs_io = w;
        return DM_OK;
      }
      if (w != i) { eqs[w] = eqs[i]; dm_poly_init(&eqs[i]); }
      w++;
    }
    m = w; *n_eqs_io = m;
  }

  for (size_t step = 0; step < max_steps; step++) {
    int found = 0, best_prio = 100;
    size_t best_eq = 0u;
    uint32_t best_var = 0u;
    BigRat best_q = { BI_ZERO, BI_ONE };
    DmPoly best_r; dm_poly_init(&best_r);

    for (size_t ei = 0; ei < m; ei++) {
      uint8_t vm[BREP_DM_MAX_VARS]; memset(vm, 0, (size_t)nvars);
      dm_poly_mark_vars(&eqs[ei], vm);
      for (uint32_t v = 0; v < nvars; v++) {
        if (!vm[v]) continue;
        BigRat q; DmPoly r; int ok = 0;
        int rc = dm_poly_split_linear(e, &eqs[ei], v, &q, &r, &ok);
        if (rc != DM_OK) { *n_eqs_io = m; dm_poly_free(&best_r); dm_substs_free(substs, n_sub); return rc; }
        if (!ok) continue;
        uint32_t rdeg = dm_poly_total_deg(&r), max_od = 0u;
        size_t oocc = 0u;
        for (size_t ej = 0; ej < m; ej++) {
          if (ej == ei) continue;
          uint32_t d = dm_poly_deg_in(&eqs[ej], v);
          if (d > 0u) { oocc++; if (d > max_od) max_od = d; }
        }
        int prio = (rdeg == 0u) ? 0 : (oocc == 0u) ? 1 : (rdeg == 1u && r.len <= 4u) ? 2 :
                   (r.len <= 4u && max_od <= 1u) ? 3 : 100;
        if (prio < best_prio) {
          dm_poly_free(&best_r);
          best_prio = prio; best_eq = ei; best_var = v; best_q = q; best_r = r; found = 1;
          if (prio == 0) break;
        } else dm_poly_free(&r);
      }
      if (best_prio == 0) break;
    }
    if (!found) break;

    BigRat neg_one, inv_q;
    if (br_from_i64(&e->pool, &neg_one, -1) != 1ULL ||
        br_div(&e->pool, &inv_q, &neg_one, &best_q) != 1ULL) {
      *n_eqs_io = m; dm_poly_free(&best_r); dm_substs_free(substs, n_sub); return DM_OOM;
    }
    DmPoly rhs;
    int rc = dm_poly_scale(e, &best_r, &inv_q, &rhs);
    dm_poly_free(&best_r);
    if (rc != DM_OK) { *n_eqs_io = m; dm_substs_free(substs, n_sub); return rc; }
    substs[n_sub].var = best_var; substs[n_sub].rhs = rhs; n_sub++;
    eliminated_out[best_var] = 1u;

    dm_poly_free(&eqs[best_eq]);
    for (size_t k = best_eq + 1u; k < m; k++) eqs[k - 1u] = eqs[k];
    dm_poly_init(&eqs[m - 1u]);
    m--; *n_eqs_io = m;

    size_t w = 0u;
    for (size_t i = 0; i < m; i++) {
      if (dm_poly_deg_in(&eqs[i], best_var) > 0u) {
        DmPoly sp;
        rc = dm_poly_subst(e, &eqs[i], best_var, &substs[n_sub - 1u].rhs, &sp);
        if (rc != DM_OK) { *n_eqs_io = m; dm_substs_free(substs, n_sub); return rc; }
        dm_poly_free(&eqs[i]); eqs[i] = sp;
      }
      if (eqs[i].len == 0u) { dm_poly_free(&eqs[i]); continue; }
      if (dm_poly_is_nonzero_const(&eqs[i])) {
        *inconsistent_out = 1;
        for (size_t j = i; j < m; j++) dm_poly_free(&eqs[j]);
        *n_eqs_io = w; *substs_out = substs; *n_substs_out = n_sub;
        return DM_OK;
      }
      if (w != i) { eqs[w] = eqs[i]; dm_poly_init(&eqs[i]); }
      w++;
    }
    m = w; *n_eqs_io = m;
    for (size_t i = 0; i < n_ineqs; i++) {
      if (dm_poly_deg_in(&ineqs[i].poly, best_var) > 0u) {
        DmPoly siq;
        rc = dm_poly_subst(e, &ineqs[i].poly, best_var, &substs[n_sub - 1u].rhs, &siq);
        if (rc != DM_OK) { *n_eqs_io = m; dm_substs_free(substs, n_sub); return rc; }
        dm_poly_free(&ineqs[i].poly); ineqs[i].poly = siq;
      }
    }
  }
  *n_eqs_io = m; *substs_out = substs; *n_substs_out = n_sub;
  return DM_OK;
}

/* ================================
 * 4. Kuhn Bipartite Maximum Matching & Kosaraju 2-Pass SCC Condensation
 * ================================ */

typedef struct { uint32_t *vars; size_t n_vars; size_t *eq_idxs; size_t n_eqs; } DmBlock;
typedef struct { size_t *off; size_t *len; size_t *flat; } DmAdj;

static void dm_blocks_free(DmBlock *bs, size_t nb) {
  if (!bs) return;
  for (size_t i = 0; i < nb; i++) { free(bs[i].vars); free(bs[i].eq_idxs); }
  free(bs);
}
static void dm_adj_free(DmAdj *g) { free(g->off); free(g->len); free(g->flat); memset(g, 0, sizeof(*g)); }

static int dm_kuhn_dfs(const DmAdj *eq_adj, size_t e_idx, uint8_t *vis_v, int64_t *match_v) {
  size_t off = eq_adj->off[e_idx], len = eq_adj->len[e_idx];
  for (size_t i = 0; i < len; i++) {
    size_t v = eq_adj->flat[off + i];
    if (vis_v[v]) continue;
    vis_v[v] = 1u;
    if (match_v[v] < 0 || dm_kuhn_dfs(eq_adj, (size_t)match_v[v], vis_v, match_v)) {
      match_v[v] = (int64_t)e_idx;
      return 1;
    }
  }
  return 0;
}

static void dm_kosaraju_dfs1(const DmAdj *g, size_t u, uint8_t *vis, size_t *ord, size_t *olen) {
  vis[u] = 1u;
  for (size_t i = 0; i < g->len[u]; i++) {
    size_t w = g->flat[g->off[u] + i];
    if (!vis[w]) dm_kosaraju_dfs1(g, w, vis, ord, olen);
  }
  ord[(*olen)++] = u;
}

static void dm_kosaraju_dfs2(const DmAdj *rev, size_t u, uint8_t *vis, size_t *comp, size_t *clen) {
  vis[u] = 1u;
  comp[(*clen)++] = u;
  for (size_t i = 0; i < rev->len[u]; i++) {
    size_t w = rev->flat[rev->off[u] + i];
    if (!vis[w]) dm_kosaraju_dfs2(rev, w, vis, comp, clen);
  }
}

static int dm_adj_alloc(DmAdj *g, size_t n) {
  g->off = (size_t *)calloc(n, sizeof(size_t));
  g->len = (size_t *)calloc(n, sizeof(size_t));
  return (g->off && g->len) ? DM_OK : DM_OOM;
}

static int dm_decompose_scc(uint32_t nvars, const uint8_t *eliminated,
                            const DmPoly *eqs, size_t m,
                            DmBlock **blocks_out, size_t *n_blocks_out,
                            size_t **unm_out, size_t *n_unm_out) {
  *blocks_out = NULL; *n_blocks_out = 0u; *unm_out = NULL; *n_unm_out = 0u;
  uint8_t amask[BREP_DM_MAX_VARS]; memset(amask, 0, (size_t)nvars);
  for (size_t i = 0; i < m; i++) dm_poly_mark_vars(&eqs[i], amask);
  uint32_t avars[BREP_DM_MAX_VARS]; size_t na = 0u;
  for (uint32_t v = 0; v < nvars; v++) {
    if (amask[v]) avars[na++] = v;
    else if (!eliminated[v]) return DM_POS;
  }
  if (na == 0u) return DM_OK;
  if (m < na) return DM_POS;

  DmAdj eq_adj = {0}, dep_adj = {0}, rev_adj = {0};
  int64_t *match_v = NULL;
  uint8_t *eq_matched = NULL, *vis = NULL;
  size_t *ord = NULL, *cbuf = NULL, *unm = NULL, nb = 0u;
  DmBlock *rbs = NULL;
  int rc = DM_OOM;

  if (dm_adj_alloc(&eq_adj, m) != DM_OK) goto fail;
  size_t tot_e = 0u; uint8_t rmask[BREP_DM_MAX_VARS];
  for (size_t e = 0; e < m; e++) {
    memset(rmask, 0, (size_t)nvars); dm_poly_mark_vars(&eqs[e], rmask);
    size_t c = 0u; for (size_t vp = 0; vp < na; vp++) if (rmask[avars[vp]]) c++;
    eq_adj.off[e] = tot_e; eq_adj.len[e] = c; tot_e += c;
  }
  if (!(eq_adj.flat = (size_t *)calloc(tot_e + 1u, sizeof(size_t)))) goto fail;
  for (size_t e = 0; e < m; e++) {
    memset(rmask, 0, (size_t)nvars); dm_poly_mark_vars(&eqs[e], rmask);
    size_t pos = eq_adj.off[e];
    for (size_t vp = 0; vp < na; vp++) if (rmask[avars[vp]]) eq_adj.flat[pos++] = vp;
  }
  match_v = (int64_t *)malloc(na * sizeof(int64_t));
  vis = (uint8_t *)malloc(na * sizeof(uint8_t));
  eq_matched = (uint8_t *)calloc(m, sizeof(uint8_t));
  if (!match_v || !vis || !eq_matched) goto fail;
  for (size_t vp = 0; vp < na; vp++) match_v[vp] = -1;
  for (size_t e = 0; e < m; e++) { memset(vis, 0, na); dm_kuhn_dfs(&eq_adj, e, vis, match_v); }
  size_t n_mat = 0u;
  for (size_t vp = 0; vp < na; vp++) if (match_v[vp] >= 0) { n_mat++; eq_matched[(size_t)match_v[vp]] = 1u; }
  if (n_mat < na) { rc = DM_POS; goto fail; }

  if (dm_adj_alloc(&dep_adj, na) != DM_OK || dm_adj_alloc(&rev_adj, na) != DM_OK) goto fail;
  size_t dtot = 0u, roff = 0u;
  for (size_t u = 0; u < na; u++) {
    size_t e = (size_t)match_v[u], c = 0u; dep_adj.off[u] = dtot;
    for (size_t i = 0; i < eq_adj.len[e]; i++) {
      size_t w = eq_adj.flat[eq_adj.off[e] + i];
      if (w != u) { c++; rev_adj.len[w]++; }
    }
    dep_adj.len[u] = c; dtot += c;
  }
  for (size_t w = 0; w < na; w++) { rev_adj.off[w] = roff; roff += rev_adj.len[w]; }
  dep_adj.flat = (size_t *)calloc(dtot + 1u, sizeof(size_t));
  rev_adj.flat = (size_t *)calloc(dtot + 1u, sizeof(size_t));
  size_t *rcur = (size_t *)calloc(na, sizeof(size_t));
  if (!dep_adj.flat || !rev_adj.flat || !rcur) { free(rcur); goto fail; }
  for (size_t u = 0; u < na; u++) {
    size_t e = (size_t)match_v[u], pos = dep_adj.off[u];
    for (size_t i = 0; i < eq_adj.len[e]; i++) {
      size_t w = eq_adj.flat[eq_adj.off[e] + i];
      if (w != u) { dep_adj.flat[pos++] = w; rev_adj.flat[rev_adj.off[w] + rcur[w]++] = u; }
    }
  }
  free(rcur);

  ord = (size_t *)malloc(na * sizeof(size_t));
  cbuf = (size_t *)malloc(na * sizeof(size_t));
  rbs = (DmBlock *)calloc(na, sizeof(DmBlock));
  if (!ord || !cbuf || !rbs) goto fail;
  memset(vis, 0, na); size_t olen = 0u;
  for (size_t u = 0; u < na; u++) if (!vis[u]) dm_kosaraju_dfs1(&dep_adj, u, vis, ord, &olen);
  memset(vis, 0, na);
  for (size_t idx = olen; idx > 0u; idx--) {
    size_t u = ord[idx - 1u]; if (vis[u]) continue;
    size_t clen = 0u; dm_kosaraju_dfs2(&rev_adj, u, vis, cbuf, &clen);
    rbs[nb].vars = (uint32_t *)malloc(clen * sizeof(uint32_t));
    rbs[nb].eq_idxs = (size_t *)malloc(clen * sizeof(size_t));
    if (!rbs[nb].vars || !rbs[nb].eq_idxs) { nb++; goto fail; }
    rbs[nb].n_vars = clen; rbs[nb].n_eqs = clen;
    for (size_t j = 0; j < clen; j++) {
      rbs[nb].vars[j] = avars[cbuf[j]]; rbs[nb].eq_idxs[j] = (size_t)match_v[cbuf[j]];
    }
    nb++;
  }
  for (size_t i = 0; i < nb / 2u; i++) { DmBlock t = rbs[i]; rbs[i] = rbs[nb - 1u - i]; rbs[nb - 1u - i] = t; }
  size_t n_unm = 0u; for (size_t e = 0; e < m; e++) if (!eq_matched[e]) n_unm++;
  if (n_unm > 0u) {
    if (!(unm = (size_t *)malloc(n_unm * sizeof(size_t)))) goto fail;
    size_t k = 0u; for (size_t e = 0; e < m; e++) if (!eq_matched[e]) unm[k++] = e;
  }
  *blocks_out = rbs; *n_blocks_out = nb; *unm_out = unm; *n_unm_out = n_unm;
  rbs = NULL; unm = NULL; rc = DM_OK;
fail:
  dm_blocks_free(rbs, nb); free(unm); free(cbuf); free(ord); free(vis); free(eq_matched); free(match_v);
  dm_adj_free(&dep_adj); dm_adj_free(&rev_adj); dm_adj_free(&eq_adj);
  return rc;
}

/* ================================
 * 5. Branch State & Exact Number-Field Helpers
 * ================================ */

typedef struct {
  FlintNfField field;
  size_t       nvars;
  FlintBigRat *coords;
  uint8_t     *solved;
} DmBranch;

static void dm_branch_free(DmBranch *b) {
  if (!b) return;
  if (b->coords) {
    size_t n = b->nvars * b->field.deg;
    for (size_t i = 0; i < n; i++) fs_bigrat_clear(&b->coords[i]);
    free(b->coords);
  }
  free(b->solved);
  fs_nf_field_clear(&b->field);
  memset(b, 0, sizeof(*b));
}

static int dm_bigrat_clone(const FlintBigRat *s, FlintBigRat *d) {
  memset(d, 0, sizeof(*d));
  d->num = s->num; d->den = (s->den == 0) ? 1 : s->den; d->exact_i64 = s->exact_i64; d->approx = s->approx;
  if (s->num_str) {
    size_t l = strlen(s->num_str) + 1u;
    if (!(d->num_str = (char *)malloc(l))) return DM_OOM;
    memcpy(d->num_str, s->num_str, l);
  }
  if (s->den_str) {
    size_t l = strlen(s->den_str) + 1u;
    if (!(d->den_str = (char *)malloc(l))) { free(d->num_str); d->num_str = NULL; return DM_OOM; }
    memcpy(d->den_str, s->den_str, l);
  }
  return DM_OK;
}
static int dm_field_clone(const FlintNfField *s, FlintNfField *d) {
  memset(d, 0, sizeof(*d)); d->deg = s->deg; d->theta_approx = s->theta_approx;
  for (size_t i = 0; i <= s->deg; i++) {
    int rc = dm_bigrat_clone(&s->minpoly[i], &d->minpoly[i]);
    if (rc != DM_OK) { fs_nf_field_clear(d); return rc; }
  }
  if (dm_bigrat_clone(&s->theta_lo, &d->theta_lo) != DM_OK ||
      dm_bigrat_clone(&s->theta_hi, &d->theta_hi) != DM_OK) { fs_nf_field_clear(d); return DM_OOM; }
  return DM_OK;
}
static FlintBigRat dm_mk_i64_rat(int64_t n, int64_t d) {
  FlintBigRat r = {0}; r.num = n; r.den = d; r.exact_i64 = 1; r.approx = (double)n / (double)d; return r;
}
static int dm_branch_alloc(DmBranch *nb, const DmBranch *br, const FlintNfField *nf, const uint32_t *bvars, size_t r) {
  memset(nb, 0, sizeof(*nb));
  int rc = dm_field_clone(nf, &nb->field);
  if (rc != DM_OK) return rc;
  size_t ndeg = nb->field.deg; nb->nvars = br->nvars;
  nb->coords = (FlintBigRat *)calloc(nb->nvars * ndeg, sizeof(FlintBigRat));
  nb->solved = (uint8_t *)malloc(nb->nvars * sizeof(uint8_t));
  if (!nb->coords || !nb->solved) { dm_branch_free(nb); return DM_OOM; }
  memcpy(nb->solved, br->solved, nb->nvars);
  for (size_t j = 0; j < r; j++) nb->solved[bvars[j]] = 1u;
  for (size_t i = 0; i < nb->nvars * ndeg; i++) nb->coords[i] = dm_mk_i64_rat(0, 1);
  return DM_OK;
}
static int dm_branch_copy_var(FlintBigRat *dst, const FlintBigRat *src, size_t n) {
  for (size_t d = 0; d < n; d++) {
    fs_bigrat_clear(&dst[d]);
    int rc = dm_bigrat_clone(&src[d], &dst[d]);
    if (rc != DM_OK) return rc;
  }
  return DM_OK;
}

static int dm_branch_init_q(DmBranch *b, uint32_t nvars) {
  memset(b, 0, sizeof(*b));
  b->field.deg = 1u;
  b->field.minpoly[0] = dm_mk_i64_rat(0, 1); b->field.minpoly[1] = dm_mk_i64_rat(1, 1);
  b->field.theta_lo = dm_mk_i64_rat(0, 1); b->field.theta_hi = dm_mk_i64_rat(0, 1);
  b->nvars = (size_t)nvars;
  b->coords = (FlintBigRat *)calloc((size_t)nvars, sizeof(FlintBigRat));
  b->solved = (uint8_t *)calloc((size_t)nvars, sizeof(uint8_t));
  if (!b->coords || !b->solved) { dm_branch_free(b); return DM_OOM; }
  for (uint32_t v = 0; v < nvars; v++) b->coords[v] = dm_mk_i64_rat(0, 1);
  return DM_OK;
}
static int dm_bigrat_is_zero(const FlintBigRat *r) {
  if (r->exact_i64) return (r->num == 0);
  if (!r->num_str || r->num_str[0] == '\0') return 1;
  const char *s = r->num_str; if (*s == '-' || *s == '+') s++;
  while (*s) { if (*s != '0') return 0; s++; }
  return 1;
}
static int dm_branch_var_is_rat(const DmBranch *b, uint32_t v) {
  for (size_t j = 1u; j < b->field.deg; j++) if (!dm_bigrat_is_zero(&b->coords[(size_t)v * b->field.deg + j])) return 0;
  return 1;
}

static int dm_nf_mul(FsEnv *e, const fmpq_poly_t *a, const fmpq_poly_t *b, const fmpq_poly_t *m, fmpq_poly_t *o) {
  fmpq_poly_t p = {0}, r = {0}; p.den = BI_ONE; r.den = BI_ONE;
  if (a->length == 0ULL || b->length == 0ULL) { *o = r; return DM_OK; }
  if (fmpq_poly_mul(&e->poly, &p, a, b) != 1ULL || fmpq_poly_rem(&e->poly, &r, &p, m) != 1ULL) return DM_OOM;
  *o = r; return DM_OK;
}
static int dm_nf_add(FsEnv *e, const fmpq_poly_t *a, const fmpq_poly_t *b, const fmpq_poly_t *m, fmpq_poly_t *o) {
  fmpq_poly_t s = {0}, r = {0}; s.den = BI_ONE; r.den = BI_ONE;
  if (fmpq_poly_add(&e->poly, &s, a, b) != 1ULL || fmpq_poly_rem(&e->poly, &r, &s, m) != 1ULL) return DM_OOM;
  *o = r; return DM_OK;
}
static int dm_nf_sub(FsEnv *e, const fmpq_poly_t *a, const fmpq_poly_t *b, const fmpq_poly_t *m, fmpq_poly_t *o) {
  fmpq_poly_t d = {0}, r = {0}; d.den = BI_ONE; r.den = BI_ONE;
  if (fmpq_poly_sub(&e->poly, &d, a, b) != 1ULL || fmpq_poly_rem(&e->poly, &r, &d, m) != 1ULL) return DM_OOM;
  *o = r; return DM_OK;
}
static int dm_nf_madd(FsEnv *e, fmpq_poly_t *acc, const fmpq_poly_t *a, const fmpq_poly_t *b, const fmpq_poly_t *m, int sub) {
  fmpq_poly_t p; int rc = dm_nf_mul(e, a, b, m, &p);
  return (rc != DM_OK) ? rc : (sub ? dm_nf_sub(e, acc, &p, m, acc) : dm_nf_add(e, acc, &p, m, acc));
}
static int dm_eval_u_lin(FsEnv *e, const fmpq_poly_t *alpha, const fmpq_poly_t *beta,
                         const fmpq_poly_t *tval, size_t r, const fmpq_poly_t *m, fmpq_poly_t *out) {
  for (size_t j = 0; j < r; j++) {
    out[j] = beta[j];
    int rc = dm_nf_madd(e, &out[j], &alpha[j], tval, m, 0);
    if (rc != DM_OK) return rc;
  }
  return DM_OK;
}

static int dm_load_branch_coords(FsEnv *e, const DmBranch *br, fmpq_poly_t **out) {
  fmpq_poly_t *h = (fmpq_poly_t *)calloc(br->nvars, sizeof(fmpq_poly_t));
  if (!h) return DM_OOM;
  for (size_t v = 0; v < br->nvars; v++) {
    if (br->solved[v]) {
      int rc = fs_fmpq_poly_from_flint_arr(e, br->coords + v * br->field.deg, br->field.deg, &h[v]);
      if (rc != DM_OK) { free(h); return rc; }
    } else h[v].den = BI_ONE;
  }
  *out = h;
  return DM_OK;
}

static int dm_fmpq_poly_compose_mod(FsEnv *e, const fmpq_poly_t *p, const fmpq_poly_t *sub,
                                    const fmpq_poly_t *mod_q, fmpq_poly_t *out) {
  memset(out, 0, sizeof(*out)); out->den = BI_ONE;
  if (p->length == 0ULL) return DM_OK;
  fmpq_poly_t acc = {0}, cp = {0}; acc.den = BI_ONE;
  for (u64 idx = p->length; idx > 0ULL; idx--) {
    if (acc.length > 0ULL) {
      int rc = dm_nf_mul(e, &acc, sub, mod_q, &acc);
      if (rc != DM_OK) return rc;
    }
    BigRat cj;
    int rc = fs_fmpq_poly_coeff_br(&e->pool, p, (size_t)(idx - 1ULL), &cj);
    if (rc != DM_OK) return rc;
    if (cj.num != BI_ZERO) {
      rc = dm_const_poly(e, &cp, cj.num, cj.den, NULL);
      if (rc == DM_OK) rc = dm_nf_add(e, &acc, &cp, mod_q, &acc);
      if (rc != DM_OK) return rc;
    }
  }
  *out = acc; return DM_OK;
}
static int dm_export_poly_to_flint(FsEnv *e, const fmpq_poly_t *p, size_t deg, FlintBigRat *dst) {
  for (size_t j = 0; j < deg; j++) {
    BigRat br;
    int rc = fs_fmpq_poly_coeff_br(&e->pool, p, j, &br);
    if (rc == DM_OK) rc = fs_br_to_flint(&e->pool, &br, &dst[j]);
    if (rc != DM_OK) return rc;
  }
  return DM_OK;
}
static int dm_lift_k_poly(FsEnv *src_e, FsEnv *dst_e, const fmpq_poly_t *src_p, size_t kdeg,
                          const fmpq_poly_t *z_in_new, const fmpq_poly_t *new_mod, fmpq_poly_t *dst_p) {
  FlintBigRat tmp_br[FLINT_SOLVE_MAX_DEG] = {0};
  int rc = dm_export_poly_to_flint(src_e, src_p, kdeg, tmp_br);
  if (rc == DM_OK) {
    fmpq_poly_t tmp_q;
    rc = fs_fmpq_poly_from_flint_arr(dst_e, tmp_br, kdeg, &tmp_q);
    if (rc == DM_OK) rc = dm_fmpq_poly_compose_mod(dst_e, &tmp_q, z_in_new, new_mod, dst_p);
  }
  for (size_t i = 0; i < kdeg; i++) fs_bigrat_clear(&tmp_br[i]);
  return rc;
}

/* Evaluate DmPoly (owned by src_env) at h_coords (owned by ev_env) mod mod_q. */
static int dm_eval_dmpoly_env(FsEnv *src_env, FsEnv *ev_env, const DmPoly *p,
                              const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                              fmpq_poly_t *out) {
  memset(out, 0, sizeof(*out)); out->den = BI_ONE;
  fmpq_poly_t acc = {0}; acc.den = BI_ONE;
  for (size_t i = 0; i < p->len; i++) {
    const DmTerm *t = &p->terms[i];
    if (t->coeff.num == BI_ZERO) continue;
    BigRat cbr = t->coeff;
    if (src_env != ev_env) {
      FlintBigRat fbr;
      int rc = fs_br_to_flint(&src_env->pool, &t->coeff, &fbr);
      if (rc != DM_OK) return rc;
      rc = fs_br_from_flint(&ev_env->pool, &fbr, &cbr);
      fs_bigrat_clear(&fbr);
      if (rc != DM_OK) return rc;
    }
    fmpq_poly_t tp;
    int rc_c = dm_const_poly(ev_env, &tp, cbr.num, cbr.den, mod_q);
    if (rc_c != DM_OK) return rc_c;
    for (size_t k = 0; k < t->n_exps && tp.length > 0ULL; k++) {
      fmpq_poly_t pw;
      int rc = dm_fmpq_poly_powmod(ev_env, &pw, &h_coords[t->exps[k].var], t->exps[k].exp, mod_q);
      if (rc == DM_OK) rc = dm_nf_mul(ev_env, &tp, &pw, mod_q, &tp);
      if (rc != DM_OK) return rc;
    }
    if (tp.length > 0ULL) {
      int rc = dm_nf_add(ev_env, &acc, &tp, mod_q, &acc);
      if (rc != DM_OK) return rc;
    }
  }
  *out = acc;
  return DM_OK;
}

static int dm_eval_sparse_poly_mod(FsEnv *e, const BrepSparsePoly *poly, uint32_t nvars,
                                   const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                                   fmpq_poly_t *out) {
  DmPoly dp;
  int rc = dm_poly_from_sparse(e, poly, nvars, &dp);
  if (rc != DM_OK) return rc;
  rc = dm_eval_dmpoly_env(e, e, &dp, h_coords, mod_q, out);
  dm_poly_free(&dp);
  return rc;
}

static int dm_nf_inv_poly(FsEnv *e, FsNf *nf, fmpq_poly_t *mod_q,
                          const fmpq_poly_t *a, fmpq_poly_t *inv_out) {
  int sgn = 0;
  int rc = fs_nf_eval_sign_poly(e, nf, a, &sgn);
  if (rc != DM_OK) return rc;
  if (sgn == 0) return DM_REJ;
  rc = fs_fmpz_poly_to_fmpq(e, &nf->minpoly, mod_q);
  if (rc != DM_OK) return rc;
  fmpq_poly_t g = {0}, s = {0}; g.den = BI_ONE; s.den = BI_ONE;
  if (fmpq_poly_xgcd(&e->poly, &g, &s, NULL, a, mod_q) != 1ULL) return DM_OOM;
  if (g.length != 1ULL) return DM_CAP;
  BigRat g0, inv_g0, one = { BI_ONE, BI_ONE };
  rc = fs_fmpq_poly_coeff_br(&e->pool, &g, 0u, &g0);
  if (rc != DM_OK) return rc;
  if (br_div(&e->pool, &inv_g0, &one, &g0) != 1ULL) return DM_OOM;
  fmpq_poly_t sc;
  rc = dm_const_poly(e, &sc, inv_g0.num, inv_g0.den, NULL);
  return (rc == DM_OK) ? dm_nf_mul(e, &s, &sc, mod_q, inv_out) : rc;
}

/* ================================
 * 6. Conversion from DmPoly to Dense FlintPolySystem (<= 16 local vars)
 * ================================ */

typedef struct {
  FlintPolySystem  sys;
  FlintSolvePoly  *eqs;
  FlintSolveIneq  *ineqs;
  FlintSolveTerm **term_bufs;
  size_t           n_bufs;
  char           **str_bufs;
  size_t           n_strs;
} DmLocalSys;

static void dm_local_sys_free(DmLocalSys *ls) {
  if (!ls) return;
  for (size_t i = 0; i < ls->n_bufs; i++) free(ls->term_bufs[i]);
  for (size_t i = 0; i < ls->n_strs; i++) free(ls->str_bufs[i]);
  free(ls->term_bufs); free(ls->str_bufs); free(ls->eqs); free(ls->ineqs);
  memset(ls, 0, sizeof(*ls));
}
static int dm_local_track_str(DmLocalSys *ls, char *s) {
  if (!s) return DM_OK;
  char **g = (char **)realloc(ls->str_bufs, (ls->n_strs + 1u) * sizeof(char *));
  if (!g) { free(s); return DM_OOM; }
  ls->str_bufs = g; ls->str_bufs[ls->n_strs++] = s; return DM_OK;
}
static int dm_local_track_terms(DmLocalSys *ls, FlintSolveTerm *ts) {
  if (!ts) return DM_OK;
  FlintSolveTerm **g = (FlintSolveTerm **)realloc(ls->term_bufs, (ls->n_bufs + 1u) * sizeof(FlintSolveTerm *));
  if (!g) { free(ts); return DM_OOM; }
  ls->term_bufs = g; ls->term_bufs[ls->n_bufs++] = ts; return DM_OK;
}
static int dm_fill_solve_term_br(BiPool *pool, DmLocalSys *ls, const BigRat *br, FlintSolveTerm *out) {
  memset(out, 0, sizeof(*out));
  int64_t ni = 0, di = 1;
  if (fs_bi_to_i64_exact(pool, br->num, &ni) && fs_bi_to_i64_exact(pool, br->den, &di) && di > 0) {
    out->num = ni; out->den = di; return DM_OK;
  }
  char *ns = fs_bi_to_dec_str(pool, br->num), *ds = fs_bi_to_dec_str(pool, br->den);
  if (!ns || !ds) { free(ns); free(ds); return DM_OOM; }
  int rc = dm_local_track_str(ls, ns);
  if (rc == DM_OK) rc = dm_local_track_str(ls, ds); else free(ds);
  if (rc != DM_OK) return rc;
  out->den = 1; out->num_str = ns; out->den_str = ds; return DM_OK;
}

static int dm_poly_to_flint_solve(BiPool *pool, DmLocalSys *ls, const DmPoly *p,
                                  const int32_t *var_to_local, FlintSolvePoly *out) {
  out->terms = NULL; out->n_terms = 0u;
  if (p->len == 0u) return DM_OK;
  FlintSolveTerm *ts = (FlintSolveTerm *)calloc(p->len, sizeof(FlintSolveTerm));
  if (!ts) return DM_OOM;
  int rc = dm_local_track_terms(ls, ts);
  if (rc != DM_OK) return rc;
  for (size_t i = 0; i < p->len; i++) {
    rc = dm_fill_solve_term_br(pool, ls, &p->terms[i].coeff, &ts[i]);
    if (rc != DM_OK) return rc;
    for (size_t k = 0; k < p->terms[i].n_exps; k++) {
      int32_t lv = var_to_local[p->terms[i].exps[k].var];
      if (lv < 0 || (uint32_t)lv >= FLINT_SOLVE_MAX_VARS) return DM_CAP;
      ts[i].exp[lv] = p->terms[i].exps[k].exp;
    }
  }
  out->terms = ts; out->n_terms = p->len;
  return DM_OK;
}

static int dm_poly_to_flint_over_k(FsEnv *e, DmLocalSys *ls, const DmPoly *p,
                                   const int32_t *v2l, uint32_t z_var,
                                   const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                                   FlintSolvePoly *out) {
  out->terms = NULL; out->n_terms = 0u;
  if (p->len == 0u) return DM_OK;
  typedef struct { uint32_t lexp[FLINT_SOLVE_MAX_VARS]; fmpq_poly_t kc; } KMonom;
  KMonom *km = NULL; size_t nk = 0u, ck = 0u;
  for (size_t i = 0; i < p->len; i++) {
    const DmTerm *t = &p->terms[i];
    if (t->coeff.num == BI_ZERO) continue;
    uint32_t lexp[FLINT_SOLVE_MAX_VARS] = {0};
    fmpq_poly_t kc;
    if (dm_const_poly(e, &kc, t->coeff.num, t->coeff.den, mod_q) != DM_OK) { free(km); return DM_OOM; }
    for (size_t k = 0; k < t->n_exps && kc.length > 0ULL; k++) {
      int32_t lv = v2l[t->exps[k].var];
      if (lv >= 0) {
        if (lexp[lv] > UINT32_MAX - t->exps[k].exp) { free(km); return DM_INP; }
        lexp[lv] += t->exps[k].exp;
      } else {
        fmpq_poly_t pw;
        int rc = dm_fmpq_poly_powmod(e, &pw, &h_coords[t->exps[k].var], t->exps[k].exp, mod_q);
        if (rc == DM_OK) rc = dm_nf_mul(e, &kc, &pw, mod_q, &kc);
        if (rc != DM_OK) { free(km); return rc; }
      }
    }
    if (kc.length == 0ULL) continue;
    size_t fi = nk;
    for (size_t j = 0; j < nk; j++) if (memcmp(km[j].lexp, lexp, sizeof(lexp)) == 0) { fi = j; break; }
    if (fi < nk) {
      int rc = dm_nf_add(e, &km[fi].kc, &kc, mod_q, &km[fi].kc);
      if (rc != DM_OK) { free(km); return rc; }
    } else {
      if (nk == ck) {
        size_t ncap = (ck == 0u) ? 16u : ck * 2u;
        KMonom *ng = (KMonom *)realloc(km, ncap * sizeof(KMonom));
        if (!ng) { free(km); return DM_OOM; }
        km = ng; ck = ncap;
      }
      memcpy(km[nk].lexp, lexp, sizeof(lexp)); km[nk++].kc = kc;
    }
  }
  size_t tot = 0u, idx = 0u;
  for (size_t j = 0; j < nk; j++) for (u64 d = 0ULL; d < km[j].kc.length; d++) if (km[j].kc.coeffs[d] != BI_ZERO) tot++;
  if (tot == 0u) { free(km); return DM_OK; }
  FlintSolveTerm *ts = (FlintSolveTerm *)calloc(tot, sizeof(FlintSolveTerm));
  if (!ts) { free(km); return DM_OOM; }
  int rc = dm_local_track_terms(ls, ts);
  if (rc != DM_OK) { free(km); return rc; }
  for (size_t j = 0; j < nk; j++) {
    for (u64 d = 0ULL; d < km[j].kc.length; d++) {
      if (km[j].kc.coeffs[d] == BI_ZERO) continue;
      BigRat br;
      rc = fs_fmpq_poly_coeff_br(&e->pool, &km[j].kc, (size_t)d, &br);
      if (rc == DM_OK) rc = dm_fill_solve_term_br(&e->pool, ls, &br, &ts[idx]);
      if (rc != DM_OK) { free(km); return rc; }
      memcpy(ts[idx].exp, km[j].lexp, sizeof(ts[idx].exp));
      if (ts[idx].exp[z_var] > UINT32_MAX - (uint32_t)d) { free(km); return DM_INP; }
      ts[idx++].exp[z_var] += (uint32_t)d;
    }
  }
  free(km); out->terms = ts; out->n_terms = idx; return DM_OK;
}

/* ================================
 * 7. Fast K-Algebraic Linear / Quadratic / Circle / Sphere Block Solver
 * ================================ */

static int dm_add_minpoly_and_bracket(FsEnv *e, const FsNf *nf, DmLocalSys *ls, uint32_t z_var,
                                      FlintSolvePoly *eq_slot, FlintSolveIneq *iq_lo, FlintSolveIneq *iq_hi) {
  size_t nm = 0u, mi = 0u;
  for (u64 d = 0ULL; d < nf->minpoly.length; d++) if (nf->minpoly.coeffs[d] != BI_ZERO) nm++;
  FlintSolveTerm *mt = (FlintSolveTerm *)calloc(nm, sizeof(FlintSolveTerm));
  FlintSolveTerm *il = (FlintSolveTerm *)calloc(2u, sizeof(FlintSolveTerm));
  FlintSolveTerm *ih = (FlintSolveTerm *)calloc(2u, sizeof(FlintSolveTerm));
  if (!mt || !il || !ih) { free(mt); free(il); free(ih); return DM_OOM; }
  int rc = dm_local_track_terms(ls, mt);
  if (rc == DM_OK) rc = dm_local_track_terms(ls, il); else free(il);
  if (rc == DM_OK) rc = dm_local_track_terms(ls, ih); else free(ih);
  for (u64 d = 0ULL; d < nf->minpoly.length && rc == DM_OK; d++) {
    if (nf->minpoly.coeffs[d] == BI_ZERO) continue;
    BigRat brc = { nf->minpoly.coeffs[d], BI_ONE };
    rc = dm_fill_solve_term_br(&e->pool, ls, &brc, &mt[mi]);
    mt[mi++].exp[z_var] = (uint32_t)d;
  }
  if (rc == DM_OK) {
    eq_slot->terms = mt; eq_slot->n_terms = mi;
    il[0].num = 1; il[0].den = 1; il[0].exp[z_var] = 1u;
    BigRat nlo = { bi_neg(&e->pool, nf->lo.num), nf->lo.den };
    if (nlo.num == BI_OOM) rc = DM_OOM;
    if (rc == DM_OK) rc = dm_fill_solve_term_br(&e->pool, ls, &nlo, &il[1]);
    ih[0].num = -1; ih[0].den = 1; ih[0].exp[z_var] = 1u;
    if (rc == DM_OK) rc = dm_fill_solve_term_br(&e->pool, ls, &nf->hi, &ih[1]);
    iq_lo->poly.terms = il; iq_lo->poly.n_terms = 2u; iq_lo->kind = FLINT_INEQ_GT;
    iq_hi->poly.terms = ih; iq_hi->poly.n_terms = 2u; iq_hi->kind = FLINT_INEQ_GT;
  }
  return rc;
}

static int dm_solve_sqrt_over_k(FsEnv *e, FsNf *nf, const fmpq_poly_t *delta, size_t max_deg,
                                FlintNfField *field_out, fmpq_poly_t *z_in_new_out,
                                fmpq_poly_t *w_in_new_out, size_t *n_joins_io, FsEnv *out_env) {
  if (delta->length == 1ULL) {
    BigRat q; int rc = fs_fmpq_poly_coeff_br(&e->pool, delta, 0u, &q);
    if (rc != DM_OK) return rc;
    DmLocalSys ls = {0}; FlintSolveTerm eq_t[2] = {0}, iq_t[1] = {0};
    eq_t[0].num = 1; eq_t[0].den = 1; eq_t[0].exp[0] = 2u;
    BigRat nq = { bi_neg(&e->pool, q.num), q.den };
    if (nq.num == BI_OOM) return DM_OOM;
    if ((rc = dm_fill_solve_term_br(&e->pool, &ls, &nq, &eq_t[1])) != DM_OK) { dm_local_sys_free(&ls); return rc; }
    iq_t[0].num = 1; iq_t[0].den = 1; iq_t[0].exp[0] = 1u;
    FlintSolvePoly eqs[1] = { { eq_t, 2u } }; FlintSolveIneq iqs[1] = { { { iq_t, 1u }, FLINT_INEQ_GT } };
    FlintPolySystem sys = { 1u, eqs, 1u, iqs, 1u, max_deg }; FlintSolveResult res;
    rc = flint_solve_system(&sys, &res); dm_local_sys_free(&ls);
    if (rc != DM_OK) return rc;
    if (res.n_roots != 1u) { flint_solve_result_free(&res); return DM_CAP; }
    FlintNfField kf;
    if ((rc = fs_nf_export_field(e, nf, &kf)) != DM_OK) { flint_solve_result_free(&res); return rc; }
    if (res.roots[0].field.deg == 1u) {
      *field_out = kf; memset(z_in_new_out, 0, sizeof(*z_in_new_out));
      if (fmpq_poly_fit_length(&out_env->arena, z_in_new_out, 2ULL) != 1ULL) {
        flint_solve_result_free(&res); fs_nf_field_clear(field_out); return DM_OOM;
      }
      z_in_new_out->coeffs[0] = BI_ZERO; z_in_new_out->coeffs[1] = BI_ONE;
      z_in_new_out->den = BI_ONE; z_in_new_out->length = (kf.deg == 1u) ? 0ULL : 2ULL;
      rc = fs_fmpq_poly_from_flint_arr(out_env, res.roots[0].coords, 1u, w_in_new_out);
      flint_solve_result_free(&res);
      if (rc != DM_OK) fs_nf_field_clear(field_out);
      return rc;
    }
    if (kf.deg == 1u) {
      fs_nf_field_clear(&kf);
      rc = dm_field_clone(&res.roots[0].field, field_out);
      if (rc == DM_OK) {
        memset(z_in_new_out, 0, sizeof(*z_in_new_out)); z_in_new_out->den = BI_ONE;
        rc = fs_fmpq_poly_from_flint_arr(out_env, res.roots[0].coords, res.roots[0].field.deg, w_in_new_out);
      }
      flint_solve_result_free(&res);
      if (rc != DM_OK) fs_nf_field_clear(field_out);
      return rc;
    }
    FlintNfJoinOut jout; rc = flint_nf_join_primitive(&kf, &res.roots[0].field, &jout);
    fs_nf_field_clear(&kf);
    if (rc != DM_OK) { flint_solve_result_free(&res); return rc; }
    (*n_joins_io)++;
    if (jout.joined.deg > max_deg) { flint_nf_join_free(&jout); flint_solve_result_free(&res); return DM_DEG; }
    rc = dm_field_clone(&jout.joined, field_out);
    if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(out_env, jout.a_in_joined, jout.joined.deg, z_in_new_out);
    if (rc == DM_OK) {
      FsNf jnf; fmpq_poly_t jmod, be, wb;
      rc = fs_nf_parse_field(out_env, &jout.joined, 0, &jnf);
      if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(out_env, &jnf.minpoly, &jmod);
      if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(out_env, jout.b_in_joined, jout.joined.deg, &be);
      if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(out_env, res.roots[0].coords, res.roots[0].field.deg, &wb);
      if (rc == DM_OK) rc = dm_fmpq_poly_compose_mod(out_env, &wb, &be, &jmod, w_in_new_out);
    }
    flint_nf_join_free(&jout); flint_solve_result_free(&res);
    if (rc != DM_OK) fs_nf_field_clear(field_out);
    return rc;
  }
  DmLocalSys ls = {0}; size_t n_dt = 1u, ti = 1u;
  for (u64 d = 0ULL; d < delta->length; d++) if (delta->coeffs[d] != BI_ZERO) n_dt++;
  FlintSolveTerm *eq0_t = (FlintSolveTerm *)calloc(n_dt, sizeof(FlintSolveTerm));
  if (!eq0_t) return DM_OOM;
  int rc = dm_local_track_terms(&ls, eq0_t);
  if (rc != DM_OK) { dm_local_sys_free(&ls); return rc; }
  eq0_t[0].num = 1; eq0_t[0].den = 1; eq0_t[0].exp[0] = 2u;
  for (u64 d = 0ULL; d < delta->length; d++) {
    if (delta->coeffs[d] == BI_ZERO) continue;
    BigRat br; if ((rc = fs_fmpq_poly_coeff_br(&e->pool, delta, (size_t)d, &br)) != DM_OK) { dm_local_sys_free(&ls); return rc; }
    BigRat nbr = { bi_neg(&e->pool, br.num), br.den };
    if (nbr.num == BI_OOM) { dm_local_sys_free(&ls); return DM_OOM; }
    if ((rc = dm_fill_solve_term_br(&e->pool, &ls, &nbr, &eq0_t[ti])) != DM_OK) { dm_local_sys_free(&ls); return rc; }
    eq0_t[ti++].exp[1] = (uint32_t)d;
  }
  FlintSolveTerm iq0_t[1] = {0}; iq0_t[0].num = 1; iq0_t[0].den = 1; iq0_t[0].exp[0] = 1u;
  FlintSolvePoly eqs[2] = { { eq0_t, ti }, { NULL, 0u } };
  FlintSolveIneq iqs[3] = { { { iq0_t, 1u }, FLINT_INEQ_GT }, { { NULL, 0u }, FLINT_INEQ_GT }, { { NULL, 0u }, FLINT_INEQ_GT } };
  if ((rc = dm_add_minpoly_and_bracket(e, nf, &ls, 1u, &eqs[1], &iqs[1], &iqs[2])) != DM_OK) { dm_local_sys_free(&ls); return rc; }
  FlintPolySystem sys = { 2u, eqs, 2u, iqs, 3u, max_deg }; FlintSolveResult res;
  rc = flint_solve_system(&sys, &res); dm_local_sys_free(&ls);
  if (rc != DM_OK) return rc;
  if (res.n_roots != 1u) { flint_solve_result_free(&res); return DM_CAP; }
  rc = dm_field_clone(&res.roots[0].field, field_out);
  size_t rdeg = res.roots[0].field.deg;
  if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(out_env, res.roots[0].coords, rdeg, w_in_new_out);
  if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(out_env, res.roots[0].coords + rdeg, rdeg, z_in_new_out);
  flint_solve_result_free(&res);
  if (rc != DM_OK) fs_nf_field_clear(field_out);
  return rc;
}

typedef struct { DmBranch *items; size_t len; size_t cap; } DmBranchList;

static void dm_branch_list_free(DmBranchList *bl) {
  if (!bl) return;
  for (size_t i = 0; i < bl->len; i++) dm_branch_free(&bl->items[i]);
  free(bl->items);
  bl->items = NULL; bl->len = 0u; bl->cap = 0u;
}

static int dm_branch_list_push(DmBranchList *bl, const DmBranch *b) {
  if (bl->len == bl->cap) {
    size_t ncap = (bl->cap == 0u) ? 8u : bl->cap * 2u;
    DmBranch *ng = (DmBranch *)realloc(bl->items, ncap * sizeof(DmBranch));
    if (!ng) return DM_OOM;
    bl->items = ng; bl->cap = ncap;
  }
  bl->items[bl->len++] = *b;
  return DM_OK;
}

static int dm_try_quad_block_over_k(FsEnv *e, const DmBranch *br,
                                    const uint32_t *bvars, size_t r,
                                    const DmPoly *all_eqs, const size_t *beq_idxs, size_t n_beqs,
                                    const DmIneq *ineqs, const size_t *biq_idxs, size_t n_biqs,
                                    size_t max_deg, DmBranchList *next_branches,
                                    size_t *n_joins_io, int *handled_out) {
  *handled_out = 0;
  if (r < 1u || r > 3u || n_beqs < r) return DM_OK;
  int32_t v2l[BREP_DM_MAX_VARS];
  for (size_t v = 0; v < br->nvars; v++) v2l[v] = -1;
  for (size_t j = 0; j < r; j++) v2l[bvars[j]] = (int32_t)j;

  for (size_t i = 0; i < n_beqs; i++) {
    const DmPoly *p = &all_eqs[beq_idxs[i]];
    for (size_t ti = 0; ti < p->len; ti++) {
      uint64_t ldeg = 0ULL;
      for (size_t k = 0; k < p->terms[ti].n_exps; k++) {
        if (v2l[p->terms[ti].exps[k].var] >= 0) {
          uint64_t ex = (uint64_t)p->terms[ti].exps[k].exp;
          if (ex > 2ULL || ldeg > 2ULL - ex) return DM_OK;
          ldeg += ex;
        }
      }
      if (ldeg > 2ULL) return DM_OK;
    }
  }

  FsNf nf; fmpq_poly_t mod_q;
  int rc = fs_nf_parse_field(e, &br->field, 0, &nf);
  if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != DM_OK) return rc;

  fmpq_poly_t *h_coords = NULL;
  rc = dm_load_branch_coords(e, br, &h_coords);
  if (rc != DM_OK) return rc;

  typedef struct { fmpq_poly_t q[3][3], l[3], c; int is_quad; } KQuadEq;
  typedef struct { fmpq_poly_t a[3], c; } KLinRow;
  KQuadEq *keqs = (KQuadEq *)calloc(n_beqs, sizeof(KQuadEq));
  KLinRow *lrows = (KLinRow *)calloc(n_beqs, sizeof(KLinRow));
  if (!keqs || !lrows) { free(lrows); free(keqs); free(h_coords); return DM_OOM; }

  FlintNfField cand_field = {0}, active_field = {0};
  int cand_has_field = 0, have_ext_env = 0, stays_in_k = 0;
  FsEnv ext_env;
  fmpq_poly_t cand_z_in_new = {0}; cand_z_in_new.den = BI_ONE;
  fmpq_poly_t cand_u[2][3]; memset(cand_u, 0, sizeof(cand_u));
  size_t n_cands = 0u, n_lrows = 0u, quad_piv = n_beqs;

  for (size_t ei = 0; ei < n_beqs; ei++) {
    keqs[ei].c.den = BI_ONE;
    for (size_t a = 0; a < 3u; a++) {
      keqs[ei].l[a].den = BI_ONE;
      for (size_t b = 0; b < 3u; b++) keqs[ei].q[a][b].den = BI_ONE;
    }
    const DmPoly *p = &all_eqs[beq_idxs[ei]];
    for (size_t ti = 0; ti < p->len; ti++) {
      const DmTerm *tm = &p->terms[ti];
      fmpq_poly_t kc;
      rc = dm_const_poly(e, &kc, tm->coeff.num, tm->coeff.den, &mod_q);
      if (rc != DM_OK) goto quad_fail;
      int lv_list[2] = { -1, -1 }; size_t n_lv = 0u;
      for (size_t k = 0; k < tm->n_exps && kc.length > 0ULL; k++) {
        int32_t lv = v2l[tm->exps[k].var];
        if (lv >= 0) {
          for (uint32_t rep = 0; rep < tm->exps[k].exp; rep++) {
            if (n_lv >= 2u) { rc = DM_INP; goto quad_fail; }
            lv_list[n_lv++] = lv;
          }
        } else {
          fmpq_poly_t pw;
          rc = dm_fmpq_poly_powmod(e, &pw, &h_coords[tm->exps[k].var], tm->exps[k].exp, &mod_q);
          if (rc == DM_OK) rc = dm_nf_mul(e, &kc, &pw, &mod_q, &kc);
          if (rc != DM_OK) goto quad_fail;
        }
      }
      if (kc.length == 0ULL) continue;
      if (n_lv == 0u) rc = dm_nf_add(e, &keqs[ei].c, &kc, &mod_q, &keqs[ei].c);
      else if (n_lv == 1u) rc = dm_nf_add(e, &keqs[ei].l[lv_list[0]], &kc, &mod_q, &keqs[ei].l[lv_list[0]]);
      else {
        int a = lv_list[0], b = lv_list[1]; if (a > b) { int t = a; a = b; b = t; }
        rc = dm_nf_add(e, &keqs[ei].q[a][b], &kc, &mod_q, &keqs[ei].q[a][b]);
      }
      if (rc != DM_OK) goto quad_fail;
    }
    int has_q = 0;
    for (size_t a = 0; a < r; a++) {
      for (size_t b = a; b < r; b++) {
        int sgn = 0;
        rc = fs_nf_eval_sign_poly(e, &nf, &keqs[ei].q[a][b], &sgn);
        if (rc != DM_OK) goto quad_fail;
        if (sgn != 0) has_q = 1; else fmpq_poly_zero(&keqs[ei].q[a][b]);
      }
    }
    keqs[ei].is_quad = has_q;
    if (has_q && quad_piv == n_beqs) quad_piv = ei;
  }
  rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != DM_OK) goto quad_fail;

  size_t pa = 0u, pb = 0u;
  fmpq_poly_t piv_q_inv = {0}; piv_q_inv.den = BI_ONE;
  if (quad_piv < n_beqs) {
    int fq = 0;
    for (size_t a = 0; a < r && !fq; a++) {
      for (size_t b = a; b < r && !fq; b++) {
        if (keqs[quad_piv].q[a][b].length > 0ULL) { pa = a; pb = b; fq = 1; }
      }
    }
    rc = dm_nf_inv_poly(e, &nf, &mod_q, &keqs[quad_piv].q[pa][pb], &piv_q_inv);
    if (rc != DM_OK) goto quad_fail;
  }

  for (size_t ei = 0; ei < n_beqs; ei++) {
    if (!keqs[ei].is_quad) {
      for (size_t j = 0; j < r; j++) lrows[n_lrows].a[j] = keqs[ei].l[j];
      lrows[n_lrows++].c = keqs[ei].c;
    } else if (ei != quad_piv) {
      fmpq_poly_t lam;
      rc = dm_nf_mul(e, &keqs[ei].q[pa][pb], &piv_q_inv, &mod_q, &lam);
      if (rc != DM_OK) goto quad_fail;
      int prop = 1;
      for (size_t a = 0; a < r && prop; a++) {
        for (size_t b = a; b < r && prop; b++) {
          fmpq_poly_t diff = keqs[ei].q[a][b]; int sgn = 0;
          rc = dm_nf_madd(e, &diff, &lam, &keqs[quad_piv].q[a][b], &mod_q, 1);
          if (rc == DM_OK) rc = fs_nf_eval_sign_poly(e, &nf, &diff, &sgn);
          if (rc != DM_OK) goto quad_fail;
          if (sgn != 0) prop = 0;
        }
      }
      if (!prop) continue;
      for (size_t j = 0; j < r; j++) {
        lrows[n_lrows].a[j] = keqs[ei].l[j];
        rc = dm_nf_madd(e, &lrows[n_lrows].a[j], &lam, &keqs[quad_piv].l[j], &mod_q, 1);
        if (rc != DM_OK) goto quad_fail;
      }
      lrows[n_lrows].c = keqs[ei].c;
      rc = dm_nf_madd(e, &lrows[n_lrows].c, &lam, &keqs[quad_piv].c, &mod_q, 1);
      if (rc != DM_OK) goto quad_fail;
      n_lrows++;
    }
  }
  rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != DM_OK) goto quad_fail;

  int piv_row_for_col[3] = { -1, -1, -1 };
  size_t rank = 0u;
  for (size_t col = 0; col < r && rank < n_lrows; col++) {
    size_t pr = n_lrows;
    for (size_t row = rank; row < n_lrows; row++) {
      int sgn = 0;
      rc = fs_nf_eval_sign_poly(e, &nf, &lrows[row].a[col], &sgn);
      if (rc != DM_OK) goto quad_fail;
      if (sgn != 0) { pr = row; break; }
      fmpq_poly_zero(&lrows[row].a[col]);
    }
    if (pr == n_lrows) continue;
    if (pr != rank) { KLinRow tmp = lrows[rank]; lrows[rank] = lrows[pr]; lrows[pr] = tmp; }
    fmpq_poly_t inv_p;
    rc = dm_nf_inv_poly(e, &nf, &mod_q, &lrows[rank].a[col], &inv_p);
    if (rc != DM_OK) goto quad_fail;
    for (size_t j = 0; j < r; j++) {
      rc = dm_nf_mul(e, &lrows[rank].a[j], &inv_p, &mod_q, &lrows[rank].a[j]);
      if (rc != DM_OK) goto quad_fail;
    }
    rc = dm_nf_mul(e, &lrows[rank].c, &inv_p, &mod_q, &lrows[rank].c);
    if (rc != DM_OK) goto quad_fail;
    for (size_t row = 0; row < n_lrows; row++) {
      if (row == rank || lrows[row].a[col].length == 0ULL) continue;
      fmpq_poly_t fac = lrows[row].a[col];
      for (size_t j = 0; j < r; j++) {
        rc = dm_nf_madd(e, &lrows[row].a[j], &fac, &lrows[rank].a[j], &mod_q, 1);
        if (rc != DM_OK) goto quad_fail;
      }
      rc = dm_nf_madd(e, &lrows[row].c, &fac, &lrows[rank].c, &mod_q, 1);
      if (rc != DM_OK) goto quad_fail;
    }
    piv_row_for_col[col] = (int)rank++;
  }
  for (size_t row = rank; row < n_lrows; row++) {
    int sgn = 0;
    rc = fs_nf_eval_sign_poly(e, &nf, &lrows[row].c, &sgn);
    if (rc != DM_OK) goto quad_fail;
    if (sgn != 0) { *handled_out = 1; rc = DM_OK; goto quad_fail; }
  }
  if (rank < r - 1u || (rank == r - 1u && quad_piv >= n_beqs)) { rc = DM_OK; goto quad_fail; }

  if (rank == r) {
    stays_in_k = 1; n_cands = 1u;
    for (size_t j = 0; j < r; j++) {
      cand_u[0][j].den = BI_ONE;
      if (fmpq_poly_neg(&e->poly, &cand_u[0][j], &lrows[piv_row_for_col[j]].c) != 1ULL ||
          fmpq_poly_rem(&e->poly, &cand_u[0][j], &cand_u[0][j], &mod_q) != 1ULL) {
        rc = DM_OOM; goto quad_fail;
      }
    }
  } else {
    size_t fc = 0u;
    for (size_t col = 0; col < r; col++) if (piv_row_for_col[col] < 0) { fc = col; break; }
    fmpq_poly_t alpha[3] = {0}, beta[3] = {0};
    for (size_t j = 0; j < r; j++) {
      alpha[j].den = BI_ONE; beta[j].den = BI_ONE;
      if (j == fc) {
        if (fmpq_poly_one(&e->arena, &alpha[j]) != 1ULL) { rc = DM_OOM; goto quad_fail; }
      } else {
        int pr = piv_row_for_col[j];
        if (fmpq_poly_neg(&e->poly, &alpha[j], &lrows[pr].a[fc]) != 1ULL ||
            fmpq_poly_rem(&e->poly, &alpha[j], &alpha[j], &mod_q) != 1ULL ||
            fmpq_poly_neg(&e->poly, &beta[j], &lrows[pr].c) != 1ULL ||
            fmpq_poly_rem(&e->poly, &beta[j], &beta[j], &mod_q) != 1ULL) {
          rc = DM_OOM; goto quad_fail;
        }
      }
    }
    fmpq_poly_t A = {0}, B = {0}, C = keqs[quad_piv].c; A.den = BI_ONE; B.den = BI_ONE;
    for (size_t a = 0; a < r; a++) {
      rc = dm_nf_madd(e, &B, &keqs[quad_piv].l[a], &alpha[a], &mod_q, 0);
      if (rc == DM_OK) rc = dm_nf_madd(e, &C, &keqs[quad_piv].l[a], &beta[a], &mod_q, 0);
      if (rc != DM_OK) goto quad_fail;
      for (size_t b = a; b < r; b++) {
        if (keqs[quad_piv].q[a][b].length == 0ULL) continue;
        fmpq_poly_t qa = keqs[quad_piv].q[a][b], aa, ab, ba, bb, s;
        rc = dm_nf_mul(e, &alpha[a], &alpha[b], &mod_q, &aa);
        if (rc == DM_OK) rc = dm_nf_madd(e, &A, &qa, &aa, &mod_q, 0);
        if (rc == DM_OK) rc = dm_nf_mul(e, &alpha[a], &beta[b], &mod_q, &ab);
        if (rc == DM_OK) rc = dm_nf_mul(e, &beta[a], &alpha[b], &mod_q, &ba);
        if (rc == DM_OK) rc = dm_nf_add(e, &ab, &ba, &mod_q, &s);
        if (rc == DM_OK) rc = dm_nf_madd(e, &B, &qa, &s, &mod_q, 0);
        if (rc == DM_OK) rc = dm_nf_mul(e, &beta[a], &beta[b], &mod_q, &bb);
        if (rc == DM_OK) rc = dm_nf_madd(e, &C, &qa, &bb, &mod_q, 0);
        if (rc != DM_OK) goto quad_fail;
      }
    }
    int sgnA = 0;
    rc = fs_nf_eval_sign_poly(e, &nf, &A, &sgnA);
    if (rc != DM_OK) goto quad_fail;
    if (sgnA == 0) {
      int sgnB = 0, sgnC = 0;
      rc = fs_nf_eval_sign_poly(e, &nf, &B, &sgnB);
      if (rc != DM_OK) goto quad_fail;
      if (sgnB == 0) {
        rc = fs_nf_eval_sign_poly(e, &nf, &C, &sgnC);
        if (rc == DM_OK && sgnC != 0) *handled_out = 1;
        goto quad_fail;
      }
      fmpq_poly_t invB, tval;
      rc = dm_nf_inv_poly(e, &nf, &mod_q, &B, &invB);
      if (rc == DM_OK) rc = dm_nf_mul(e, &C, &invB, &mod_q, &tval);
      if (rc == DM_OK && fmpq_poly_neg(&e->poly, &tval, &tval) != 1ULL) rc = DM_OOM;
      if (rc != DM_OK) goto quad_fail;
      stays_in_k = 1; n_cands = 1u;
      rc = dm_eval_u_lin(e, alpha, beta, &tval, r, &mod_q, cand_u[0]);
      if (rc != DM_OK) goto quad_fail;
    } else {
      fmpq_poly_t B2, AC, four, fourAC, delta;
      rc = dm_nf_mul(e, &B, &B, &mod_q, &B2);
      if (rc == DM_OK) rc = dm_nf_mul(e, &A, &C, &mod_q, &AC);
      u64 bi4 = (rc == DM_OK) ? bi_from_i64(&e->pool, 4) : BI_ZERO;
      if (rc == DM_OK && bi4 == BI_OOM) rc = DM_OOM;
      if (rc == DM_OK) rc = dm_const_poly(e, &four, bi4, BI_ONE, NULL);
      if (rc == DM_OK) rc = dm_nf_mul(e, &four, &AC, &mod_q, &fourAC);
      if (rc == DM_OK) rc = dm_nf_sub(e, &B2, &fourAC, &mod_q, &delta);
      int sgnD = 0;
      if (rc == DM_OK) rc = fs_nf_eval_sign_poly(e, &nf, &delta, &sgnD);
      if (rc != DM_OK) goto quad_fail;
      if (sgnD < 0) { *handled_out = 1; rc = DM_OK; goto quad_fail; }

      fmpq_poly_t two, twoA, inv2A;
      u64 bi2 = bi_from_i64(&e->pool, 2);
      if (bi2 == BI_OOM) { rc = DM_OOM; goto quad_fail; }
      rc = dm_const_poly(e, &two, bi2, BI_ONE, NULL);
      if (rc == DM_OK) rc = dm_nf_mul(e, &two, &A, &mod_q, &twoA);
      if (rc == DM_OK) rc = dm_nf_inv_poly(e, &nf, &mod_q, &twoA, &inv2A);
      if (rc != DM_OK) goto quad_fail;

      if (sgnD == 0) {
        fmpq_poly_t tval;
        rc = dm_nf_mul(e, &B, &inv2A, &mod_q, &tval);
        if (rc == DM_OK && fmpq_poly_neg(&e->poly, &tval, &tval) != 1ULL) rc = DM_OOM;
        if (rc != DM_OK) goto quad_fail;
        stays_in_k = 1; n_cands = 1u;
        rc = dm_eval_u_lin(e, alpha, beta, &tval, r, &mod_q, cand_u[0]);
        if (rc != DM_OK) goto quad_fail;
      } else {
        if (!fs_env_init(&ext_env, 2u * 1024u * 1024u, 16u * 1024u * 1024u, 4u * 1024u * 1024u)) {
          rc = DM_OOM; goto quad_fail;
        }
        have_ext_env = 1;
        fmpq_poly_t w_new = {0};
        rc = dm_solve_sqrt_over_k(e, &nf, &delta, max_deg, &cand_field, &cand_z_in_new, &w_new, n_joins_io, &ext_env);
        if (rc != DM_OK) goto quad_fail;
        cand_has_field = 1;

        FsNf new_nf; fmpq_poly_t new_mod_q, negB_2A;
        rc = fs_nf_parse_field(&ext_env, &cand_field, 0, &new_nf);
        if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(&ext_env, &new_nf.minpoly, &new_mod_q);
        if (rc == DM_OK) rc = dm_nf_mul(e, &B, &inv2A, &mod_q, &negB_2A);
        if (rc == DM_OK && fmpq_poly_neg(&e->poly, &negB_2A, &negB_2A) != 1ULL) rc = DM_OOM;

        size_t kdeg = (size_t)(nf.minpoly.length - 1ULL);
        fmpq_poly_t e_negB_2A = {0}, e_inv2A = {0}, e_alpha[3] = {0}, e_beta[3] = {0};
        if (rc == DM_OK) rc = dm_lift_k_poly(e, &ext_env, &negB_2A, kdeg, &cand_z_in_new, &new_mod_q, &e_negB_2A);
        if (rc == DM_OK) rc = dm_lift_k_poly(e, &ext_env, &inv2A, kdeg, &cand_z_in_new, &new_mod_q, &e_inv2A);
        for (size_t j = 0; j < r && rc == DM_OK; j++) {
          rc = dm_lift_k_poly(e, &ext_env, &alpha[j], kdeg, &cand_z_in_new, &new_mod_q, &e_alpha[j]);
          if (rc == DM_OK) rc = dm_lift_k_poly(e, &ext_env, &beta[j], kdeg, &cand_z_in_new, &new_mod_q, &e_beta[j]);
        }

        fmpq_poly_t w_over_2A, t_pos, t_neg;
        if (rc == DM_OK) rc = dm_nf_mul(&ext_env, &w_new, &e_inv2A, &new_mod_q, &w_over_2A);
        if (rc == DM_OK) rc = dm_nf_add(&ext_env, &e_negB_2A, &w_over_2A, &new_mod_q, &t_pos);
        if (rc == DM_OK) rc = dm_nf_sub(&ext_env, &e_negB_2A, &w_over_2A, &new_mod_q, &t_neg);
        if (rc != DM_OK) goto quad_fail;
        n_cands = 2u;
        rc = dm_eval_u_lin(&ext_env, e_alpha, e_beta, &t_pos, r, &new_mod_q, cand_u[0]);
        if (rc == DM_OK) rc = dm_eval_u_lin(&ext_env, e_alpha, e_beta, &t_neg, r, &new_mod_q, cand_u[1]);
        if (rc != DM_OK) goto quad_fail;
      }
    }
  }

  FsEnv *ev_env = stays_in_k ? e : &ext_env;
  rc = stays_in_k ? fs_nf_export_field(e, &nf, &active_field) : dm_field_clone(&cand_field, &active_field);
  if (rc != DM_OK) goto quad_fail;

  for (size_t ci = 0; ci < n_cands; ci++) {
    FsNf cnf; fmpq_poly_t cmod_q;
    rc = fs_nf_parse_field(ev_env, &active_field, 0, &cnf);
    if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(ev_env, &cnf.minpoly, &cmod_q);
    if (rc != DM_OK) goto quad_fail;

    fmpq_poly_t *full_h = (fmpq_poly_t *)calloc(br->nvars, sizeof(fmpq_poly_t));
    if (!full_h) { rc = DM_OOM; goto quad_fail; }
    for (size_t v = 0; v < br->nvars; v++) {
      full_h[v].den = BI_ONE;
      if (br->solved[v]) {
        if (stays_in_k) {
          if (fmpq_poly_rem(&ev_env->poly, &full_h[v], &h_coords[v], &cmod_q) != 1ULL) {
            free(full_h); rc = DM_OOM; goto quad_fail;
          }
        } else {
          fmpq_poly_t old_p;
          rc = fs_fmpq_poly_from_flint_arr(ev_env, br->coords + v * br->field.deg, br->field.deg, &old_p);
          if (rc == DM_OK) rc = dm_fmpq_poly_compose_mod(ev_env, &old_p, &cand_z_in_new, &cmod_q, &full_h[v]);
          if (rc != DM_OK) { free(full_h); goto quad_fail; }
        }
      }
    }
    for (size_t j = 0; j < r; j++) full_h[bvars[j]] = cand_u[ci][j];

    int ok_all = 1;
    for (size_t ei = 0; ei < n_beqs && ok_all; ei++) {
      fmpq_poly_t ev_p; int sgn = 0;
      rc = dm_eval_dmpoly_env(e, ev_env, &all_eqs[beq_idxs[ei]], full_h, &cmod_q, &ev_p);
      if (rc == DM_OK) rc = fs_nf_eval_sign_poly(ev_env, &cnf, &ev_p, &sgn);
      if (rc != DM_OK) { free(full_h); goto quad_fail; }
      if (sgn != 0) ok_all = 0;
    }
    for (size_t ii = 0; ii < n_biqs && ok_all; ii++) {
      const DmIneq *iq = &ineqs[biq_idxs[ii]];
      fmpq_poly_t ev_p; int sgn = 0;
      rc = dm_eval_dmpoly_env(e, ev_env, &iq->poly, full_h, &cmod_q, &ev_p);
      if (rc == DM_OK) rc = fs_nf_eval_sign_poly(ev_env, &cnf, &ev_p, &sgn);
      if (rc != DM_OK) { free(full_h); goto quad_fail; }
      if (!dm_ineq_ok(iq->kind, sgn)) ok_all = 0;
    }
    if (ok_all) {
      FlintNfField nf_ex = {0};
      rc = fs_nf_export_field(ev_env, &cnf, &nf_ex);
      if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(ev_env, &cnf.minpoly, &cmod_q);
      DmBranch nb = {0};
      if (rc == DM_OK) rc = dm_branch_alloc(&nb, br, &nf_ex, bvars, r);
      fs_nf_field_clear(&nf_ex);
      if (rc != DM_OK) { free(full_h); goto quad_fail; }
      size_t ndeg = nb.field.deg;
      for (size_t v = 0; v < nb.nvars && rc == DM_OK; v++) {
        if (!nb.solved[v]) continue;
        fmpq_poly_t rp = {0}; rp.den = BI_ONE;
        if (fmpq_poly_rem(&ev_env->poly, &rp, &full_h[v], &cmod_q) != 1ULL) rc = DM_OOM;
        else rc = dm_export_poly_to_flint(ev_env, &rp, ndeg, nb.coords + v * ndeg);
      }
      if (rc == DM_OK) rc = dm_branch_list_push(next_branches, &nb);
      if (rc != DM_OK) { dm_branch_free(&nb); free(full_h); goto quad_fail; }
    }
    free(full_h);
  }
  *handled_out = 1;
  rc = DM_OK;

quad_fail:
  fs_nf_field_clear(&active_field);
  if (cand_has_field) fs_nf_field_clear(&cand_field);
  if (have_ext_env) fs_env_free(&ext_env);
  free(lrows); free(keqs); free(h_coords);
  return rc;
}

/* ================================
 * 8. Staged Block Solver Over One Branch
 * ================================ */

static int dm_subst_rat_to_local(FsEnv *e, const DmBranch *br, const uint8_t *ref_mask,
                                 const int32_t *v2l, DmLocalSys *ls,
                                 const DmPoly *src, FlintSolvePoly *dst) {
  DmPoly cur;
  int rc = dm_poly_copy(&cur, src);
  for (uint32_t v = 0; v < (uint32_t)br->nvars && rc == DM_OK; v++) {
    if (!ref_mask[v] || dm_poly_deg_in(&cur, v) == 0u) continue;
    BigRat val;
    rc = fs_br_from_flint(&e->pool, &br->coords[(size_t)v * br->field.deg], &val);
    if (rc != DM_OK) break;
    DmPoly cpoly, subp;
    dm_poly_init(&cpoly);
    rc = dm_poly_add_term(e, &cpoly, &val, NULL, 0u);
    if (rc == DM_OK) rc = dm_poly_subst(e, &cur, v, &cpoly, &subp);
    dm_poly_free(&cpoly);
    if (rc == DM_OK) { dm_poly_free(&cur); cur = subp; }
  }
  if (rc == DM_OK) rc = dm_poly_to_flint_solve(&e->pool, ls, &cur, v2l, dst);
  dm_poly_free(&cur);
  return rc;
}

static int dm_solve_block_on_branch(FsEnv *e, const DmBranch *br,
                                    const uint32_t *bvars, size_t r,
                                    const DmPoly *all_eqs, const size_t *beq_idxs, size_t n_beqs,
                                    const DmIneq *ineqs, const size_t *biq_idxs, size_t n_biqs,
                                    size_t max_deg, DmBranchList *next_branches, size_t *n_joins_io) {
  uint8_t ref_mask[BREP_DM_MAX_VARS];
  memset(ref_mask, 0, br->nvars);
  for (size_t i = 0; i < n_beqs; i++) dm_poly_mark_vars(&all_eqs[beq_idxs[i]], ref_mask);
  for (size_t i = 0; i < n_biqs; i++) dm_poly_mark_vars(&ineqs[biq_idxs[i]].poly, ref_mask);
  for (size_t j = 0; j < r; j++) ref_mask[bvars[j]] = 0u;

  int has_nonrat = 0;
  for (uint32_t v = 0; v < (uint32_t)br->nvars; v++) {
    if (ref_mask[v] && !dm_branch_var_is_rat(br, v)) { has_nonrat = 1; break; }
  }

  int32_t v2l[BREP_DM_MAX_VARS];
  for (size_t v = 0; v < br->nvars; v++) v2l[v] = -1;
  for (size_t j = 0; j < r; j++) v2l[bvars[j]] = (int32_t)j;

  if (!has_nonrat) {
    if (r > FLINT_SOLVE_MAX_VARS) return DM_CAP;
    DmLocalSys ls = {0};
    ls.eqs = (FlintSolvePoly *)calloc(n_beqs + 1u, sizeof(FlintSolvePoly));
    ls.ineqs = (FlintSolveIneq *)calloc(n_biqs + 1u, sizeof(FlintSolveIneq));
    if (!ls.eqs || !ls.ineqs) { dm_local_sys_free(&ls); return DM_OOM; }
    int rc = DM_OK;
    for (size_t i = 0; i < n_beqs && rc == DM_OK; i++) {
      rc = dm_subst_rat_to_local(e, br, ref_mask, v2l, &ls, &all_eqs[beq_idxs[i]], &ls.eqs[i]);
    }
    for (size_t i = 0; i < n_biqs && rc == DM_OK; i++) {
      rc = dm_subst_rat_to_local(e, br, ref_mask, v2l, &ls, &ineqs[biq_idxs[i]].poly, &ls.ineqs[i].poly);
      ls.ineqs[i].kind = ineqs[biq_idxs[i]].kind;
    }
    if (rc != DM_OK) { dm_local_sys_free(&ls); return rc; }
    ls.sys.nvars = (uint32_t)r; ls.sys.eqs = ls.eqs; ls.sys.n_eqs = n_beqs;
    ls.sys.ineqs = (n_biqs > 0u) ? ls.ineqs : NULL; ls.sys.n_ineqs = n_biqs; ls.sys.max_deg = max_deg;

    FlintSolveResult lres;
    rc = flint_solve_system(&ls.sys, &lres);
    dm_local_sys_free(&ls);
    if (rc != DM_OK) return rc;

    for (size_t ri = 0; ri < lres.n_roots; ri++) {
      const FlintSolveRoot *lr = &lres.roots[ri];
      DmBranch nb = {0};
      if (br->field.deg == 1u || lr->field.deg == 1u) {
        const FlintNfField *nf_use = (br->field.deg == 1u) ? &lr->field : &br->field;
        rc = dm_branch_alloc(&nb, br, nf_use, bvars, r);
        size_t ndeg = nb.field.deg;
        for (size_t v = 0; v < nb.nvars && rc == DM_OK; v++) {
          if (br->solved[v]) {
            rc = dm_branch_copy_var(nb.coords + v * ndeg, br->coords + v * br->field.deg, br->field.deg);
          }
        }
        for (size_t j = 0; j < r && rc == DM_OK; j++) {
          for (size_t d = 0; d < ndeg; d++) {
            fs_bigrat_clear(&nb.coords[(size_t)bvars[j] * ndeg + d]);
            nb.coords[(size_t)bvars[j] * ndeg + d] = dm_mk_i64_rat(0, 1);
          }
          rc = dm_branch_copy_var(nb.coords + (size_t)bvars[j] * ndeg,
                                  lr->coords + j * lr->field.deg, lr->field.deg);
        }
      } else {
        FlintNfJoinOut jout;
        rc = flint_nf_join_primitive(&br->field, &lr->field, &jout);
        if (rc != DM_OK) { flint_solve_result_free(&lres); return rc; }
        (*n_joins_io)++;
        if (jout.joined.deg > max_deg) {
          flint_nf_join_free(&jout); flint_solve_result_free(&lres); return DM_DEG;
        }
        rc = dm_branch_alloc(&nb, br, &jout.joined, bvars, r);
        size_t ndeg = nb.field.deg;
        u64 saved_top = e->arena.top;
        FsNf jnf; fmpq_poly_t jmod, a_emb, b_emb;
        if (rc == DM_OK) rc = fs_nf_parse_field(e, &jout.joined, 0, &jnf);
        if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(e, &jnf.minpoly, &jmod);
        if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(e, jout.a_in_joined, ndeg, &a_emb);
        if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(e, jout.b_in_joined, ndeg, &b_emb);
        for (size_t v = 0; v < nb.nvars && rc == DM_OK; v++) {
          if (!br->solved[v]) continue;
          fmpq_poly_t op, cp;
          rc = fs_fmpq_poly_from_flint_arr(e, br->coords + v * br->field.deg, br->field.deg, &op);
          if (rc == DM_OK) rc = dm_fmpq_poly_compose_mod(e, &op, &a_emb, &jmod, &cp);
          if (rc == DM_OK) rc = dm_export_poly_to_flint(e, &cp, ndeg, nb.coords + v * ndeg);
        }
        for (size_t j = 0; j < r && rc == DM_OK; j++) {
          fmpq_poly_t lp, cp;
          rc = fs_fmpq_poly_from_flint_arr(e, lr->coords + j * lr->field.deg, lr->field.deg, &lp);
          if (rc == DM_OK) rc = dm_fmpq_poly_compose_mod(e, &lp, &b_emb, &jmod, &cp);
          if (rc == DM_OK) {
            for (size_t d = 0; d < ndeg; d++) fs_bigrat_clear(&nb.coords[(size_t)bvars[j] * ndeg + d]);
            rc = dm_export_poly_to_flint(e, &cp, ndeg, nb.coords + (size_t)bvars[j] * ndeg);
          }
        }
        e->arena.top = saved_top;
        flint_nf_join_free(&jout);
      }
      if (rc == DM_OK) rc = dm_branch_list_push(next_branches, &nb);
      if (rc != DM_OK) { dm_branch_free(&nb); flint_solve_result_free(&lres); return rc; }
    }
    flint_solve_result_free(&lres);
    return DM_OK;
  }

  {
    int handled = 0;
    u64 saved_top = e->arena.top;
    int rc = dm_try_quad_block_over_k(e, br, bvars, r, all_eqs, beq_idxs, n_beqs,
                                      ineqs, biq_idxs, n_biqs, max_deg,
                                      next_branches, n_joins_io, &handled);
    e->arena.top = saved_top;
    if (rc != DM_OK || handled) return rc;
  }

  if (r + 1u > FLINT_SOLVE_MAX_VARS) return DM_CAP;
  uint32_t z_var = (uint32_t)r;
  u64 saved_top = e->arena.top;
  FsNf nf; fmpq_poly_t mod_q;
  int rc = fs_nf_parse_field(e, &br->field, 0, &nf);
  if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != DM_OK) { e->arena.top = saved_top; return rc; }

  fmpq_poly_t *h_coords = NULL;
  rc = dm_load_branch_coords(e, br, &h_coords);
  if (rc != DM_OK) { e->arena.top = saved_top; return rc; }

  DmLocalSys ls = {0};
  ls.eqs = (FlintSolvePoly *)calloc(n_beqs + 1u, sizeof(FlintSolvePoly));
  ls.ineqs = (FlintSolveIneq *)calloc(n_biqs + 2u, sizeof(FlintSolveIneq));
  if (!ls.eqs || !ls.ineqs) { dm_local_sys_free(&ls); free(h_coords); e->arena.top = saved_top; return DM_OOM; }
  for (size_t i = 0; i < n_beqs && rc == DM_OK; i++) {
    rc = dm_poly_to_flint_over_k(e, &ls, &all_eqs[beq_idxs[i]], v2l, z_var, h_coords, &mod_q, &ls.eqs[i]);
  }
  for (size_t i = 0; i < n_biqs && rc == DM_OK; i++) {
    rc = dm_poly_to_flint_over_k(e, &ls, &ineqs[biq_idxs[i]].poly, v2l, z_var, h_coords, &mod_q, &ls.ineqs[i].poly);
    ls.ineqs[i].kind = ineqs[biq_idxs[i]].kind;
  }
  if (rc == DM_OK) {
    rc = dm_add_minpoly_and_bracket(e, &nf, &ls, z_var, &ls.eqs[n_beqs], &ls.ineqs[n_biqs], &ls.ineqs[n_biqs + 1u]);
  }
  if (rc != DM_OK) { dm_local_sys_free(&ls); free(h_coords); e->arena.top = saved_top; return rc; }

  ls.sys.nvars = (uint32_t)(r + 1u); ls.sys.eqs = ls.eqs; ls.sys.n_eqs = n_beqs + 1u;
  ls.sys.ineqs = ls.ineqs; ls.sys.n_ineqs = n_biqs + 2u; ls.sys.max_deg = max_deg;
  FlintSolveResult lres;
  rc = flint_solve_system(&ls.sys, &lres);
  dm_local_sys_free(&ls);
  if (rc != DM_OK) { free(h_coords); e->arena.top = saved_top; return rc; }

  for (size_t ri = 0; ri < lres.n_roots; ri++) {
    const FlintSolveRoot *lr = &lres.roots[ri];
    DmBranch nb = {0};
    rc = dm_branch_alloc(&nb, br, &lr->field, bvars, r);
    if (rc != DM_OK) { flint_solve_result_free(&lres); free(h_coords); e->arena.top = saved_top; return rc; }
    size_t ndeg = nb.field.deg;
    FsNf nnf; fmpq_poly_t nmod, hz; u64 rt_top = e->arena.top;
    rc = fs_nf_parse_field(e, &lr->field, 0, &nnf);
    if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(e, &nnf.minpoly, &nmod);
    if (rc == DM_OK) rc = fs_fmpq_poly_from_flint_arr(e, lr->coords + (size_t)z_var * ndeg, ndeg, &hz);
    for (size_t v = 0; v < nb.nvars && rc == DM_OK; v++) {
      if (!br->solved[v]) continue;
      fmpq_poly_t cp;
      rc = dm_fmpq_poly_compose_mod(e, &h_coords[v], &hz, &nmod, &cp);
      if (rc == DM_OK) rc = dm_export_poly_to_flint(e, &cp, ndeg, nb.coords + v * ndeg);
    }
    for (size_t j = 0; j < r && rc == DM_OK; j++) {
      rc = dm_branch_copy_var(nb.coords + (size_t)bvars[j] * ndeg, lr->coords + j * ndeg, ndeg);
    }
    e->arena.top = rt_top;
    if (rc == DM_OK) rc = dm_branch_list_push(next_branches, &nb);
    if (rc != DM_OK) { dm_branch_free(&nb); flint_solve_result_free(&lres); free(h_coords); e->arena.top = saved_top; return rc; }
  }
  flint_solve_result_free(&lres);
  free(h_coords);
  e->arena.top = saved_top;
  return DM_OK;
}

/* ================================
 * 9. Public Entrypoint: `brep_dm_solve_system`
 * ================================ */

static int dm_poly_covered(const DmPoly *p, uint32_t nvars, const uint8_t *solved) {
  uint8_t vm[BREP_DM_MAX_VARS]; memset(vm, 0, (size_t)nvars);
  dm_poly_mark_vars(p, vm);
  for (uint32_t v = 0; v < nvars; v++) if (vm[v] && !solved[v]) return 0;
  return 1;
}

static int dm_solve_impl(FsEnv *e, const BrepSparsePolySystem *sys,
                         FlintSolveResult *out, BrepDmStats *stats) {
  uint32_t nvars = sys->nvars;
  size_t eff_max_deg = (sys->max_deg == 0u) ? (size_t)FLINT_SOLVE_MAX_DEG : sys->max_deg;
  if (eff_max_deg > FLINT_SOLVE_MAX_DEG) return DM_INP;
  if (sys->n_eqs == 0u) { out->is_zero_dim = 0; return DM_POS; }
  for (size_t i = 0; i < sys->n_ineqs; i++) {
    if (sys->ineqs[i].kind != FLINT_INEQ_GT &&
        sys->ineqs[i].kind != FLINT_INEQ_GE &&
        sys->ineqs[i].kind != FLINT_INEQ_NE) return DM_INP;
  }

  DmPoly *eqs = (DmPoly *)calloc(sys->n_eqs, sizeof(DmPoly));
  DmIneq *ineqs = (sys->n_ineqs > 0u) ? (DmIneq *)calloc(sys->n_ineqs, sizeof(DmIneq)) : NULL;
  if (!eqs || (sys->n_ineqs > 0u && !ineqs)) { free(eqs); free(ineqs); return DM_OOM; }
  size_t n_eqs = sys->n_eqs, n_ineqs = sys->n_ineqs;
  int rc = DM_OK;
  for (size_t i = 0; i < n_eqs && rc == DM_OK; i++) rc = dm_poly_from_sparse(e, &sys->eqs[i], nvars, &eqs[i]);
  for (size_t i = 0; i < n_ineqs && rc == DM_OK; i++) {
    rc = dm_poly_from_sparse(e, &sys->ineqs[i].poly, nvars, &ineqs[i].poly);
    ineqs[i].kind = sys->ineqs[i].kind;
  }
  if (rc != DM_OK) goto cleanup_parse;

  DmSubst *substs = NULL; size_t n_substs = 0u;
  uint8_t eliminated[BREP_DM_MAX_VARS]; int inconsistent = 0;
  rc = dm_elim_linear(e, nvars, &eqs, &n_eqs, ineqs, n_ineqs, &substs, &n_substs, eliminated, &inconsistent);
  if (rc != DM_OK) goto cleanup_parse;
  stats->n_linear_elim = n_substs;
  if (inconsistent) { out->is_zero_dim = 1; rc = DM_OK; goto cleanup_substs; }

  DmBlock *blocks = NULL; size_t n_blocks = 0u, *unm_eqs = NULL, n_unm = 0u;
  rc = dm_decompose_scc(nvars, eliminated, eqs, n_eqs, &blocks, &n_blocks, &unm_eqs, &n_unm);
  if (rc != DM_OK) goto cleanup_substs;
  stats->n_scc_blocks = n_blocks;
  for (size_t b = 0; b < n_blocks; b++) {
    if (blocks[b].n_vars > stats->max_block_vars) stats->max_block_vars = blocks[b].n_vars;
    if (blocks[b].n_eqs > stats->max_block_eqs) stats->max_block_eqs = blocks[b].n_eqs;
  }

  uint8_t sched_solved[BREP_DM_MAX_VARS]; memset(sched_solved, 0, (size_t)nvars);
  uint8_t *unm_assigned = (n_unm > 0u) ? (uint8_t *)calloc(n_unm, sizeof(uint8_t)) : NULL;
  if (n_unm > 0u && !unm_assigned) { rc = DM_OOM; goto cleanup_blocks; }

  DmBranchList cur_branches = {0};
  {
    DmBranch init_br;
    rc = dm_branch_init_q(&init_br, nvars);
    if (rc == DM_OK) rc = dm_branch_list_push(&cur_branches, &init_br);
    if (rc != DM_OK) { dm_branch_free(&init_br); goto cleanup_all; }
  }

  for (size_t bi = 0; bi < n_blocks && cur_branches.len > 0u; bi++) {
    for (size_t j = 0; j < blocks[bi].n_vars; j++) sched_solved[blocks[bi].vars[j]] = 1u;
    size_t *beq_idxs = (size_t *)malloc((blocks[bi].n_eqs + n_unm + 1u) * sizeof(size_t));
    size_t *biq_idxs = (size_t *)malloc((n_ineqs + 1u) * sizeof(size_t));
    if (!beq_idxs || !biq_idxs) { free(beq_idxs); free(biq_idxs); rc = DM_OOM; goto cleanup_all; }
    size_t n_beqs = blocks[bi].n_eqs, n_biqs = 0u;
    memcpy(beq_idxs, blocks[bi].eq_idxs, n_beqs * sizeof(size_t));
    for (size_t ui = 0; ui < n_unm; ui++) {
      if (!unm_assigned[ui] && dm_poly_covered(&eqs[unm_eqs[ui]], nvars, sched_solved)) {
        beq_idxs[n_beqs++] = unm_eqs[ui]; unm_assigned[ui] = 1u;
      }
    }
    for (size_t ii = 0; ii < n_ineqs; ii++) {
      if (!ineqs[ii].checked && dm_poly_covered(&ineqs[ii].poly, nvars, sched_solved)) {
        biq_idxs[n_biqs++] = ii; ineqs[ii].checked = 1;
      }
    }
    DmBranchList next_branches = {0};
    for (size_t bri = 0; bri < cur_branches.len; bri++) {
      rc = dm_solve_block_on_branch(e, &cur_branches.items[bri], blocks[bi].vars, blocks[bi].n_vars,
                                    eqs, beq_idxs, n_beqs, ineqs, biq_idxs, n_biqs,
                                    eff_max_deg, &next_branches, &stats->n_nf_joins);
      if (rc != DM_OK) { dm_branch_list_free(&next_branches); free(beq_idxs); free(biq_idxs); goto cleanup_all; }
    }
    free(beq_idxs); free(biq_idxs);
    dm_branch_list_free(&cur_branches);
    cur_branches = next_branches;
  }

  out->is_zero_dim = 1;
  out->quotient_dim = (cur_branches.len > 0u) ? cur_branches.len : 1u;
  if (cur_branches.len == 0u) { rc = DM_OK; goto cleanup_all; }

  FlintSolveRoot *out_roots = (FlintSolveRoot *)calloc(cur_branches.len, sizeof(FlintSolveRoot));
  if (!out_roots) { rc = DM_OOM; goto cleanup_all; }
  size_t n_kept = 0u;
  for (size_t bri = 0; bri < cur_branches.len; bri++) {
    DmBranch *br = &cur_branches.items[bri];
    u64 rt_top = e->arena.top;
    FsNf nf; fmpq_poly_t mod_q;
    rc = fs_nf_parse_field(e, &br->field, 0, &nf);
    if (rc == DM_OK) rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
    if (rc != DM_OK) { e->arena.top = rt_top; goto roots_fail; }

    fmpq_poly_t *h_all = NULL;
    rc = dm_load_branch_coords(e, br, &h_all);
    if (rc != DM_OK) { e->arena.top = rt_top; goto roots_fail; }
    for (size_t si = n_substs; si > 0u; si--) {
      rc = dm_eval_dmpoly_env(e, e, &substs[si - 1u].rhs, h_all, &mod_q, &h_all[substs[si - 1u].var]);
      if (rc != DM_OK) { free(h_all); e->arena.top = rt_top; goto roots_fail; }
    }
    int pass_iq = 1;
    for (size_t ii = 0; ii < n_ineqs && pass_iq; ii++) {
      if (ineqs[ii].checked) continue;
      fmpq_poly_t qp; int sgn = 0;
      rc = dm_eval_dmpoly_env(e, e, &ineqs[ii].poly, h_all, &mod_q, &qp);
      if (rc == DM_OK) rc = fs_nf_eval_sign_poly(e, &nf, &qp, &sgn);
      if (rc != DM_OK) { free(h_all); e->arena.top = rt_top; goto roots_fail; }
      if (!dm_ineq_ok(ineqs[ii].kind, sgn)) pass_iq = 0;
    }
    if (!pass_iq) { free(h_all); e->arena.top = rt_top; continue; }

    FlintSolveRoot *dst = &out_roots[n_kept];
    memset(dst, 0, sizeof(*dst));
    rc = fs_nf_ensure_enc(e, &nf, QQBAR_DEFAULT_PREC);
    if (rc == DM_OK) rc = fs_nf_export_field(e, &nf, &dst->field);
    if (rc != DM_OK) { free(h_all); e->arena.top = rt_top; goto roots_fail; }
    size_t rdeg = dst->field.deg;
    dst->nvars = (size_t)nvars;
    dst->coords = (FlintBigRat *)calloc((size_t)nvars * rdeg, sizeof(FlintBigRat));
    dst->approx_vals = (double *)calloc((size_t)nvars, sizeof(double));
    if (!dst->coords || !dst->approx_vals) {
      free(dst->coords); free(dst->approx_vals); fs_nf_field_clear(&dst->field);
      free(h_all); e->arena.top = rt_top; rc = DM_OOM; goto roots_fail;
    }
    rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
    for (uint32_t v = 0; v < nvars && rc == DM_OK; v++) {
      fmpq_poly_t hr = {0}; hr.den = BI_ONE;
      if (fmpq_poly_rem(&e->poly, &hr, &h_all[v], &mod_q) != 1ULL) { rc = DM_OOM; break; }
      rc = dm_export_poly_to_flint(e, &hr, rdeg, dst->coords + (size_t)v * rdeg);
      if (rc == DM_OK) rc = fs_nf_eval_double_poly(e, &nf, &hr, &dst->approx_vals[v]);
    }
    free(h_all); e->arena.top = rt_top;
    if (rc != DM_OK) {
      for (size_t ci = 0; ci < (size_t)nvars * rdeg; ci++) fs_bigrat_clear(&dst->coords[ci]);
      free(dst->coords); free(dst->approx_vals); fs_nf_field_clear(&dst->field);
      goto roots_fail;
    }
    n_kept++;
  }
  if (n_kept == 0u) { free(out_roots); out->roots = NULL; out->n_roots = 0u; }
  else { out->roots = out_roots; out->n_roots = n_kept; }
  rc = DM_OK; goto cleanup_all;

roots_fail:
  { FlintSolveResult tr = {0}; tr.roots = out_roots; tr.n_roots = n_kept; flint_solve_result_free(&tr); }
cleanup_all:
  dm_branch_list_free(&cur_branches);
  free(unm_assigned);
cleanup_blocks:
  dm_blocks_free(blocks, n_blocks);
  free(unm_eqs);
cleanup_substs:
  dm_substs_free(substs, n_substs);
cleanup_parse:
  for (size_t i = 0; i < n_eqs; i++) dm_poly_free(&eqs[i]);
  free(eqs);
  for (size_t i = 0; i < n_ineqs; i++) dm_poly_free(&ineqs[i].poly);
  free(ineqs);
  return rc;
}

int brep_dm_solve_system(const BrepSparsePolySystem *sys, FlintSolveResult *out, BrepDmStats *stats_out) {
  if (!sys || !out) return DM_INP;
  memset(out, 0, sizeof(*out));
  if (stats_out) memset(stats_out, 0, sizeof(*stats_out));
  if (sys->nvars < 1u || sys->nvars > BREP_DM_MAX_VARS || sys->max_deg > FLINT_SOLVE_MAX_DEG ||
      (sys->n_eqs > 0u && !sys->eqs) || (sys->n_ineqs > 0u && !sys->ineqs)) return DM_INP;
  static const size_t kP[2] = { 2u << 20, 16u << 20 }, kA[2] = { 16u << 20, 64u << 20 }, kR[2] = { 4u << 20, 16u << 20 };
  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kP[attempt], kA[attempt], kR[attempt])) return DM_OOM;
    BrepDmStats st = {0};
    int rc = dm_solve_impl(&env, sys, out, &st);
    fs_env_free(&env);
    if (rc == DM_OK) { if (stats_out) *stats_out = st; return DM_OK; }
    flint_solve_result_free(out);
    if (rc != DM_OOM) return rc;
  }
  return DM_OOM;
}
