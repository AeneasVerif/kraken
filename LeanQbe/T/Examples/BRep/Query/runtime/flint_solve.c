/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Public solver & proof-carrying RUR certificate verifier entrypoints for `flint_solve.h`:
 * - flint_solve_system
 * - flint_solve_result_free
 * - flint_solve_check_rur_cert
 */
#include "flint_solve_internal.h"

void flint_solve_result_free(FlintSolveResult *res) {
  if (!res) return;
  if (res->roots) {
    for (size_t r = 0; r < res->n_roots; r++) {
      FlintSolveRoot *rt = &res->roots[r];
      size_t deg = rt->field.deg;
      if (rt->coords) {
        size_t n = rt->nvars * deg;
        for (size_t i = 0; i < n; i++) fs_bigrat_clear(&rt->coords[i]);
        free(rt->coords);
      }
      free(rt->approx_vals);
      fs_nf_field_clear(&rt->field);
    }
    free(res->roots);
  }
  memset(res, 0, sizeof(*res));
}

int flint_solve_system(const FlintPolySystem *sys, FlintSolveResult *out) {
  if (!sys || !out) return FLINT_SOLVE_ERR_INPUT;
  memset(out, 0, sizeof(*out));
  if (sys->nvars < 1u || sys->nvars > FLINT_SOLVE_MAX_VARS) return FLINT_SOLVE_ERR_INPUT;
  if (sys->n_eqs > 0u && !sys->eqs) return FLINT_SOLVE_ERR_INPUT;
  if (sys->n_ineqs > 0u && !sys->ineqs) return FLINT_SOLVE_ERR_INPUT;
  if (sys->max_deg > FLINT_SOLVE_MAX_DEG) return FLINT_SOLVE_ERR_INPUT;

  static const size_t kPools[2] = { 2u * 1024u * 1024u, 16u * 1024u * 1024u };
  static const size_t kArenas[2] = { 16u * 1024u * 1024u, 64u * 1024u * 1024u };
  static const size_t kArbs[2] = { 4u * 1024u * 1024u, 16u * 1024u * 1024u };

  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kPools[attempt], kArenas[attempt], kArbs[attempt])) {
      return FLINT_SOLVE_ERR_OOM;
    }
    int rc = fs_solve_system_impl(&env, sys, out);
    fs_env_free(&env);
    if (rc == FLINT_SOLVE_OK) return FLINT_SOLVE_OK;
    flint_solve_result_free(out);
    if (rc != FLINT_SOLVE_ERR_OOM) return rc;
  }
  return FLINT_SOLVE_ERR_OOM;
}

#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
typedef struct {
  BrepRurTerm   *terms;
  BrepRurVarPow *exps;
} FsRurPolyBuf;

static void fs_rur_poly_buf_free(FsRurPolyBuf *b) {
  if (!b) return;
  free(b->terms);
  free(b->exps);
  b->terms = NULL;
  b->exps = NULL;
}

static int fs_rur_poly_marshal(FsEnv *e, const FlintSolvePoly *src, uint32_t nvars,
                               BrepRurPoly *out, FsRurPolyBuf *buf) {
  memset(out, 0, sizeof(*out));
  memset(buf, 0, sizeof(*buf));
  if (!src) return FLINT_SOLVE_ERR_INPUT;
  if (src->n_terms == 0u) return FLINT_SOLVE_OK;
  if (!src->terms) return FLINT_SOLVE_ERR_INPUT;

  size_t total_exps = 0u;
  for (size_t t = 0; t < src->n_terms; t++) {
    for (uint32_t v = 0; v < nvars; v++) {
      if (src->terms[t].exp[v] != 0u) total_exps++;
    }
  }
  buf->terms = (BrepRurTerm *)calloc(src->n_terms, sizeof(BrepRurTerm));
  if (!buf->terms) return FLINT_SOLVE_ERR_OOM;
  if (total_exps > 0u) {
    buf->exps = (BrepRurVarPow *)calloc(total_exps, sizeof(BrepRurVarPow));
    if (!buf->exps) {
      fs_rur_poly_buf_free(buf);
      return FLINT_SOLVE_ERR_OOM;
    }
  }
  size_t epos = 0u;
  for (size_t t = 0; t < src->n_terms; t++) {
    int rc = fs_br_from_term(&e->pool, &src->terms[t], &buf->terms[t].coeff);
    if (rc != FLINT_SOLVE_OK) {
      fs_rur_poly_buf_free(buf);
      return rc;
    }
    size_t start = epos;
    for (uint32_t v = 0; v < nvars; v++) {
      if (src->terms[t].exp[v] != 0u) {
        buf->exps[epos].var_idx = (u64)v;
        buf->exps[epos].exp = (u64)src->terms[t].exp[v];
        epos++;
      }
    }
    buf->terms[t].n_exps = (u64)(epos - start);
    buf->terms[t].exps = (epos > start) ? (buf->exps + start) : NULL;
  }
  out->terms = buf->terms;
  out->n_terms = (u64)src->n_terms;
  return FLINT_SOLVE_OK;
}

static int fs_check_rur_cert_verified_x64(FsEnv *e, const FlintPolySystem *sys,
                                          FsNf *nf, const fmpq_poly_t *mod_q,
                                          const fmpq_poly_t *h_coords,
                                          uint32_t nvars, size_t deg, int *handled_out) {
  *handled_out = 0;
  for (size_t m = 0; m < sys->n_ineqs; m++) {
    if (sys->ineqs[m].kind != FLINT_INEQ_GT &&
        sys->ineqs[m].kind != FLINT_INEQ_GE &&
        sys->ineqs[m].kind != FLINT_INEQ_NE) {
      *handled_out = 1;
      return FLINT_SOLVE_ERR_INPUT;
    }
  }
  int rc = fs_nf_ensure_enc(e, nf, QQBAR_DEFAULT_PREC);
  if (rc != FLINT_SOLVE_OK) {
    *handled_out = 1;
    return rc;
  }
  BrepRurField rnf;
  memset(&rnf, 0, sizeof(rnf));
  rnf.min_poly.den = BI_ONE;
  if (fmpq_poly_make_monic(&e->poly, &rnf.min_poly, mod_q) != 1ULL) {
    *handled_out = 1;
    return FLINT_SOLVE_ERR_OOM;
  }
  rnf.theta.poly = nf->minpoly;
  rnf.theta.enclosure = nf->enc;
  rnf.lo = nf->lo;
  rnf.hi = nf->hi;
  rnf.deg = (u64)deg;

  BrepRurPoly *eqs = NULL;
  FsRurPolyBuf *eq_bufs = NULL;
  BrepRurIneq *ineqs = NULL;
  FsRurPolyBuf *iq_bufs = NULL;
  if (sys->n_eqs > 0u) {
    eqs = (BrepRurPoly *)calloc(sys->n_eqs, sizeof(BrepRurPoly));
    eq_bufs = (FsRurPolyBuf *)calloc(sys->n_eqs, sizeof(FsRurPolyBuf));
    if (!eqs || !eq_bufs) {
      free(eqs);
      free(eq_bufs);
      *handled_out = 1;
      return FLINT_SOLVE_ERR_OOM;
    }
    for (size_t j = 0; j < sys->n_eqs; j++) {
      rc = fs_rur_poly_marshal(e, &sys->eqs[j], nvars, &eqs[j], &eq_bufs[j]);
      if (rc != FLINT_SOLVE_OK) goto cleanup;
    }
  }
  if (sys->n_ineqs > 0u) {
    ineqs = (BrepRurIneq *)calloc(sys->n_ineqs, sizeof(BrepRurIneq));
    iq_bufs = (FsRurPolyBuf *)calloc(sys->n_ineqs, sizeof(FsRurPolyBuf));
    if (!ineqs || !iq_bufs) {
      rc = FLINT_SOLVE_ERR_OOM;
      goto cleanup;
    }
    for (size_t m = 0; m < sys->n_ineqs; m++) {
      rc = fs_rur_poly_marshal(e, &sys->ineqs[m].poly, nvars, &ineqs[m].poly, &iq_bufs[m]);
      if (rc != FLINT_SOLVE_OK) goto cleanup;
      ineqs[m].kind = (sys->ineqs[m].kind == FLINT_INEQ_GT)
                        ? BREP_RUR_INEQ_GT
                        : ((sys->ineqs[m].kind == FLINT_INEQ_GE)
                             ? BREP_RUR_INEQ_GE
                             : BREP_RUR_INEQ_NE);
    }
  }
  {
    BrepRurCert cert;
    cert.eqs = eqs;
    cert.n_eqs = (u64)sys->n_eqs;
    cert.ineqs = ineqs;
    cert.n_ineqs = (u64)sys->n_ineqs;
    cert.coords = h_coords;
    cert.nvars = (u64)nvars;
    u64 vrc = leanqbe_brep_rur_check_root(&e->qctx, &rnf, &cert, QQBAR_MAX_PREC);
    if (vrc == BREP_RUR_OK) {
      *handled_out = 1;
      rc = FLINT_SOLVE_OK;
    } else if (vrc == BREP_RUR_REJECT) {
      *handled_out = 1;
      rc = FLINT_SOLVE_REJECT;
    } else if (vrc == BREP_RUR_ERR_OOM) {
      *handled_out = 1;
      rc = FLINT_SOLVE_ERR_OOM;
    } else {
      *handled_out = 0;
      rc = FLINT_SOLVE_OK;
    }
  }
cleanup:
  if (eq_bufs) {
    for (size_t j = 0; j < sys->n_eqs; j++) fs_rur_poly_buf_free(&eq_bufs[j]);
  }
  if (iq_bufs) {
    for (size_t m = 0; m < sys->n_ineqs; m++) fs_rur_poly_buf_free(&iq_bufs[m]);
  }
  free(eqs);
  free(eq_bufs);
  free(ineqs);
  free(iq_bufs);
  if (rc != FLINT_SOLVE_OK) *handled_out = 1;
  return rc;
}
#endif /* FLINT_SOLVE_LINK_VERIFIED_RUR_X64 */

static int fs_check_rur_cert_impl(FsEnv *e, const FlintPolySystem *sys,
                                  const FlintSolveRoot *root) {
  uint32_t nvars = sys->nvars;
  size_t eff_max_deg = (sys->max_deg == 0u) ? (size_t)FLINT_SOLVE_MAX_DEG : sys->max_deg;
  if (eff_max_deg > FLINT_SOLVE_MAX_DEG) return FLINT_SOLVE_ERR_INPUT;
  if (root->nvars != (size_t)nvars) return FLINT_SOLVE_REJECT;
  if (root->field.deg < 1u || root->field.deg > eff_max_deg) return FLINT_SOLVE_REJECT;
  if (!root->coords) return FLINT_SOLVE_ERR_INPUT;

  /* (i) Strict primitive squarefree integer M(t) (lc > 0) + unique IVT root in [lo, hi]. */
  FsNf nf;
  int rc = fs_nf_parse_field(e, &root->field, 1, &nf);
  if (rc != FLINT_SOLVE_OK) return rc;

  fmpq_poly_t mod_q;
  rc = fs_fmpz_poly_to_fmpq(e, &nf.minpoly, &mod_q);
  if (rc != FLINT_SOLVE_OK) return rc;

  /* Parse coordinate polynomials h_0(t), ..., h_{nvars-1}(t) of degree < deg. */
  size_t deg = root->field.deg;
  fmpq_poly_t h_coords[FLINT_SOLVE_MAX_VARS];
  memset(h_coords, 0, sizeof(h_coords));
  for (uint32_t v = 0; v < nvars; v++) {
    rc = fs_fmpq_poly_from_flint_arr(e, root->coords + (size_t)v * deg, deg, &h_coords[v]);
    if (rc != FLINT_SOLVE_OK) return rc;
  }

#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
  {
    u64 saved_top = e->arena.top;
    int handled = 0;
    int vrc = fs_check_rur_cert_verified_x64(e, sys, &nf, &mod_q, h_coords, nvars, deg, &handled);
    if (handled) return vrc;
    e->arena.top = saved_top;
  }
#endif

  /* (ii) Every equation F_j(h_0(t), ..., h_{k-1}(t)) == 0 (mod M(t)). */
  for (size_t j = 0; j < sys->n_eqs; j++) {
    u64 saved_top = e->arena.top;
    fmpq_poly_t ev;
    rc = fs_eval_solve_poly_mod(e, &sys->eqs[j], nvars, h_coords, &mod_q, &ev);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    int is_zero = (ev.length == 0ULL);
    e->arena.top = saved_top;
    if (!is_zero) return FLINT_SOLVE_REJECT;
  }

  /* (iii) Every inequality Q_m(h(theta)) {>, >=, !=} 0 via exact D5/IVT/Arb sign check. */
  for (size_t m = 0; m < sys->n_ineqs; m++) {
    if (sys->ineqs[m].kind != FLINT_INEQ_GT &&
        sys->ineqs[m].kind != FLINT_INEQ_GE &&
        sys->ineqs[m].kind != FLINT_INEQ_NE) {
      return FLINT_SOLVE_ERR_INPUT;
    }
    u64 saved_top = e->arena.top;
    fmpq_poly_t qpoly;
    rc = fs_eval_solve_poly_mod(e, &sys->ineqs[m].poly, nvars, h_coords, &mod_q, &qpoly);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    int sgn = 0;
    /* Evaluate directly against nf (in-place D5 refinement stays valid for theta). */
    rc = fs_nf_eval_sign_poly(e, &nf, &qpoly, &sgn);
    e->arena.top = saved_top;
    if (rc != FLINT_SOLVE_OK) return rc;

    if ((sys->ineqs[m].kind == FLINT_INEQ_GT && sgn <= 0) ||
        (sys->ineqs[m].kind == FLINT_INEQ_GE && sgn < 0) ||
        (sys->ineqs[m].kind == FLINT_INEQ_NE && sgn == 0)) {
      return FLINT_SOLVE_REJECT;
    }
  }

  return FLINT_SOLVE_OK;
}

int flint_solve_check_rur_cert(const FlintPolySystem *sys, const FlintSolveRoot *root) {
  if (!sys || !root) return FLINT_SOLVE_ERR_INPUT;
  if (sys->nvars < 1u || sys->nvars > FLINT_SOLVE_MAX_VARS) return FLINT_SOLVE_ERR_INPUT;
  if (sys->n_eqs > 0u && !sys->eqs) return FLINT_SOLVE_ERR_INPUT;
  if (sys->n_ineqs > 0u && !sys->ineqs) return FLINT_SOLVE_ERR_INPUT;
  if (sys->max_deg > FLINT_SOLVE_MAX_DEG) return FLINT_SOLVE_ERR_INPUT;

  static const size_t kPools[2] = { 512u * 1024u, 8u * 1024u * 1024u };
  static const size_t kArenas[2] = { 2u * 1024u * 1024u, 32u * 1024u * 1024u };
  static const size_t kArbs[2] = { 1u * 1024u * 1024u, 8u * 1024u * 1024u };

  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kPools[attempt], kArenas[attempt], kArbs[attempt])) {
      return FLINT_SOLVE_ERR_OOM;
    }
    int rc = fs_check_rur_cert_impl(&env, sys, root);
    fs_env_free(&env);
    if (rc != FLINT_SOLVE_ERR_OOM) return rc;
  }
  return FLINT_SOLVE_ERR_OOM;
}
