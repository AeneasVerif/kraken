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
