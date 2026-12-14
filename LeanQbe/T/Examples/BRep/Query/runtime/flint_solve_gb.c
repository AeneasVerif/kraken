/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact arbitrary-precision ORD_DEGREVLEX Buchberger Groebner basis engine over Q
 * (represented as primitive Z[x] with positive leading coefficients in BiPool) for
 * nvars <= FLINT_SOLVE_MAX_VARS (16):
 * - Sugar degree strategy + Gebauer-Moller criteria (Chain + Product criteria)
 * - Full interreduction to canonical reduced GB
 * - Certified 0-D pure-power LM check & staircase monomial basis enumeration
 * - Exact rational normal form reduction modulo reduced GB
 */
#include "flint_solve_internal.h"

#define FS_GB_MAX_BASIS   512u
#define FS_GB_MAX_PAIRS   65536u
#define FS_GB_MAX_STEPS   16384u
#define FS_GB_MAX_QDIM    128u

/* ============================================================================
 * 1. Exponent Vector Operations (ORD_DEGREVLEX)
 * ============================================================================ */

static uint64_t fs_exp_deg(const u32 *e, uint32_t nvars) {
  uint64_t s = 0ULL;
  for (uint32_t v = 0; v < nvars; v++) s += (uint64_t)e[v];
  return s;
}

int fs_exp_cmp_degrevlex(const u32 *a, const u32 *b, uint32_t nvars) {
  uint64_t da = fs_exp_deg(a, nvars);
  uint64_t db = fs_exp_deg(b, nvars);
  if (da != db) return (da > db) ? 1 : -1;
  for (uint32_t i = nvars; i > 0u; i--) {
    uint32_t v = i - 1u;
    if (a[v] != b[v]) return (a[v] < b[v]) ? 1 : -1;
  }
  return 0;
}

int fs_exp_divides(const u32 *a, const u32 *b, uint32_t nvars) {
  for (uint32_t v = 0; v < nvars; v++) {
    if (b[v] > a[v]) return 0;
  }
  return 1;
}

static int fs_exp_equal(const u32 *a, const u32 *b, uint32_t nvars) {
  for (uint32_t v = 0; v < nvars; v++) {
    if (a[v] != b[v]) return 0;
  }
  return 1;
}

static int fs_exp_is_zero(const u32 *e, uint32_t nvars) {
  for (uint32_t v = 0; v < nvars; v++) {
    if (e[v] != 0u) return 0;
  }
  return 1;
}

static int fs_exp_disjoint(const u32 *a, const u32 *b, uint32_t nvars) {
  for (uint32_t v = 0; v < nvars; v++) {
    if (a[v] != 0u && b[v] != 0u) return 0;
  }
  return 1;
}

static void fs_exp_lcm(u32 *dst, const u32 *a, const u32 *b, uint32_t nvars) {
  for (uint32_t v = 0; v < nvars; v++) {
    dst[v] = (a[v] >= b[v]) ? a[v] : b[v];
  }
}

/* ============================================================================
 * 2. Sparse Multivariate Polynomial (FsMpoly) Operations
 * ============================================================================ */

void fs_mpoly_init(FsMpoly *p, uint32_t nvars) {
  p->coeffs = NULL;
  p->exps = NULL;
  p->len = 0u;
  p->cap = 0u;
  p->nvars = nvars;
  p->sugar = 0ULL;
}

void fs_mpoly_free(FsMpoly *p) {
  if (!p) return;
  free(p->coeffs);
  free(p->exps);
  p->coeffs = NULL;
  p->exps = NULL;
  p->len = 0u;
  p->cap = 0u;
}

static int fs_mpoly_reserve(FsMpoly *p, size_t need) {
  if (need <= p->cap) return FLINT_SOLVE_OK;
  size_t ncap = (p->cap == 0u) ? 8u : p->cap;
  while (ncap < need) {
    if (ncap > SIZE_MAX / 2u) return FLINT_SOLVE_ERR_OOM;
    ncap *= 2u;
  }
  u64 *nc = (u64 *)realloc(p->coeffs, ncap * sizeof(u64));
  if (!nc) return FLINT_SOLVE_ERR_OOM;
  p->coeffs = nc;
  u32 *ne = (u32 *)realloc(p->exps, ncap * (size_t)p->nvars * sizeof(u32));
  if (!ne) return FLINT_SOLVE_ERR_OOM;
  p->exps = ne;
  p->cap = ncap;
  return FLINT_SOLVE_OK;
}

static int fs_mpoly_push(FsMpoly *p, u64 coeff, const u32 *exp) {
  if (coeff == BI_ZERO) return FLINT_SOLVE_OK;
  int rc = fs_mpoly_reserve(p, p->len + 1u);
  if (rc != FLINT_SOLVE_OK) return rc;
  p->coeffs[p->len] = coeff;
  memcpy(p->exps + p->len * (size_t)p->nvars, exp, (size_t)p->nvars * sizeof(u32));
  p->len++;
  return FLINT_SOLVE_OK;
}

int fs_mpoly_copy(FsMpoly *dst, const FsMpoly *src) {
  if (dst == src) return FLINT_SOLVE_OK;
  dst->nvars = src->nvars;
  dst->sugar = src->sugar;
  dst->len = 0u;
  if (src->len == 0u) return FLINT_SOLVE_OK;
  int rc = fs_mpoly_reserve(dst, src->len);
  if (rc != FLINT_SOLVE_OK) return rc;
  memcpy(dst->coeffs, src->coeffs, src->len * sizeof(u64));
  memcpy(dst->exps, src->exps, src->len * (size_t)src->nvars * sizeof(u32));
  dst->len = src->len;
  return FLINT_SOLVE_OK;
}

static u64 fs_mpoly_content(BiPool *pool, const FsMpoly *p) {
  u64 g = BI_ZERO;
  for (size_t i = 0; i < p->len; i++) {
    u64 c = p->coeffs[i];
    if (c == BI_ZERO) continue;
    if (g == BI_ZERO) {
      g = bi_is_neg(pool, c) ? bi_neg(pool, c) : c;
    } else {
      g = bi_gcd(pool, g, c);
    }
    if (g == BI_OOM) return BI_OOM;
    if (g == BI_ONE) return BI_ONE;
  }
  return g;
}

static int fs_mpoly_div_scalar_inplace(BiPool *pool, FsMpoly *p, u64 d) {
  if (p->len == 0u || d == BI_ONE) return FLINT_SOLVE_OK;
  for (size_t i = 0; i < p->len; i++) {
    u64 q = bi_divmod(pool, p->coeffs[i], d, NULL);
    if (q == BI_OOM) return FLINT_SOLVE_ERR_OOM;
    p->coeffs[i] = q;
  }
  return FLINT_SOLVE_OK;
}

static int fs_mpoly_mul_scalar_inplace(BiPool *pool, FsMpoly *p, u64 s) {
  if (p->len == 0u || s == BI_ONE) return FLINT_SOLVE_OK;
  if (s == BI_ZERO) {
    p->len = 0u;
    return FLINT_SOLVE_OK;
  }
  for (size_t i = 0; i < p->len; i++) {
    u64 q = bi_mul(pool, p->coeffs[i], s);
    if (q == BI_OOM) return FLINT_SOLVE_ERR_OOM;
    p->coeffs[i] = q;
  }
  return FLINT_SOLVE_OK;
}

static int fs_mpoly_primitive_inplace(BiPool *pool, FsMpoly *p) {
  if (p->len == 0u) return FLINT_SOLVE_OK;
  u64 g = fs_mpoly_content(pool, p);
  if (g == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  if (g == BI_ZERO) {
    p->len = 0u;
    return FLINT_SOLVE_OK;
  }
  if (bi_is_neg(pool, p->coeffs[0])) {
    g = bi_neg(pool, g);
    if (g == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  }
  return fs_mpoly_div_scalar_inplace(pool, p, g);
}

/* Parse FlintSolvePoly into canonical primitive descending ORD_DEGREVLEX FsMpoly. */
int fs_mpoly_from_solve_poly(FsEnv *e, uint32_t nvars, const FlintSolvePoly *src, FsMpoly *dst) {
  fs_mpoly_init(dst, nvars);
  if (!src) return FLINT_SOLVE_ERR_INPUT;
  if (src->n_terms == 0u) return FLINT_SOLVE_OK;
  if (!src->terms) return FLINT_SOLVE_ERR_INPUT;

  size_t nt = src->n_terms;
  BigRat *brs = (BigRat *)calloc(nt, sizeof(BigRat));
  if (!brs) return FLINT_SOLVE_ERR_OOM;

  u64 lcm_d = BI_ONE;
  for (size_t i = 0; i < nt; i++) {
    int rc = fs_br_from_term(&e->pool, &src->terms[i], &brs[i]);
    if (rc != FLINT_SOLVE_OK) {
      free(brs);
      return rc;
    }
    if (brs[i].den != BI_ONE) {
      u64 g = bi_gcd(&e->pool, lcm_d, brs[i].den);
      u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(&e->pool, lcm_d, g, NULL);
      lcm_d = (q == BI_OOM) ? BI_OOM : bi_mul(&e->pool, q, brs[i].den);
      if (lcm_d == BI_OOM) {
        free(brs);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }

  /* Collect scaled integer terms and insertion-sort descending in ORD_DEGREVLEX. */
  int rc = fs_mpoly_reserve(dst, nt);
  if (rc != FLINT_SOLVE_OK) {
    free(brs);
    return rc;
  }
  for (size_t i = 0; i < nt; i++) {
    if (brs[i].num == BI_ZERO) continue;
    u64 sc = (brs[i].den == lcm_d) ? BI_ONE : bi_divmod(&e->pool, lcm_d, brs[i].den, NULL);
    u64 c = (sc == BI_OOM) ? BI_OOM : bi_mul(&e->pool, brs[i].num, sc);
    if (c == BI_OOM) {
      free(brs);
      fs_mpoly_free(dst);
      return FLINT_SOLVE_ERR_OOM;
    }
    const u32 *ex = src->terms[i].exp;
    /* Binary search insert/combine in dst */
    size_t lo = 0u, hi = dst->len;
    int found = 0;
    while (lo < hi) {
      size_t mid = lo + (hi - lo) / 2u;
      int cmp = fs_exp_cmp_degrevlex(ex, dst->exps + mid * (size_t)nvars, nvars);
      if (cmp == 0) {
        lo = mid;
        found = 1;
        break;
      } else if (cmp > 0) {
        hi = mid; /* descending order: larger monomial goes earlier */
      } else {
        lo = mid + 1u;
      }
    }
    if (found) {
      u64 sum = bi_add(&e->pool, dst->coeffs[lo], c);
      if (sum == BI_OOM) {
        free(brs);
        fs_mpoly_free(dst);
        return FLINT_SOLVE_ERR_OOM;
      }
      if (sum == BI_ZERO) {
        size_t rem = dst->len - lo - 1u;
        if (rem > 0u) {
          memmove(dst->coeffs + lo, dst->coeffs + lo + 1u, rem * sizeof(u64));
          memmove(dst->exps + lo * (size_t)nvars,
                  dst->exps + (lo + 1u) * (size_t)nvars,
                  rem * (size_t)nvars * sizeof(u32));
        }
        dst->len--;
      } else {
        dst->coeffs[lo] = sum;
      }
    } else {
      size_t rem = dst->len - lo;
      if (rem > 0u) {
        memmove(dst->coeffs + lo + 1u, dst->coeffs + lo, rem * sizeof(u64));
        memmove(dst->exps + (lo + 1u) * (size_t)nvars,
                dst->exps + lo * (size_t)nvars,
                rem * (size_t)nvars * sizeof(u32));
      }
      dst->coeffs[lo] = c;
      memcpy(dst->exps + lo * (size_t)nvars, ex, (size_t)nvars * sizeof(u32));
      dst->len++;
    }
  }
  free(brs);
  rc = fs_mpoly_primitive_inplace(&e->pool, dst);
  if (rc != FLINT_SOLVE_OK) {
    fs_mpoly_free(dst);
    return rc;
  }
  dst->sugar = (dst->len > 0u) ? fs_exp_deg(dst->exps, nvars) : 0ULL;
  return FLINT_SOLVE_OK;
}

/* Linear merge: out = sa * x^{shift_a} * a[start_a..] - sb * x^{shift_b} * b[start_b..].
 * Safe when out aliases a or b (builds into temporary buffer and swaps). */
static int fs_mpoly_merge_sub(BiPool *pool, FsMpoly *out,
                              const FsMpoly *a, size_t start_a, u64 sa, const u32 *shift_a,
                              const FsMpoly *b, size_t start_b, u64 sb, const u32 *shift_b) {
  uint32_t nv = a->nvars;
  FsMpoly tmp;
  fs_mpoly_init(&tmp, nv);
  size_t na = (a->len > start_a) ? (a->len - start_a) : 0u;
  size_t nb = (b->len > start_b) ? (b->len - start_b) : 0u;
  int rc = fs_mpoly_reserve(&tmp, na + nb);
  if (rc != FLINT_SOLVE_OK) return rc;

  u32 ea[FLINT_SOLVE_MAX_VARS];
  u32 eb[FLINT_SOLVE_MAX_VARS];
  size_t ia = start_a, ib = start_b;

  while (ia < a->len || ib < b->len) {
    int cmp;
    if (ia < a->len) {
      const u32 *pa = a->exps + ia * (size_t)nv;
      if (shift_a) {
        for (uint32_t v = 0; v < nv; v++) {
          uint64_t s = (uint64_t)pa[v] + (uint64_t)shift_a[v];
          if (s > UINT32_MAX) { fs_mpoly_free(&tmp); return FLINT_SOLVE_ERR_CAP; }
          ea[v] = (u32)s;
        }
      } else {
        memcpy(ea, pa, (size_t)nv * sizeof(u32));
      }
    }
    if (ib < b->len) {
      const u32 *pb = b->exps + ib * (size_t)nv;
      if (shift_b) {
        for (uint32_t v = 0; v < nv; v++) {
          uint64_t s = (uint64_t)pb[v] + (uint64_t)shift_b[v];
          if (s > UINT32_MAX) { fs_mpoly_free(&tmp); return FLINT_SOLVE_ERR_CAP; }
          eb[v] = (u32)s;
        }
      } else {
        memcpy(eb, pb, (size_t)nv * sizeof(u32));
      }
    }

    if (ia < a->len && ib < b->len) {
      cmp = fs_exp_cmp_degrevlex(ea, eb, nv);
    } else if (ia < a->len) {
      cmp = 1;
    } else {
      cmp = -1;
    }

    if (cmp > 0) {
      u64 c = (sa == BI_ONE) ? a->coeffs[ia] : bi_mul(pool, a->coeffs[ia], sa);
      if (c == BI_OOM) { fs_mpoly_free(&tmp); return FLINT_SOLVE_ERR_OOM; }
      if (c != BI_ZERO) {
        rc = fs_mpoly_push(&tmp, c, ea);
        if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&tmp); return rc; }
      }
      ia++;
    } else if (cmp < 0) {
      u64 c = (sb == BI_ONE) ? b->coeffs[ib] : bi_mul(pool, b->coeffs[ib], sb);
      if (c != BI_OOM && c != BI_ZERO) c = bi_neg(pool, c);
      if (c == BI_OOM) { fs_mpoly_free(&tmp); return FLINT_SOLVE_ERR_OOM; }
      if (c != BI_ZERO) {
        rc = fs_mpoly_push(&tmp, c, eb);
        if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&tmp); return rc; }
      }
      ib++;
    } else {
      u64 ca = (sa == BI_ONE) ? a->coeffs[ia] : bi_mul(pool, a->coeffs[ia], sa);
      u64 cb = (sb == BI_ONE) ? b->coeffs[ib] : bi_mul(pool, b->coeffs[ib], sb);
      u64 diff = (ca == BI_OOM || cb == BI_OOM) ? BI_OOM : bi_sub(pool, ca, cb);
      if (diff == BI_OOM) { fs_mpoly_free(&tmp); return FLINT_SOLVE_ERR_OOM; }
      if (diff != BI_ZERO) {
        rc = fs_mpoly_push(&tmp, diff, ea);
        if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&tmp); return rc; }
      }
      ia++;
      ib++;
    }
  }

  fs_mpoly_free(out);
  *out = tmp;
  return FLINT_SOLVE_OK;
}

/* S-polynomial of primitive g, h (leading terms cancel identically). */
static int fs_mpoly_spoly(BiPool *pool, FsMpoly *out, const FsMpoly *g, const FsMpoly *h) {
  uint32_t nv = g->nvars;
  u32 lcm_e[FLINT_SOLVE_MAX_VARS];
  u32 sg[FLINT_SOLVE_MAX_VARS];
  u32 sh[FLINT_SOLVE_MAX_VARS];
  fs_exp_lcm(lcm_e, g->exps, h->exps, nv);
  for (uint32_t v = 0; v < nv; v++) {
    sg[v] = lcm_e[v] - g->exps[v];
    sh[v] = lcm_e[v] - h->exps[v];
  }
  u64 d = bi_gcd(pool, g->coeffs[0], h->coeffs[0]);
  if (d == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  u64 ag = (d == BI_ONE) ? h->coeffs[0] : bi_divmod(pool, h->coeffs[0], d, NULL);
  u64 ah = (d == BI_ONE) ? g->coeffs[0] : bi_divmod(pool, g->coeffs[0], d, NULL);
  if (ag == BI_OOM || ah == BI_OOM) return FLINT_SOLVE_ERR_OOM;

  int rc = fs_mpoly_merge_sub(pool, out, g, 1u, ag, sg, h, 1u, ah, sh);
  if (rc != FLINT_SOLVE_OK) return rc;
  uint64_t sug_g = g->sugar + fs_exp_deg(sg, nv);
  uint64_t sug_h = h->sugar + fs_exp_deg(sh, nv);
  out->sugar = (sug_g >= sug_h) ? sug_g : sug_h;
  return FLINT_SOLVE_OK;
}

/* Full (head + tail) reduction of p modulo gb[0..n_gb-1], updating sugar and primitive part.
 * If track_den != 0, tracks exact rational denominator *den_out so (*den_out)*p_in == p_out (mod gb). */
static int fs_mpoly_reduce_core(BiPool *pool, FsMpoly *p,
                                const FsMpoly *gb, size_t n_gb,
                                const int *active, int skip_idx,
                                int track_den, u64 *den_out) {
  uint32_t nv = p->nvars;
  u64 denom = BI_ONE;
  if (p->len == 0u) {
    if (track_den && den_out) *den_out = BI_ONE;
    return FLINT_SOLVE_OK;
  }

  FsMpoly rem;
  fs_mpoly_init(&rem, nv);
  u32 diff_e[FLINT_SOLVE_MAX_VARS];
  uint64_t sug = p->sugar;
  unsigned steps = 0u;

  while (p->len > 0u) {
    /* Pick shortest divisor in gb whose LM divides LM(p). */
    size_t best_k = n_gb;
    size_t best_len = SIZE_MAX;
    for (size_t k = 0; k < n_gb; k++) {
      if ((int)k == skip_idx) continue;
      if (active && !active[k]) continue;
      if (gb[k].len == 0u) continue;
      if (fs_exp_divides(p->exps, gb[k].exps, nv)) {
        if (gb[k].len < best_len) {
          best_len = gb[k].len;
          best_k = k;
        }
      }
    }

    if (best_k < n_gb) {
      const FsMpoly *g = &gb[best_k];
      for (uint32_t v = 0; v < nv; v++) diff_e[v] = p->exps[v] - g->exps[v];
      u64 cp = p->coeffs[0];
      u64 cg = g->coeffs[0]; /* > 0 */
      u64 d = bi_gcd(pool, cp, cg);
      if (d == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
      u64 sc_p = (d == BI_ONE) ? cg : bi_divmod(pool, cg, d, NULL);
      u64 sc_g = (d == BI_ONE) ? cp : bi_divmod(pool, cp, d, NULL);
      if (sc_p == BI_OOM || sc_g == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }

      if (sc_p != BI_ONE) {
        if (rem.len > 0u) {
          int rc = fs_mpoly_mul_scalar_inplace(pool, &rem, sc_p);
          if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }
        }
        if (track_den) {
          denom = bi_mul(pool, denom, sc_p);
          if (denom == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
        }
      }

      /* Leading term of sc_p*p and sc_g*x^diff*g cancel identically -> start from index 1! */
      int rc = fs_mpoly_merge_sub(pool, p, p, 1u, sc_p, NULL, g, 1u, sc_g, diff_e);
      if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }

      uint64_t gsug = g->sugar + fs_exp_deg(diff_e, nv);
      if (gsug > sug) sug = gsug;

      if ((++steps & 7u) == 0u) {
        u64 c1 = fs_mpoly_content(pool, p);
        u64 c2 = fs_mpoly_content(pool, &rem);
        if (c1 == BI_OOM || c2 == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
        u64 gc = (c1 == BI_ZERO) ? c2 : ((c2 == BI_ZERO) ? c1 : bi_gcd(pool, c1, c2));
        if (gc == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
        if (track_den && gc != BI_ZERO && gc != BI_ONE) {
          gc = bi_gcd(pool, gc, denom);
          if (gc == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
        }
        if (gc != BI_ZERO && gc != BI_ONE) {
          rc = fs_mpoly_div_scalar_inplace(pool, p, gc);
          if (rc == FLINT_SOLVE_OK) rc = fs_mpoly_div_scalar_inplace(pool, &rem, gc);
          if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }
          if (track_den) {
            denom = bi_divmod(pool, denom, gc, NULL);
            if (denom == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
          }
        }
      }
    } else {
      /* Move leading term of p to rem */
      int rc = fs_mpoly_push(&rem, p->coeffs[0], p->exps);
      if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }
      size_t nlen = p->len - 1u;
      if (nlen > 0u) {
        memmove(p->coeffs, p->coeffs + 1u, nlen * sizeof(u64));
        memmove(p->exps, p->exps + (size_t)nv, nlen * (size_t)nv * sizeof(u32));
      }
      p->len = nlen;
    }
  }

  if (track_den) {
    if (rem.len == 0u) {
      denom = BI_ONE;
    } else if (denom != BI_ONE) {
      u64 cr = fs_mpoly_content(pool, &rem);
      if (cr == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
      u64 gc = (cr == BI_ZERO) ? denom : bi_gcd(pool, cr, denom);
      if (gc == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
      if (gc != BI_ONE && gc != BI_ZERO) {
        int rc = fs_mpoly_div_scalar_inplace(pool, &rem, gc);
        if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }
        denom = bi_divmod(pool, denom, gc, NULL);
        if (denom == BI_OOM) { fs_mpoly_free(&rem); return FLINT_SOLVE_ERR_OOM; }
      }
    }
    if (den_out) *den_out = denom;
  } else {
    int rc = fs_mpoly_primitive_inplace(pool, &rem);
    if (rc != FLINT_SOLVE_OK) { fs_mpoly_free(&rem); return rc; }
  }

  rem.sugar = sug;
  fs_mpoly_free(p);
  *p = rem;
  return FLINT_SOLVE_OK;
}

int fs_gb_normal_form_q(FsEnv *e, const FsMpoly *f, const FsMpoly *gb, size_t n_gb,
                        FsMpoly *rem_out, u64 *den_out) {
  fs_mpoly_init(rem_out, f->nvars);
  int rc = fs_mpoly_copy(rem_out, f);
  if (rc != FLINT_SOLVE_OK) return rc;
  rc = fs_mpoly_reduce_core(&e->pool, rem_out, gb, n_gb, NULL, -1, 1, den_out);
  if (rc != FLINT_SOLVE_OK) fs_mpoly_free(rem_out);
  return rc;
}

/* ============================================================================
 * 3. Gebauer-Moller Critical Pair Queue & Buchberger Algorithm
 * ============================================================================ */

typedef struct {
  size_t i;
  size_t j;
  uint64_t sugar;
  uint64_t lcm_deg;
  u32 lcm[FLINT_SOLVE_MAX_VARS];
} FsCritPair;

typedef struct {
  FsCritPair *data;
  size_t len;
  size_t cap;
} FsPairVec;

static int fs_pairvec_push(FsPairVec *pv, const FsCritPair *cp) {
  if (pv->len >= FS_GB_MAX_PAIRS) return FLINT_SOLVE_ERR_CAP;
  if (pv->len == pv->cap) {
    size_t ncap = (pv->cap == 0u) ? 64u : (pv->cap * 2u);
    if (ncap > FS_GB_MAX_PAIRS) ncap = FS_GB_MAX_PAIRS;
    FsCritPair *nd = (FsCritPair *)realloc(pv->data, ncap * sizeof(FsCritPair));
    if (!nd) return FLINT_SOLVE_ERR_OOM;
    pv->data = nd;
    pv->cap = ncap;
  }
  pv->data[pv->len++] = *cp;
  return FLINT_SOLVE_OK;
}

static int fs_pair_better(const FsCritPair *a, const FsCritPair *b, uint32_t nvars) {
  if (a->sugar != b->sugar) return (a->sugar < b->sugar);
  if (a->lcm_deg != b->lcm_deg) return (a->lcm_deg < b->lcm_deg);
  return fs_exp_cmp_degrevlex(a->lcm, b->lcm, nvars) < 0;
}

/* Gebauer-Moller UPDATE(G, B, h) adding h at index t = *n_g. */
static int fs_gb_update(FsMpoly *G, int *active, size_t *n_g, FsPairVec *B,
                        FsMpoly *h, uint32_t nvars) {
  size_t t = *n_g;
  if (t >= FS_GB_MAX_BASIS) return FLINT_SOLVE_ERR_CAP;

  /* Collect active indices C = { i < t : active[i] } and their lcm(LM(i), LM(h)). */
  size_t *cand_i = (size_t *)malloc((t + 1u) * sizeof(size_t));
  u32 *cand_lcm = (u32 *)malloc((t + 1u) * (size_t)nvars * sizeof(u32));
  int *cand_disj = (int *)malloc((t + 1u) * sizeof(int));
  int *keep_d = (int *)malloc((t + 1u) * sizeof(int));
  if (!cand_i || !cand_lcm || !cand_disj || !keep_d) {
    free(cand_i); free(cand_lcm); free(cand_disj); free(keep_d);
    return FLINT_SOLVE_ERR_OOM;
  }

  size_t nc = 0u;
  for (size_t i = 0; i < t; i++) {
    if (!active[i]) continue;
    cand_i[nc] = i;
    fs_exp_lcm(cand_lcm + nc * (size_t)nvars, G[i].exps, h->exps, nvars);
    cand_disj[nc] = fs_exp_disjoint(G[i].exps, h->exps, nvars);
    keep_d[nc] = 1;
    nc++;
  }

  /* Filter D: keep (i, t) iff no k != i has lcm(k, t) | lcm(i, t) strictly or breaking ties. */
  for (size_t a = 0; a < nc; a++) {
    const u32 *la = cand_lcm + a * (size_t)nvars;
    for (size_t b = 0; b < nc; b++) {
      if (a == b) continue;
      const u32 *lb = cand_lcm + b * (size_t)nvars;
      if (fs_exp_divides(la, lb, nvars)) {
        if (!fs_exp_equal(la, lb, nvars)) {
          keep_d[a] = 0;
          break;
        }
        /* Equal LCMs: prefer disjoint pair (eliminates non-disjoint), else smaller index. */
        if ((cand_disj[b] && !cand_disj[a]) ||
            (cand_disj[b] == cand_disj[a] && b < a)) {
          keep_d[a] = 0;
          break;
        }
      }
    }
  }

  /* Prune existing pairs B using Chain Criterion with LM(h). */
  u32 l_ih[FLINT_SOLVE_MAX_VARS];
  u32 l_jh[FLINT_SOLVE_MAX_VARS];
  size_t w = 0u;
  for (size_t k = 0; k < B->len; k++) {
    FsCritPair *p = &B->data[k];
    int drop = 0;
    if (fs_exp_divides(p->lcm, h->exps, nvars)) {
      fs_exp_lcm(l_ih, G[p->i].exps, h->exps, nvars);
      fs_exp_lcm(l_jh, G[p->j].exps, h->exps, nvars);
      if (!fs_exp_equal(l_ih, p->lcm, nvars) && !fs_exp_equal(l_jh, p->lcm, nvars)) {
        drop = 1;
      }
    }
    if (!drop) {
      if (w != k) B->data[w] = B->data[k];
      w++;
    }
  }
  B->len = w;

  /* Add surviving non-disjoint pairs E = { (i, t) in D : !disjoint(i, t) } to B. */
  int rc = FLINT_SOLVE_OK;
  uint64_t dh = fs_exp_deg(h->exps, nvars);
  for (size_t a = 0; a < nc; a++) {
    if (!keep_d[a] || cand_disj[a]) continue;
    size_t i = cand_i[a];
    FsCritPair cp;
    cp.i = i;
    cp.j = t;
    memcpy(cp.lcm, cand_lcm + a * (size_t)nvars, (size_t)nvars * sizeof(u32));
    cp.lcm_deg = fs_exp_deg(cp.lcm, nvars);
    uint64_t di = fs_exp_deg(G[i].exps, nvars);
    uint64_t si = G[i].sugar + (cp.lcm_deg - di);
    uint64_t st = h->sugar + (cp.lcm_deg - dh);
    cp.sugar = (si >= st) ? si : st;
    rc = fs_pairvec_push(B, &cp);
    if (rc != FLINT_SOLVE_OK) break;
  }

  free(cand_i); free(cand_lcm); free(cand_disj); free(keep_d);
  if (rc != FLINT_SOLVE_OK) return rc;

  /* Mark older elements whose LM is divisible by LM(h) inactive for future pair generation. */
  for (size_t i = 0; i < t; i++) {
    if (active[i] && fs_exp_divides(G[i].exps, h->exps, nvars)) {
      active[i] = 0;
    }
  }

  G[t] = *h;
  fs_mpoly_init(h, nvars);
  active[t] = 1;
  *n_g = t + 1u;
  return FLINT_SOLVE_OK;
}

int fs_gb_compute(FsEnv *e, uint32_t nvars, const FsMpoly *in_gens, size_t n_in,
                  FsMpoly **gb_out, size_t *n_gb_out, int *is_unit_out) {
  *gb_out = NULL;
  *n_gb_out = 0u;
  *is_unit_out = 0;

  FsMpoly *G = (FsMpoly *)calloc(FS_GB_MAX_BASIS, sizeof(FsMpoly));
  int *active = (int *)calloc(FS_GB_MAX_BASIS, sizeof(int));
  FsPairVec B = { NULL, 0u, 0u };
  if (!G || !active) {
    free(G);
    free(active);
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t i = 0; i < FS_GB_MAX_BASIS; i++) fs_mpoly_init(&G[i], nvars);

  size_t n_g = 0u;
  int rc = FLINT_SOLVE_OK;
  int is_unit = 0;

  /* Insert initial generators sorted by increasing LM degree to speed up reduction. */
  size_t *order = (size_t *)malloc((n_in + 1u) * sizeof(size_t));
  if (!order) { rc = FLINT_SOLVE_ERR_OOM; goto cleanup; }
  for (size_t i = 0; i < n_in; i++) order[i] = i;
  for (size_t i = 1u; i < n_in; i++) {
    size_t key = order[i];
    uint64_t kd = (in_gens[key].len > 0u) ? fs_exp_deg(in_gens[key].exps, nvars) : 0ULL;
    size_t j = i;
    while (j > 0u) {
      size_t prev = order[j - 1u];
      uint64_t pd = (in_gens[prev].len > 0u) ? fs_exp_deg(in_gens[prev].exps, nvars) : 0ULL;
      if (pd <= kd) break;
      order[j] = order[j - 1u];
      j--;
    }
    order[j] = key;
  }

  for (size_t idx = 0; idx < n_in; idx++) {
    const FsMpoly *src = &in_gens[order[idx]];
    if (src->len == 0u) continue;
    FsMpoly h;
    fs_mpoly_init(&h, nvars);
    rc = fs_mpoly_copy(&h, src);
    if (rc == FLINT_SOLVE_OK && n_g > 0u) {
      rc = fs_mpoly_reduce_core(&e->pool, &h, G, n_g, active, -1, 0, NULL);
    }
    if (rc != FLINT_SOLVE_OK) {
      fs_mpoly_free(&h);
      free(order);
      goto cleanup;
    }
    if (h.len == 0u) {
      fs_mpoly_free(&h);
      continue;
    }
    if (fs_exp_is_zero(h.exps, nvars)) {
      fs_mpoly_free(&h);
      is_unit = 1;
      break;
    }
    rc = fs_gb_update(G, active, &n_g, &B, &h, nvars);
    fs_mpoly_free(&h);
    if (rc != FLINT_SOLVE_OK) {
      free(order);
      goto cleanup;
    }
  }
  free(order);

  /* Main Buchberger loop with Sugar + Gebauer-Moller criteria. */
  unsigned steps = 0u;
  while (!is_unit && B.len > 0u) {
    if (++steps > FS_GB_MAX_STEPS) {
      rc = FLINT_SOLVE_ERR_CAP;
      goto cleanup;
    }
    size_t best = 0u;
    for (size_t k = 1u; k < B.len; k++) {
      if (fs_pair_better(&B.data[k], &B.data[best], nvars)) best = k;
    }
    FsCritPair cp = B.data[best];
    B.data[best] = B.data[B.len - 1u];
    B.len--;

    FsMpoly sp;
    fs_mpoly_init(&sp, nvars);
    rc = fs_mpoly_spoly(&e->pool, &sp, &G[cp.i], &G[cp.j]);
    if (rc == FLINT_SOLVE_OK && sp.len > 0u) {
      rc = fs_mpoly_reduce_core(&e->pool, &sp, G, n_g, active, -1, 0, NULL);
    }
    if (rc != FLINT_SOLVE_OK) {
      fs_mpoly_free(&sp);
      goto cleanup;
    }
    if (sp.len == 0u) {
      fs_mpoly_free(&sp);
      continue;
    }
    if (fs_exp_is_zero(sp.exps, nvars)) {
      fs_mpoly_free(&sp);
      is_unit = 1;
      break;
    }
    rc = fs_gb_update(G, active, &n_g, &B, &sp, nvars);
    fs_mpoly_free(&sp);
    if (rc != FLINT_SOLVE_OK) goto cleanup;
  }

  if (is_unit) {
    FsMpoly *one_gb = (FsMpoly *)calloc(1u, sizeof(FsMpoly));
    if (!one_gb) { rc = FLINT_SOLVE_ERR_OOM; goto cleanup; }
    fs_mpoly_init(&one_gb[0], nvars);
    u32 zexp[FLINT_SOLVE_MAX_VARS];
    memset(zexp, 0, sizeof(zexp));
    rc = fs_mpoly_push(&one_gb[0], BI_ONE, zexp);
    if (rc != FLINT_SOLVE_OK) {
      fs_mpoly_free(&one_gb[0]);
      free(one_gb);
      goto cleanup;
    }
    *gb_out = one_gb;
    *n_gb_out = 1u;
    *is_unit_out = 1;
    goto cleanup;
  }

  /* Extract minimal basis and perform full tail interreduction. */
  size_t n_red = 0u;
  for (size_t i = 0; i < n_g; i++) {
    if (active[i] && G[i].len > 0u) n_red++;
  }
  if (n_red == 0u) {
    *gb_out = NULL;
    *n_gb_out = 0u;
    goto cleanup;
  }

  FsMpoly *red = (FsMpoly *)calloc(n_red, sizeof(FsMpoly));
  if (!red) { rc = FLINT_SOLVE_ERR_OOM; goto cleanup; }
  size_t pos = 0u;
  for (size_t i = 0; i < n_g; i++) {
    if (active[i] && G[i].len > 0u) {
      red[pos++] = G[i];
      fs_mpoly_init(&G[i], nvars);
    }
  }

  /* Verify minimal LM property (safety pass). */
  int *keep = (int *)calloc(n_red, sizeof(int));
  if (!keep) {
    for (size_t i = 0; i < n_red; i++) fs_mpoly_free(&red[i]);
    free(red);
    rc = FLINT_SOLVE_ERR_OOM;
    goto cleanup;
  }
  for (size_t i = 0; i < n_red; i++) keep[i] = 1;
  for (size_t i = 0; i < n_red; i++) {
    for (size_t j = 0; j < n_red; j++) {
      if (i == j || !keep[j]) continue;
      if (fs_exp_divides(red[i].exps, red[j].exps, nvars)) {
        if (!fs_exp_equal(red[i].exps, red[j].exps, nvars) || j < i) {
          keep[i] = 0;
          break;
        }
      }
    }
  }
  size_t m = 0u;
  for (size_t i = 0; i < n_red; i++) {
    if (keep[i]) {
      if (m != i) red[m] = red[i];
      m++;
    } else {
      fs_mpoly_free(&red[i]);
    }
  }
  free(keep);

  /* Tail-reduce each element modulo all other elements of the minimal basis. */
  for (size_t i = 0; i < m; i++) {
    rc = fs_mpoly_reduce_core(&e->pool, &red[i], red, m, NULL, (int)i, 0, NULL);
    if (rc != FLINT_SOLVE_OK) {
      for (size_t j = 0; j < m; j++) fs_mpoly_free(&red[j]);
      free(red);
      goto cleanup;
    }
  }

  /* Sort reduced GB deterministically ascending by LM in ORD_DEGREVLEX. */
  for (size_t i = 1u; i < m; i++) {
    FsMpoly key = red[i];
    size_t j = i;
    while (j > 0u && fs_exp_cmp_degrevlex(red[j - 1u].exps, key.exps, nvars) > 0) {
      red[j] = red[j - 1u];
      j--;
    }
    red[j] = key;
  }

  *gb_out = red;
  *n_gb_out = m;

cleanup:
  free(B.data);
  for (size_t i = 0; i < n_g; i++) fs_mpoly_free(&G[i]);
  free(G);
  free(active);
  return rc;
}

/* ============================================================================
 * 4. Certified 0-D Pure-Power LM Check & Staircase Monomial Basis Enumeration
 * ============================================================================ */

int fs_gb_check_0d_and_basis(const FsMpoly *gb, size_t n_gb, uint32_t nvars,
                             int *is_0d_out, u32 **basis_out, size_t *qdim_out) {
  *is_0d_out = 0;
  *basis_out = NULL;
  *qdim_out = 0u;

  if (n_gb == 0u) return FLINT_SOLVE_POS_DIM;

  /* Check pure-power LM x_v^{d_v} exists for EVERY variable 0 <= v < nvars. */
  for (uint32_t v = 0; v < nvars; v++) {
    int has_pure = 0;
    for (size_t i = 0; i < n_gb; i++) {
      if (gb[i].len == 0u) continue;
      const u32 *lm = gb[i].exps;
      if (lm[v] == 0u) continue;
      int pure = 1;
      for (uint32_t w = 0; w < nvars; w++) {
        if (w != v && lm[w] != 0u) {
          pure = 0;
          break;
        }
      }
      if (pure) {
        has_pure = 1;
        break;
      }
    }
    if (!has_pure) return FLINT_SOLVE_POS_DIM;
  }

  *is_0d_out = 1;

  /* BFS staircase enumeration of standard monomials B under LT(I). */
  size_t cap = 16u;
  size_t cnt = 1u;
  u32 *B = (u32 *)calloc(cap * (size_t)nvars, sizeof(u32));
  if (!B) return FLINT_SOLVE_ERR_OOM;

  u32 cand[FLINT_SOLVE_MAX_VARS];
  for (size_t idx = 0; idx < cnt; idx++) {
    const u32 *cur = B + idx * (size_t)nvars;
    for (uint32_t v = 0; v < nvars; v++) {
      memcpy(cand, cur, (size_t)nvars * sizeof(u32));
      if (cand[v] == UINT32_MAX) {
        free(B);
        return FLINT_SOLVE_ERR_CAP;
      }
      cand[v]++;

      int reducible = 0;
      for (size_t g = 0; g < n_gb; g++) {
        if (fs_exp_divides(cand, gb[g].exps, nvars)) {
          reducible = 1;
          break;
        }
      }
      if (reducible) continue;

      int dup = 0;
      for (size_t j = 0; j < cnt; j++) {
        if (fs_exp_equal(cand, B + j * (size_t)nvars, nvars)) {
          dup = 1;
          break;
        }
      }
      if (dup) continue;

      if (cnt >= FS_GB_MAX_QDIM) {
        free(B);
        return FLINT_SOLVE_ERR_CAP;
      }
      if (cnt == cap) {
        size_t ncap = cap * 2u;
        if (ncap > FS_GB_MAX_QDIM) ncap = FS_GB_MAX_QDIM;
        u32 *nb = (u32 *)realloc(B, ncap * (size_t)nvars * sizeof(u32));
        if (!nb) {
          free(B);
          return FLINT_SOLVE_ERR_OOM;
        }
        B = nb;
        cap = ncap;
      }
      memcpy(B + cnt * (size_t)nvars, cand, (size_t)nvars * sizeof(u32));
      cnt++;
    }
  }

  /* Sort B ascending in ORD_DEGREVLEX (so B[0] == (0,...,0) == 1). */
  for (size_t i = 1u; i < cnt; i++) {
    memcpy(cand, B + i * (size_t)nvars, (size_t)nvars * sizeof(u32));
    size_t j = i;
    while (j > 0u && fs_exp_cmp_degrevlex(B + (j - 1u) * (size_t)nvars, cand, nvars) > 0) {
      memcpy(B + j * (size_t)nvars, B + (j - 1u) * (size_t)nvars, (size_t)nvars * sizeof(u32));
      j--;
    }
    memcpy(B + j * (size_t)nvars, cand, (size_t)nvars * sizeof(u32));
  }

  *basis_out = B;
  *qdim_out = cnt;
  return FLINT_SOLVE_OK;
}
