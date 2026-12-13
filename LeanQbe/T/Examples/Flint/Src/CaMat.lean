/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.Flint.Src.CaHeader
public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Src.CaPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.Flint.Src.CaHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Calcium `ca_mat` Matrix & Eigenvalue Engine in Extended C0 (`Flint/Src/CaMat.lean`)

High-fidelity port of upstream FLINT 3 / Calcium `src/ca_mat/`:
* Constructors & basic ops: `ca_mat_zero`, `ca_mat_one`, `ca_mat_set`, `ca_mat_hilbert`,
  `ca_mat_dft` (exact forward/inverse DFT over `ℚ(ζ_N)` via `qqbar_root_of_unity`, powering
  `dft.c`), `ca_mat_mul`, `ca_mat_sub`, `ca_mat_trace`
* Exact linear algebra & spectrum: `ca_mat_det` (fast `fmpq_mat_det` path + general pivoted
  elimination over `ca_t`), `ca_mat_charpoly` (fast `fmpq_mat_charpoly` path + general
  Faddeev–LeVerrier over `ca_t`), `ca_mat_eigenvalues` (certified Sturm/IVT real roots via
  `qqbar_roots_fmpq_poly_real_cert` + shared Vieta Gröbner field via `ca_field_build_ideal_vieta`,
  powering `hilbert_matrix.c`!).

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 4` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.CaMat

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! flintCaMat "
#include \"flint_ca_types.h\"

/* BigNum / FmpqMat / FmpzMpoly externs */
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);
extern u64 fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len);
extern u64 fmpz_mpoly_q_canonicalise(FlintPolyCtx *ctx, fmpz_mpoly_q_t *x);

/* Qqbar externs */
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out,
                                             const fmpq_poly_t *p);
extern ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p);

/* CaField / Ca / CaPoly externs */
extern u8 *ca_field_arena_alloc(FlintArena *arena, u64 bytes);
extern void ca_init(ca_t *x);
extern u64 ca_ctx_ext_find_or_add_qqbar(ca_ctx_t *ctx, ulong *idx_out, const qqbar_t *q);
extern u64 ca_field_build_ideal_vieta(ca_ctx_t *ctx, ulong *fidx_out, const fmpq_poly_t *cp,
                                      const ulong *ext_idxs, ulong n);
extern void ca_zero(ca_ctx_t *ctx, ca_t *res);
extern void ca_one(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_set(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_set_fmpq(ca_ctx_t *ctx, ca_t *res, const BigRat *q);
extern u64 ca_set_qqbar(ca_ctx_t *ctx, ca_t *res, const qqbar_t *q);
extern u64 ca_neg(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_add(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_sub(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_mul(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_div(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_div_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v);
extern truth_t ca_check_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern u64 ca_poly_fit_length(ca_ctx_t *ctx, ca_poly_t *p, ulong len);
extern u64 ca_poly_one(ca_ctx_t *ctx, ca_poly_t *p);

/* Upstream src/ca_mat/zero.c: fill mat with 0. */
void ca_mat_zero(ca_ctx_t *ctx, ca_mat_t *mat) {
  ulong n = mat->r * mat->c;
  ulong i = 0ULL;
  while (i < n) {
    ca_zero(ctx, &mat->entries[i]);
    i = i + 1ULL;
  }
}

/* Upstream src/ca_mat/one.c: set mat to identity. */
void ca_mat_one(ca_ctx_t *ctx, ca_mat_t *mat) {
  ulong r = mat->r;
  ulong c = mat->c;
  ulong i = 0ULL;
  while (i < r) {
    ulong j = 0ULL;
    while (j < c) {
      ulong idx = i * c + j;
      if (i == j) {
        ca_one(ctx, &mat->entries[idx]);
      } else {
        ca_zero(ctx, &mat->entries[idx]);
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
}

/* Upstream src/ca_mat/set.c: copy mat into res. */
u64 ca_mat_set(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *mat) {
  if (res->r != mat->r || res->c != mat->c) {
    return 0ULL;
  }
  if (res == mat) {
    return 1ULL;
  }
  ulong n = mat->r * mat->c;
  ulong i = 0ULL;
  while (i < n) {
    if (ca_set(ctx, &res->entries[i], &mat->entries[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/ca_mat/hilbert.c: fill H_{i,j} = 1 / (i + j + 1) in CA_FIELD_QQ. */
u64 ca_mat_hilbert(ca_ctx_t *ctx, ca_mat_t *mat) {
  BiPool *pool = ctx->poly->pool;
  ulong r = mat->r;
  ulong c = mat->c;
  ulong i = 0ULL;
  while (i < r) {
    ulong j = 0ULL;
    while (j < c) {
      u64 d = bi_from_i64(pool, (i64)(i + j + 1ULL));
      if (d == BI_OOM) {
        return 0ULL;
      }
      ca_t *e = &mat->entries[i * c + j];
      ca_init(e);
      e->q.num = BI_ONE;
      e->q.den = d;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/ca_mat/dft.c: exact N x N DFT matrix over Q(zeta_N).
   dir <= 0 => forward unscaled M_{j,k} = zeta_N^{-j*k};
   dir > 0  => inverse scaled   M_{j,k} = (1/N) * zeta_N^{+j*k}. */
u64 ca_mat_dft(ca_ctx_t *ctx, ca_mat_t *mat, ulong N, slong dir) {
  if (N == 0ULL || mat->r != N || mat->c != N) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  qqbar_t *qz = (qqbar_t *)ca_field_arena_alloc(arena, sizeof(qqbar_t));
  ca_t *zeta = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *pows = (ca_t *)ca_field_arena_alloc(arena, N * sizeof(ca_t));
  if ((u64)qz == 0ULL || (u64)zeta == 0ULL || (u64)pows == 0ULL) {
    return 0ULL;
  }
  qqbar_init(qz);
  if (qqbar_root_of_unity(ctx->qctx, qz, 1, N) == 0ULL ||
      ca_set_qqbar(ctx, zeta, qz) == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, &pows[0ULL]);
  ulong k = 1ULL;
  while (k < N) {
    ca_init(&pows[k]);
    if (ca_mul(ctx, &pows[k], &pows[k - 1ULL], zeta) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  if (dir > 0) {
    k = 0ULL;
    while (k < N) {
      if (ca_div_si(ctx, &pows[k], &pows[k], (slong)N) == 0ULL) {
        return 0ULL;
      }
      k = k + 1ULL;
    }
  }
  ulong i = 0ULL;
  while (i < N) {
    ulong j = 0ULL;
    while (j < N) {
      ulong rem = (i * j) % N;
      ulong idx = (dir > 0) ? rem : ((rem == 0ULL) ? 0ULL : (N - rem));
      if (ca_set(ctx, &mat->entries[i * N + j], &pows[idx]) == 0ULL) {
        return 0ULL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/ca_mat/mul.c: exact matrix product res = a * b (aliasing-safe). */
u64 ca_mat_mul(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b) {
  ulong r = a->r;
  ulong k = a->c;
  ulong c = b->c;
  if (k != b->r || res->r != r || res->c != c) {
    return 0ULL;
  }
  if (r == 0ULL || c == 0ULL) {
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong cnt = r * c;
  ca_t *tmp = (ca_t *)ca_field_arena_alloc(arena, cnt * sizeof(ca_t));
  ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *prod = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)tmp == 0ULL || (u64)acc == 0ULL || (u64)prod == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < r) {
    ulong j = 0ULL;
    while (j < c) {
      ca_zero(ctx, acc);
      ulong t = 0ULL;
      while (t < k) {
        const ca_t *ae = &a->entries[i * k + t];
        const ca_t *be = &b->entries[t * c + j];
        ulong a_zero = (ae->special == CA_SPECIAL_NONE && ae->field_idx == 0ULL &&
                        ae->q.num == BI_ZERO) ? 1ULL : 0ULL;
        ulong b_zero = (be->special == CA_SPECIAL_NONE && be->field_idx == 0ULL &&
                        be->q.num == BI_ZERO) ? 1ULL : 0ULL;
        if (a_zero == 0ULL && b_zero == 0ULL) {
          if (ca_mul(ctx, prod, ae, be) == 0ULL || ca_add(ctx, acc, acc, prod) == 0ULL) {
            return 0ULL;
          }
        }
        t = t + 1ULL;
      }
      ca_init(&tmp[i * c + j]);
      if (ca_set(ctx, &tmp[i * c + j], acc) == 0ULL) {
        return 0ULL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < cnt) {
    if (ca_set(ctx, &res->entries[i], &tmp[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/ca_mat/sub.c: exact elementwise matrix difference res = a - b (aliasing-safe). */
u64 ca_mat_sub(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b) {
  if (a->r != b->r || a->c != b->c || res->r != a->r || res->c != a->c) {
    return 0ULL;
  }
  ulong n = a->r * a->c;
  ulong i = 0ULL;
  while (i < n) {
    if (ca_sub(ctx, &res->entries[i], &a->entries[i], &b->entries[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/ca_mat/trace.c: exact trace tr(mat). */
u64 ca_mat_trace(ca_ctx_t *ctx, ca_t *res, const ca_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  ulong n = mat->r;
  ca_t *acc = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)acc == 0ULL) {
    return 0ULL;
  }
  ca_zero(ctx, acc);
  ulong i = 0ULL;
  while (i < n) {
    if (ca_add(ctx, acc, acc, &mat->entries[i * n + i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return ca_set(ctx, res, acc);
}

/* Helper: return 1 iff all entries of mat lie in CA_FIELD_QQ. */
ulong ca_mat_is_fmpq(const ca_mat_t *mat) {
  ulong n = mat->r * mat->c;
  ulong i = 0ULL;
  while (i < n) {
    if (mat->entries[i].special != CA_SPECIAL_NONE || mat->entries[i].field_idx != 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Helper: extract fmpq_mat_t view from an all-QQ ca_mat_t. */
u64 ca_mat_to_fmpq_mat(ca_ctx_t *ctx, fmpq_mat_t *qm, const ca_mat_t *mat) {
  ulong n = mat->r * mat->c;
  BigRat *ents = (BigRat *)ca_field_arena_alloc(ctx->poly->arena,
                                                (n > 0ULL ? n : 1ULL) * sizeof(BigRat));
  if ((u64)ents == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < n) {
    ents[i].num = mat->entries[i].q.num;
    ents[i].den = mat->entries[i].q.den;
    i = i + 1ULL;
  }
  qm->entries = ents;
  qm->r = mat->r;
  qm->c = mat->c;
  return 1ULL;
}

/* Upstream src/ca_mat/det.c: fast fmpq_mat_det path + general pivoted Gaussian elimination. */
u64 ca_mat_det(ca_ctx_t *ctx, ca_t *det, const ca_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  ulong n = mat->r;
  if (n == 0ULL) {
    ca_one(ctx, det);
    return 1ULL;
  }
  if (n == 1ULL) {
    return ca_set(ctx, det, &mat->entries[0ULL]);
  }
  FlintArena *arena = ctx->poly->arena;
  if (ca_mat_is_fmpq(mat) != 0ULL) {
    fmpq_mat_t *qm = (fmpq_mat_t *)ca_field_arena_alloc(arena, sizeof(fmpq_mat_t));
    BigRat *dq = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
    if ((u64)qm == 0ULL || (u64)dq == 0ULL ||
        ca_mat_to_fmpq_mat(ctx, qm, mat) == 0ULL ||
        fmpq_mat_det(ctx->poly, dq, qm) == 0ULL) {
      return 0ULL;
    }
    return ca_set_fmpq(ctx, det, dq);
  }
  ulong cnt = n * n;
  ca_t *m = (ca_t *)ca_field_arena_alloc(arena, cnt * sizeof(ca_t));
  ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *fac = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *prod = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *sw = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)m == 0ULL || (u64)acc == 0ULL || (u64)fac == 0ULL ||
      (u64)prod == 0ULL || (u64)sw == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < cnt) {
    ca_init(&m[i]);
    if (ca_set(ctx, &m[i], &mat->entries[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  ca_one(ctx, acc);
  ulong neg_sign = 0ULL;
  ulong col = 0ULL;
  while (col < n) {
    ulong piv = n;
    ulong has_unk = 0ULL;
    ulong row = col;
    while (row < n) {
      truth_t tz = ca_check_is_zero(ctx, &m[row * n + col]);
      if (tz == T_FALSE) {
        piv = row;
        break;
      }
      if (tz == T_UNKNOWN) {
        has_unk = 1ULL;
      }
      row = row + 1ULL;
    }
    if (piv == n) {
      if (has_unk != 0ULL) {
        return 0ULL;
      }
      ca_zero(ctx, det);
      return 1ULL;
    }
    if (piv != col) {
      ulong k = col;
      while (k < n) {
        ca_init(sw);
        if (ca_set(ctx, sw, &m[col * n + k]) == 0ULL ||
            ca_set(ctx, &m[col * n + k], &m[piv * n + k]) == 0ULL ||
            ca_set(ctx, &m[piv * n + k], sw) == 0ULL) {
          return 0ULL;
        }
        k = k + 1ULL;
      }
      neg_sign = neg_sign ^ 1ULL;
    }
    if (ca_mul(ctx, acc, acc, &m[col * n + col]) == 0ULL) {
      return 0ULL;
    }
    row = col + 1ULL;
    while (row < n) {
      if (ca_check_is_zero(ctx, &m[row * n + col]) != T_TRUE) {
        if (ca_div(ctx, fac, &m[row * n + col], &m[col * n + col]) == 0ULL) {
          return 0ULL;
        }
        ca_zero(ctx, &m[row * n + col]);
        ulong k = col + 1ULL;
        while (k < n) {
          if (ca_mul(ctx, prod, fac, &m[col * n + k]) == 0ULL ||
              ca_sub(ctx, &m[row * n + k], &m[row * n + k], prod) == 0ULL) {
            return 0ULL;
          }
          k = k + 1ULL;
        }
      }
      row = row + 1ULL;
    }
    col = col + 1ULL;
  }
  if (neg_sign != 0ULL) {
    if (ca_neg(ctx, acc, acc) == 0ULL) {
      return 0ULL;
    }
  }
  return ca_set(ctx, det, acc);
}

/* Upstream src/ca_mat/charpoly.c: fast fmpq_mat_charpoly + general Faddeev-LeVerrier over ca_t. */
u64 ca_mat_charpoly(ca_ctx_t *ctx, ca_poly_t *cp, const ca_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  ulong n = mat->r;
  if (n == 0ULL) {
    return ca_poly_one(ctx, cp);
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  if (ca_mat_is_fmpq(mat) != 0ULL) {
    fmpq_mat_t *qm = (fmpq_mat_t *)ca_field_arena_alloc(arena, sizeof(fmpq_mat_t));
    fmpq_poly_t *qp = (fmpq_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpq_poly_t));
    BigRat *cr = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
    if ((u64)qm == 0ULL || (u64)qp == 0ULL || (u64)cr == 0ULL) {
      return 0ULL;
    }
    qp->coeffs = (u64 *)0ULL;
    qp->den = BI_ONE;
    qp->length = 0ULL;
    qp->alloc = 0ULL;
    if (ca_mat_to_fmpq_mat(ctx, qm, mat) == 0ULL ||
        fmpq_mat_charpoly(ctx->poly, qp, qm) == 0ULL ||
        ca_poly_fit_length(ctx, cp, qp->length) == 0ULL) {
      return 0ULL;
    }
    ulong i = 0ULL;
    while (i < qp->length) {
      if (br_normalize(pool, cr, qp->coeffs[i], qp->den) == 0ULL ||
          ca_set_fmpq(ctx, &cp->coeffs[i], cr) == 0ULL) {
        return 0ULL;
      }
      i = i + 1ULL;
    }
    cp->length = qp->length;
    return 1ULL;
  }
  /* General Faddeev-LeVerrier over ca_t */
  if (ca_poly_fit_length(ctx, cp, n + 1ULL) == 0ULL) {
    return 0ULL;
  }
  ulong cnt = n * n;
  ca_mat_t *m_cur = (ca_mat_t *)ca_field_arena_alloc(arena, sizeof(ca_mat_t));
  ca_mat_t *m_nxt = (ca_mat_t *)ca_field_arena_alloc(arena, sizeof(ca_mat_t));
  ca_t *e_cur = (ca_t *)ca_field_arena_alloc(arena, cnt * sizeof(ca_t));
  ca_t *e_nxt = (ca_t *)ca_field_arena_alloc(arena, cnt * sizeof(ca_t));
  ca_t *tr = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)m_cur == 0ULL || (u64)m_nxt == 0ULL || (u64)e_cur == 0ULL ||
      (u64)e_nxt == 0ULL || (u64)tr == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < cnt) {
    ca_init(&e_cur[i]);
    ca_init(&e_nxt[i]);
    i = i + 1ULL;
  }
  m_cur->entries = e_cur;
  m_cur->r = n;
  m_cur->c = n;
  m_nxt->entries = e_nxt;
  m_nxt->r = n;
  m_nxt->c = n;
  if (ca_mat_set(ctx, m_cur, mat) == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, &cp->coeffs[n]);
  if (ca_mat_trace(ctx, tr, m_cur) == 0ULL || ca_neg(ctx, &cp->coeffs[n - 1ULL], tr) == 0ULL) {
    return 0ULL;
  }
  ulong k = 2ULL;
  while (k <= n) {
    i = 0ULL;
    while (i < n) {
      if (ca_add(ctx, &m_cur->entries[i * n + i],
                 &m_cur->entries[i * n + i], &cp->coeffs[n - k + 1ULL]) == 0ULL) {
        return 0ULL;
      }
      i = i + 1ULL;
    }
    if (ca_mat_mul(ctx, m_nxt, mat, m_cur) == 0ULL ||
        ca_mat_trace(ctx, tr, m_nxt) == 0ULL ||
        ca_neg(ctx, tr, tr) == 0ULL ||
        ca_div_si(ctx, &cp->coeffs[n - k], tr, (slong)k) == 0ULL) {
      return 0ULL;
    }
    ca_mat_t *sw = m_cur;
    m_cur = m_nxt;
    m_nxt = sw;
    k = k + 1ULL;
  }
  cp->length = n + 1ULL;
  return 1ULL;
}

/* Upstream src/ca_mat/eigenvalues.c (hilbert_matrix.c):
   computes eigenvalues of a rational square matrix via fmpq_mat_charpoly + certified Sturm/IVT
   real root isolation (qqbar_roots_fmpq_poly_real_cert) and lifts them into a single shared
   monic triangular Vieta Groebner field when n <= ctx->vieta_limit! */
u64 ca_mat_eigenvalues(ca_ctx_t *ctx, ca_t *eigs_out, ulong *count_out, const ca_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  ulong n = mat->r;
  if (n == 0ULL) {
    *count_out = 0ULL;
    return 1ULL;
  }
  if (ca_mat_is_fmpq(mat) == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  fmpq_mat_t *qm = (fmpq_mat_t *)ca_field_arena_alloc(arena, sizeof(fmpq_mat_t));
  fmpq_poly_t *qp = (fmpq_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpq_poly_t));
  qqbar_t *qroots = (qqbar_t *)ca_field_arena_alloc(arena, n * sizeof(qqbar_t));
  QqbarIsoInterval *ivals =
    (QqbarIsoInterval *)ca_field_arena_alloc(arena, n * sizeof(QqbarIsoInterval));
  ulong *eidxs = (ulong *)ca_field_arena_alloc(arena, n * 8ULL);
  ulong *fslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)qm == 0ULL || (u64)qp == 0ULL || (u64)qroots == 0ULL ||
      (u64)ivals == 0ULL || (u64)eidxs == 0ULL || (u64)fslot == 0ULL) {
    return 0ULL;
  }
  qp->coeffs = (u64 *)0ULL;
  qp->den = BI_ONE;
  qp->length = 0ULL;
  qp->alloc = 0ULL;
  ulong ki = 0ULL;
  while (ki < n) {
    qqbar_init(&qroots[ki]);
    ki = ki + 1ULL;
  }
  if (ca_mat_to_fmpq_mat(ctx, qm, mat) == 0ULL ||
      fmpq_mat_charpoly(ctx->poly, qp, qm) == 0ULL) {
    return 0ULL;
  }
  ulong rcnt = qqbar_roots_fmpq_poly_real_cert(ctx->qctx, qroots, ivals, qp);
  if (rcnt != n) {
    rcnt = qqbar_roots_fmpq_poly(ctx->qctx, qroots, qp);
  }
  if (rcnt == QQBAR_ERR_COUNT) {
    return 0ULL;
  }
  if (rcnt == n && n >= 2ULL && n <= ctx->vieta_limit) {
    ulong k = 0ULL;
    while (k < n) {
      if (ca_ctx_ext_find_or_add_qqbar(ctx, &eidxs[k], &qroots[k]) == 0ULL) {
        return 0ULL;
      }
      k = k + 1ULL;
    }
    if (ca_field_build_ideal_vieta(ctx, fslot, qp, eidxs, n) == 0ULL) {
      return 0ULL;
    }
    ulong fidx = *fslot;
    u64 D = qp->den;
    k = 0ULL;
    while (k < n) {
      ca_t *ek = &eigs_out[k];
      ca_init(ek);
      ek->field_idx = fidx;
      ek->mq.num.nvars = n;
      ek->mq.den.nvars = n;
      if (fmpz_mpoly_fit_length(arena, &ek->mq.num, 1ULL) == 0ULL ||
          fmpz_mpoly_fit_length(arena, &ek->mq.den, 1ULL) == 0ULL) {
        return 0ULL;
      }
      ek->mq.num.coeffs[0ULL] = BI_ONE;
      ek->mq.den.coeffs[0ULL] = D;
      ulong v = 0ULL;
      while (v < n) {
        ek->mq.num.exps[v] = (v == k) ? 1u : 0u;
        ek->mq.den.exps[v] = 0u;
        v = v + 1ULL;
      }
      ek->mq.num.length = 1ULL;
      ek->mq.den.length = 1ULL;
      if (fmpz_mpoly_q_canonicalise(ctx->poly, &ek->mq) == 0ULL) {
        return 0ULL;
      }
      k = k + 1ULL;
    }
    *count_out = n;
    return 1ULL;
  }
  ulong k = 0ULL;
  while (k < rcnt) {
    if (ca_set_qqbar(ctx, &eigs_out[k], &qroots[k]) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  *count_out = rcnt;
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Flint.Src.CaMat
