/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `fmpq_mat` Core in Extended C0 (`Flint/Src/FmpqMat.lean`)

High-fidelity port of upstream FLINT 3 `src/fmpq_mat/` over `Std.BigNum` (`BiPool`, `BigRat`)
and caller-supplied `FlintArena`:
* Constructors & predicates: `fmpq_mat_zero`, `fmpq_mat_one`, `fmpq_mat_set`, `fmpq_mat_equal`,
  `fmpq_mat_hilbert` (`H_{i,j} = 1 / (i + j + 1)`, powering upstream `hilbert_matrix.c`)
* Exact linear algebra over `Q`: `fmpq_mat_mul`, `fmpq_mat_trace`, `fmpq_mat_det` (exact
  Gaussian elimination with pivoting over `BigRat`), `fmpq_mat_charpoly` (branch-free exact
  Faddeev-LeVerrier characteristic polynomial `chi_A(x) = det(xI - A)` into `fmpq_poly_t`).

Strictly acyclic, `0` externs other than `bi_*`/`br_*`, `0` exits, `0` `malloc`, `<= 4` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.FmpqMat

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintFmpqMat "
#include \"flint_poly_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);

/* Bump allocator (8-byte aligned) in caller-supplied FlintArena. */
// -- intentional deviation: replaces flint_malloc/flint_free in zero-malloc C0.
u8 *fmpq_mat_arena_alloc(FlintArena *arena, u64 bytes) {
  if (bytes == 0ULL) {
    bytes = 8ULL;
  }
  u64 rem = arena->cap - arena->top;
  if (bytes > rem) {
    return (u8 *)0ULL;
  }
  u64 aligned = (bytes + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (aligned < bytes || aligned > rem) {
    return (u8 *)0ULL;
  }
  u8 *ptr = arena->buf + arena->top;
  arena->top = arena->top + aligned;
  return ptr;
}

/* Helper: ensure fmpq_poly_t output has capacity >= len. */
u64 fmpq_mat_poly_fit_length(FlintArena *arena, fmpq_poly_t *p, u64 len) {
  if (p->alloc >= len) {
    return 1ULL;
  }
  if (len > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 *nbuf = (u64 *)fmpq_mat_arena_alloc(arena, len * 8ULL);
  if ((u64)nbuf == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < p->length) {
    nbuf[i] = p->coeffs[i];
    i = i + 1ULL;
  }
  p->coeffs = nbuf;
  p->alloc = len;
  return 1ULL;
}

/* Helper: canonicalise an fmpq_poly_t (den > 0, gcd(content, den) == 1). */
u64 fmpq_mat_poly_canonicalise(BiPool *pool, fmpq_poly_t *p) {
  u64 len = p->length;
  while (len > 0ULL && p->coeffs[len - 1ULL] == BI_ZERO) {
    len = len - 1ULL;
  }
  p->length = len;
  if (p->den == BI_ZERO) {
    return 0ULL;
  }
  if (len == 0ULL) {
    p->den = BI_ONE;
    return 1ULL;
  }
  if (bi_is_neg(pool, p->den) != 0ULL) {
    u64 nd = bi_neg(pool, p->den);
    if (nd == BI_OOM) {
      return 0ULL;
    }
    p->den = nd;
    u64 i = 0ULL;
    while (i < len) {
      u64 ci = bi_neg(pool, p->coeffs[i]);
      if (ci == BI_OOM) {
        return 0ULL;
      }
      p->coeffs[i] = ci;
      i = i + 1ULL;
    }
  }
  if (p->den == BI_ONE) {
    return 1ULL;
  }
  u64 g = p->den;
  u64 i = 0ULL;
  while (i < len) {
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      g = bi_gcd(pool, g, ci);
      if (g == BI_OOM) {
        return 0ULL;
      }
      if (g == BI_ONE) {
        return 1ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 nd = bi_divmod(pool, p->den, g, (u64 *)0ULL);
  if (nd == BI_OOM) {
    return 0ULL;
  }
  p->den = nd;
  i = 0ULL;
  while (i < len) {
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      u64 q = bi_divmod(pool, ci, g, (u64 *)0ULL);
      if (q == BI_OOM) {
        return 0ULL;
      }
      p->coeffs[i] = q;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpq_mat/zero.c: fill mat with 0/1. */
void fmpq_mat_zero(fmpq_mat_t *mat) {
  u64 n = mat->r * mat->c;
  u64 i = 0ULL;
  while (i < n) {
    mat->entries[i].num = BI_ZERO;
    mat->entries[i].den = BI_ONE;
    i = i + 1ULL;
  }
}

/* Upstream src/fmpq_mat/one.c: set mat to identity matrix (1 on main diagonal, 0 elsewhere). */
void fmpq_mat_one(fmpq_mat_t *mat) {
  u64 r = mat->r;
  u64 c = mat->c;
  u64 i = 0ULL;
  while (i < r) {
    u64 j = 0ULL;
    while (j < c) {
      u64 idx = i * c + j;
      mat->entries[idx].num = (i == j) ? BI_ONE : BI_ZERO;
      mat->entries[idx].den = BI_ONE;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
}

/* Upstream src/fmpq_mat/set.c: copy mat into res (requires matching dimensions). */
u64 fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat) {
  if (res->r != mat->r || res->c != mat->c) {
    return 0ULL;
  }
  if (res == mat) {
    return 1ULL;
  }
  u64 n = mat->r * mat->c;
  u64 i = 0ULL;
  while (i < n) {
    res->entries[i].num = mat->entries[i].num;
    res->entries[i].den = mat->entries[i].den;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpq_mat/equal.c: exact canonical matrix equality. */
u64 fmpq_mat_equal(BiPool *pool, const fmpq_mat_t *a, const fmpq_mat_t *b) {
  if (a->r != b->r || a->c != b->c) {
    return 0ULL;
  }
  u64 n = a->r * a->c;
  u64 i = 0ULL;
  while (i < n) {
    if (bi_cmp(pool, a->entries[i].num, b->entries[i].num) != 0 ||
        bi_cmp(pool, a->entries[i].den, b->entries[i].den) != 0) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpq_mat/hilbert_matrix.c: fill H_{i,j} = 1 / (i + j + 1). */
u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat) {
  u64 r = mat->r;
  u64 c = mat->c;
  u64 i = 0ULL;
  while (i < r) {
    u64 j = 0ULL;
    while (j < c) {
      u64 d = bi_from_i64(pool, (i64)(i + j + 1ULL));
      if (d == BI_OOM) {
        return 0ULL;
      }
      u64 idx = i * c + j;
      mat->entries[idx].num = BI_ONE;
      mat->entries[idx].den = d;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpq_mat/mul.c: exact matrix product res = a * b (aliasing-safe). */
u64 fmpq_mat_mul(FlintPolyCtx *ctx, fmpq_mat_t *res,
                 const fmpq_mat_t *a, const fmpq_mat_t *b) {
  u64 r = a->r;
  u64 k = a->c;
  u64 c = b->c;
  if (k != b->r || res->r != r || res->c != c) {
    return 0ULL;
  }
  if (r == 0ULL || c == 0ULL) {
    return 1ULL;
  }
  if (r > 0x00FFFFFFULL || c > 0x00FFFFFFULL) {
    return 0ULL;
  }
  u64 out_cnt = r * c;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  BigRat *tmp = (BigRat *)fmpq_mat_arena_alloc(arena, out_cnt * sizeof(BigRat));
  BigRat *acc = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  BigRat *prod = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  if ((u64)tmp == 0ULL || (u64)acc == 0ULL || (u64)prod == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < r) {
    u64 j = 0ULL;
    while (j < c) {
      acc->num = BI_ZERO;
      acc->den = BI_ONE;
      u64 t = 0ULL;
      while (t < k) {
        BigRat *ae = &a->entries[i * k + t];
        BigRat *be = &b->entries[t * c + j];
        if (ae->num != BI_ZERO && be->num != BI_ZERO) {
          if (br_mul(pool, prod, ae, be) == 0ULL ||
              br_add(pool, acc, acc, prod) == 0ULL) {
            arena->top = saved_top;
            return 0ULL;
          }
        }
        t = t + 1ULL;
      }
      u64 idx = i * c + j;
      tmp[idx].num = acc->num;
      tmp[idx].den = acc->den;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < out_cnt) {
    res->entries[i].num = tmp[i].num;
    res->entries[i].den = tmp[i].den;
    i = i + 1ULL;
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Upstream src/fmpq_mat/trace.c: exact trace tr(mat) = sum_i mat[i, i]. */
u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  u64 n = mat->r;
  if (n == 0ULL) {
    res->num = BI_ZERO;
    res->den = BI_ONE;
    return 1ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  BigRat *acc = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  if ((u64)acc == 0ULL) {
    return 0ULL;
  }
  acc->num = BI_ZERO;
  acc->den = BI_ONE;
  u64 i = 0ULL;
  while (i < n) {
    if (br_add(pool, acc, acc, &mat->entries[i * n + i]) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    i = i + 1ULL;
  }
  res->num = acc->num;
  res->den = acc->den;
  arena->top = saved_top;
  return 1ULL;
}

/* Upstream src/fmpq_mat/det.c: exact determinant via Gaussian elimination over BigRat. */
u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  u64 n = mat->r;
  if (n == 0ULL) {
    det->num = BI_ONE;
    det->den = BI_ONE;
    return 1ULL;
  }
  if (n == 1ULL) {
    det->num = mat->entries[0ULL].num;
    det->den = mat->entries[0ULL].den;
    return 1ULL;
  }
  if (n > 0x00FFFFFFULL) {
    return 0ULL;
  }
  u64 cnt = n * n;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  BigRat *m = (BigRat *)fmpq_mat_arena_alloc(arena, cnt * sizeof(BigRat));
  BigRat *acc = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  BigRat *fac = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  BigRat *prod = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  if ((u64)m == 0ULL || (u64)acc == 0ULL || (u64)fac == 0ULL || (u64)prod == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < cnt) {
    m[i].num = mat->entries[i].num;
    m[i].den = mat->entries[i].den;
    i = i + 1ULL;
  }
  acc->num = BI_ONE;
  acc->den = BI_ONE;
  u64 neg_sign = 0ULL;
  u64 col = 0ULL;
  while (col < n) {
    u64 piv = col;
    while (piv < n && m[piv * n + col].num == BI_ZERO) {
      piv = piv + 1ULL;
    }
    if (piv == n) {
      det->num = BI_ZERO;
      det->den = BI_ONE;
      arena->top = saved_top;
      return 1ULL;
    }
    if (piv != col) {
      u64 k = col;
      while (k < n) {
        u64 a_idx = col * n + k;
        u64 b_idx = piv * n + k;
        u64 tn = m[a_idx].num;
        u64 td = m[a_idx].den;
        m[a_idx].num = m[b_idx].num;
        m[a_idx].den = m[b_idx].den;
        m[b_idx].num = tn;
        m[b_idx].den = td;
        k = k + 1ULL;
      }
      neg_sign = neg_sign ^ 1ULL;
    }
    BigRat *piv_el = &m[col * n + col];
    if (br_mul(pool, acc, acc, piv_el) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    u64 row = col + 1ULL;
    while (row < n) {
      BigRat *el = &m[row * n + col];
      if (el->num != BI_ZERO) {
        if (br_div(pool, fac, el, piv_el) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        el->num = BI_ZERO;
        el->den = BI_ONE;
        u64 k = col + 1ULL;
        while (k < n) {
          BigRat *pk = &m[col * n + k];
          if (pk->num != BI_ZERO) {
            BigRat *rk = &m[row * n + k];
            if (br_mul(pool, prod, fac, pk) == 0ULL ||
                br_sub(pool, rk, rk, prod) == 0ULL) {
              arena->top = saved_top;
              return 0ULL;
            }
          }
          k = k + 1ULL;
        }
      }
      row = row + 1ULL;
    }
    col = col + 1ULL;
  }
  if (neg_sign != 0ULL) {
    u64 nn = bi_neg(pool, acc->num);
    if (nn == BI_OOM) {
      arena->top = saved_top;
      return 0ULL;
    }
    acc->num = nn;
  }
  det->num = acc->num;
  det->den = acc->den;
  arena->top = saved_top;
  return 1ULL;
}

/* Upstream src/fmpq_mat/charpoly.c: exact Faddeev-LeVerrier chi_A(x) = det(xI - A). */
// -- intentional deviation: uses branch-free Faddeev-LeVerrier over BigRat (zero pivoting
// -- edge cases, exact over Q) rather than Hessenberg/Danilevsky reduction.
u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat) {
  if (mat->r != mat->c) {
    return 0ULL;
  }
  u64 n = mat->r;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  if (fmpq_mat_poly_fit_length(arena, cp, n + 1ULL) == 0ULL) {
    return 0ULL;
  }
  if (n == 0ULL) {
    cp->coeffs[0ULL] = BI_ONE;
    cp->den = BI_ONE;
    cp->length = 1ULL;
    return 1ULL;
  }
  if (n > 0x00FFFFFFULL) {
    return 0ULL;
  }
  u64 cnt = n * n;
  u64 saved_top = arena->top;
  fmpq_mat_t *m_cur = (fmpq_mat_t *)fmpq_mat_arena_alloc(arena, sizeof(fmpq_mat_t));
  fmpq_mat_t *m_nxt = (fmpq_mat_t *)fmpq_mat_arena_alloc(arena, sizeof(fmpq_mat_t));
  BigRat *e_cur = (BigRat *)fmpq_mat_arena_alloc(arena, cnt * sizeof(BigRat));
  BigRat *e_nxt = (BigRat *)fmpq_mat_arena_alloc(arena, cnt * sizeof(BigRat));
  BigRat *c_arr = (BigRat *)fmpq_mat_arena_alloc(arena, (n + 1ULL) * sizeof(BigRat));
  BigRat *tr = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  BigRat *neg_inv_k = (BigRat *)fmpq_mat_arena_alloc(arena, sizeof(BigRat));
  if ((u64)m_cur == 0ULL || (u64)m_nxt == 0ULL || (u64)e_cur == 0ULL ||
      (u64)e_nxt == 0ULL || (u64)c_arr == 0ULL || (u64)tr == 0ULL ||
      (u64)neg_inv_k == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  m_cur->entries = e_cur;
  m_cur->r = n;
  m_cur->c = n;
  m_nxt->entries = e_nxt;
  m_nxt->r = n;
  m_nxt->c = n;
  if (fmpq_mat_set(m_cur, mat) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  c_arr[n].num = BI_ONE;
  c_arr[n].den = BI_ONE;
  if (fmpq_mat_trace(ctx, tr, m_cur) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 neg_tr = bi_neg(pool, tr->num);
  if (neg_tr == BI_OOM) {
    arena->top = saved_top;
    return 0ULL;
  }
  c_arr[n - 1ULL].num = neg_tr;
  c_arr[n - 1ULL].den = tr->den;
  u64 k = 2ULL;
  while (k <= n) {
    BigRat *ck_prev = &c_arr[n - k + 1ULL];
    if (ck_prev->num != BI_ZERO) {
      u64 i = 0ULL;
      while (i < n) {
        BigRat *diag = &m_cur->entries[i * n + i];
        if (br_add(pool, diag, diag, ck_prev) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        i = i + 1ULL;
      }
    }
    if (fmpq_mat_mul(ctx, m_nxt, mat, m_cur) == 0ULL ||
        fmpq_mat_trace(ctx, tr, m_nxt) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    u64 kh = bi_from_i64(pool, (i64)k);
    if (kh == BI_OOM) {
      arena->top = saved_top;
      return 0ULL;
    }
    neg_inv_k->num = BI_NEG_ONE;
    neg_inv_k->den = kh;
    if (br_mul(pool, &c_arr[n - k], tr, neg_inv_k) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    fmpq_mat_t *sw = m_cur;
    m_cur = m_nxt;
    m_nxt = sw;
    k = k + 1ULL;
  }
  u64 lcm_d = BI_ONE;
  u64 i = 0ULL;
  while (i <= n) {
    u64 di = c_arr[i].den;
    if (di != BI_ONE) {
      u64 g = bi_gcd(pool, lcm_d, di);
      if (g == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      u64 q = (g == BI_ONE) ? lcm_d : bi_divmod(pool, lcm_d, g, (u64 *)0ULL);
      if (q == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      lcm_d = bi_mul(pool, q, di);
      if (lcm_d == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i <= n) {
    u64 ni = c_arr[i].num;
    if (ni == BI_ZERO) {
      cp->coeffs[i] = BI_ZERO;
    } else {
      u64 di = c_arr[i].den;
      u64 scale = (di == lcm_d) ? BI_ONE : bi_divmod(pool, lcm_d, di, (u64 *)0ULL);
      if (scale == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      u64 scaled = bi_mul(pool, ni, scale);
      if (scaled == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      cp->coeffs[i] = scaled;
    }
    i = i + 1ULL;
  }
  cp->den = lcm_d;
  cp->length = n + 1ULL;
  u64 ok = fmpq_mat_poly_canonicalise(pool, cp);
  arena->top = saved_top;
  return ok;
}
"

/-- Self-contained `fmpq_mat` + `Std.BigNum` QBE module (`0` externs, `0` exits, acyclic). -/
def flintFmpqMatMod : Module := ⟨bigNumMod.fns ++ flintFmpqMat_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.FmpqMat
