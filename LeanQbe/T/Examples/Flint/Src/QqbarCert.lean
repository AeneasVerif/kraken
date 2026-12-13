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
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# Error-Distinguished Certified `qqbar` Predicates & `ℤ[x]` Real-Root Wrapper
(`Flint/Src/QqbarCert.lean`)

Leaf C0 module on top of `Flint/Src/QqbarRoots.lean` providing OOM-distinguished (`-2` on
allocation failure or precision exhaustion) algebraic comparisons and direct `fmpz_poly_t`
real-root isolation for downstream verified CAD / B-Rep kernels:
* `qqbar_is_real_cert` (`1` real, `0` non-real, `-2` OOM/uncertified)
* `qqbar_equal_cert` (`1` equal, `0` distinct, `-2` OOM/uncertified)
* `qqbar_cmp_part_cert`, `qqbar_cmp_re_cert`, `qqbar_cmp_im_cert` (`-1`/`0`/`+1`, `-2` OOM)
* `qqbar_cmp_root_order_cert` (non-vacuous strict total root order, `-2` OOM)
* `qqbar_roots_fmpz_poly_real_cert` (direct `ℤ[x]` strictly-sorted IVT real-root isolation).

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 4` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.QqbarCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.QqbarRoots

@[expose] public section

flint_c0! flintQqbarCert "
#include \"flint_qqbar_types.h\"

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern void arb_zero(arb_t *x);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern fmpq_poly_t *qqbar_alloc_qp(FlintArena *arena, u64 cap);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);
extern ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern ulong qqbar_part_equal_exact(QqbarCtx *ctx, const qqbar_t *x,
                                    const qqbar_t *y, ulong is_im);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out,
                                             const fmpq_poly_t *p);

/* Error-distinguished exact realness test: 1 (Im == 0), 0 (Im != 0), -2 (OOM/uncertified). */
i64 qqbar_is_real_cert(QqbarCtx *ctx, const qqbar_t *x) {
  if (qqbar_is_real(ctx, x) != 0ULL) {
    return 1;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  arb_t *z0 = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
  i64 res = -2;
  if ((u64)zw != 0ULL && (u64)z0 != 0ULL) {
    acb_set(zw, &x->enclosure);
    arb_zero(z0);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (arb_gt(ac, &zw->imag, z0) != 0ULL || arb_lt(ac, &zw->imag, z0) != 0ULL) {
        res = 0;
        break;
      }
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return res;
}

/* Error-distinguished exact algebraic equality: 1 (x == y), 0 (x != y), -2 (OOM/uncertified). */
i64 qqbar_equal_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  if (x == y) {
    return 1;
  }
  if (qqbar_equal(ctx, x, y) != 0ULL) {
    return 1;
  }
  ArbCtx *ac = ctx->arb;
  if (acb_overlaps(ac, &x->enclosure, &y->enclosure) == 0ULL) {
    return 0;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  i64 res = -2;
  if ((u64)zw != 0ULL) {
    acb_set(zw, &x->enclosure);
    acb_set(zw + 1, &y->enclosure);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
          qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
        break;
      }
      if (acb_overlaps(ac, zw, zw + 1) == 0ULL) {
        res = 0;
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return res;
}

/* Error-distinguished Re (is_im == 0) / Im (is_im != 0) comparison: -1, 0, +1, or -2 (OOM). */
i64 qqbar_cmp_part_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y, ulong is_im) {
  ArbCtx *ac = ctx->arb;
  const arb_t *ax = (is_im == 0ULL) ? &x->enclosure.real : &x->enclosure.imag;
  const arb_t *ay = (is_im == 0ULL) ? &y->enclosure.real : &y->enclosure.imag;
  if (arb_lt(ac, ax, ay) != 0ULL) {
    return -1;
  }
  if (arb_gt(ac, ax, ay) != 0ULL) {
    return 1;
  }
  if (is_im != 0ULL && qqbar_is_real(ctx, x) != 0ULL && qqbar_is_real(ctx, y) != 0ULL) {
    return 0;
  }
  if (qqbar_equal(ctx, x, y) != 0ULL) {
    return 0;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  i64 cmp = -2;
  if ((u64)zw != 0ULL) {
    acb_set(zw, &x->enclosure);
    acb_set(zw + 1, &y->enclosure);
    ulong checked_eq = 0ULL;
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
          qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
        break;
      }
      arb_t *px = (is_im == 0ULL) ? &zw[0ULL].real : &zw[0ULL].imag;
      arb_t *py = (is_im == 0ULL) ? &zw[1ULL].real : &zw[1ULL].imag;
      if (arb_lt(ac, px, py) != 0ULL) {
        cmp = -1;
        break;
      }
      if (arb_gt(ac, px, py) != 0ULL) {
        cmp = 1;
        break;
      }
      if (checked_eq == 0ULL && prec >= 256ULL) {
        checked_eq = 1ULL;
        if (qqbar_part_equal_exact(ctx, x, y, is_im) != 0ULL) {
          cmp = 0;
          break;
        }
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return cmp;
}

/* Error-distinguished exact Re(x) vs Re(y): -1, 0, +1, or -2 (OOM/uncertified). */
i64 qqbar_cmp_re_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  return qqbar_cmp_part_cert(ctx, x, y, 0ULL);
}

/* Error-distinguished exact Im(x) vs Im(y): -1, 0, +1, or -2 (OOM/uncertified). */
i64 qqbar_cmp_im_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  return qqbar_cmp_part_cert(ctx, x, y, 1ULL);
}

/* Error-distinguished strict root order: real (Re desc), non-real (Re desc, |Im| asc, Im desc).
   Returns -1 (x < y), 0 (x == y), +1 (y < x), or -2 (OOM/uncertified). */
i64 qqbar_cmp_root_order_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  i64 rx = qqbar_is_real_cert(ctx, x);
  if (rx < 0) {
    return -2;
  }
  i64 ry = qqbar_is_real_cert(ctx, y);
  if (ry < 0) {
    return -2;
  }
  if (rx != ry) {
    return (rx != 0) ? -1 : 1;
  }
  i64 cr = qqbar_cmp_re_cert(ctx, x, y);
  if (cr == -2) {
    return -2;
  }
  if (cr != 0) {
    return 0 - cr;
  }
  if (rx != 0) {
    return 0;
  }
  i64 eq = qqbar_equal_cert(ctx, x, y);
  if (eq == 1) {
    return 0;
  }
  if (eq < 0) {
    return -2;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  i64 cmp_abs_im = -2;
  if ((u64)zw != 0ULL && (u64)aw != 0ULL) {
    acb_set(zw, &x->enclosure);
    acb_set(zw + 1, &y->enclosure);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (arb_abs(ac->pool, aw, &zw[0ULL].imag) == 0ULL ||
          arb_abs(ac->pool, aw + 1, &zw[1ULL].imag) == 0ULL) {
        break;
      }
      if (arb_lt(ac, aw, aw + 1) != 0ULL) {
        cmp_abs_im = -1;
        break;
      }
      if (arb_gt(ac, aw, aw + 1) != 0ULL) {
        cmp_abs_im = 1;
        break;
      }
      if (prec >= 256ULL) {
        FlintArena *arena = ctx->poly->arena;
        u64 saved_top = arena->top;
        qqbar_t *cy = (qqbar_t *)fmpz_poly_arena_alloc(arena, sizeof(qqbar_t));
        ulong is_conj = 0ULL;
        if ((u64)cy != 0ULL) {
          qqbar_init(cy);
          if (qqbar_conj(ctx, cy, y) != 0ULL && qqbar_equal(ctx, x, cy) != 0ULL) {
            is_conj = 1ULL;
          }
        }
        arena->top = saved_top;
        if (is_conj != 0ULL) {
          cmp_abs_im = 0;
          break;
        }
      }
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
          qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (cmp_abs_im == -2) {
    return -2;
  }
  if (cmp_abs_im != 0) {
    return cmp_abs_im;
  }
  i64 ci = qqbar_cmp_im_cert(ctx, x, y);
  if (ci == -2) {
    return -2;
  }
  return 0 - ci;
}

/* Direct Z[x] real-root isolation in strictly ascending real order (QQBAR_ERR_COUNT on error). */
ulong qqbar_roots_fmpz_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                      QqbarIsoInterval *ivals_out, const fmpz_poly_t *p) {
  if (p->length == 0ULL) {
    return QQBAR_ERR_COUNT;
  }
  if (p->length == 1ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  fmpq_poly_t *qp = qqbar_alloc_qp(arena, p->length);
  if ((u64)qp == 0ULL) {
    return QQBAR_ERR_COUNT;
  }
  u64 i = 0ULL;
  while (i < p->length) {
    qp->coeffs[i] = p->coeffs[i];
    i = i + 1ULL;
  }
  qp->den = BI_ONE;
  qp->length = p->length;
  return qqbar_roots_fmpq_poly_real_cert(ctx, roots_out, ivals_out, qp);
}
"

/-- Closed self-contained `333`-function `qqbar_cert` QBE module (`326` `flintQqbarRootsMod` +
`7` error-distinguished certified comparison & `ℤ[x]` real-root functions; `0` externs, `0` exits,
strictly acyclic). -/
def flintQqbarCertMod : Module :=
  ⟨flintQqbarRootsMod.fns ++ flintQqbarCert_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.QqbarCert
