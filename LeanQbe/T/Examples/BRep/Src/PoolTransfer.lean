/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified Cross-Pool Deep Transfer & Scratch Reset (`BRep/Src/PoolTransfer.lean`)

Solves `P0-1` (`BiPool` handle locality across segregated per-pair scratch and immutable
`BrepShell` pools) cleanly in Extended C0 (`<= 4` GPR args/fn, zero `malloc`, acyclic,
OOM-safe, dual-arch `Amd64` + `Arm64`):
* `brep_bi_transfer`: copies promoted `BigInt` limb slices `(idx + 1) << 1` across `BiPool`s
  (O(1) pass-through on inline 63-bit handles)
* `brep_br_transfer`, `brep_arf_transfer`, `brep_arb_transfer`, `brep_acb_transfer`
* `brep_zpoly_transfer`, `brep_qpoly_transfer`, `brep_mpoly_transfer`, `brep_qqbar_transfer`
* `brep_scr_reset`: O(1) rewind of `(scr_pool, scr_arena)` framing all `out_*` and input shells.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.PoolTransfer

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepPoolTransfer "
#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);

/* 1. Cross-pool BigInt handle deep transfer (O(1) on inline handles; O(n) on promoted). */
u64 brep_bi_transfer(BiPool *dst, const BiPool *src, u64 h) {
  if (h == BI_OOM) {
    return BI_OOM;
  }
  if ((h & 1ULL) == 1ULL) {
    return h;
  }
  u64 src_idx = (h >> 1ULL) - 1ULL;
  u64 *src_limbs = (u64 *)src->limbs;
  u64 hdr = src_limbs[src_idx];
  u64 n = hdr >> 1ULL;
  u64 words = n + 1ULL;
  u64 dst_len = dst->len;
  u64 dst_cap = dst->cap;
  if (words > dst_cap || dst_len > dst_cap - words) {
    return BI_OOM;
  }
  u64 *dst_limbs = (u64 *)dst->limbs;
  u64 i = 0ULL;
  while (i < words) {
    dst_limbs[dst_len + i] = src_limbs[src_idx + i];
    i = i + 1ULL;
  }
  dst->len = dst_len + words;
  return (dst_len + 1ULL) << 1ULL;
}

/* 2. Cross-pool BigRat transfer (returns 1 on success, 0 on OOM). */
u64 brep_br_transfer(BigRat *dst_r, BiPool *dst_p, const BigRat *src_r, const BiPool *src_p) {
  u64 num = brep_bi_transfer(dst_p, src_p, src_r->num);
  if (num == BI_OOM) {
    return BREP_ERR_OOM;
  }
  u64 den = brep_bi_transfer(dst_p, src_p, src_r->den);
  if (den == BI_OOM) {
    return BREP_ERR_OOM;
  }
  dst_r->num = num;
  dst_r->den = den;
  return BREP_OK;
}

/* 3. Cross-pool arf_t transfer (transfers finite mantissa BigInt handle). */
u64 brep_arf_transfer(arf_t *dst_a, BiPool *dst_p, const arf_t *src_a, const BiPool *src_p) {
  ulong spec = src_a->special;
  slong exp = src_a->exp;
  if (spec != ARF_SPECIAL_FINITE) {
    dst_a->mant = BI_ZERO;
    dst_a->exp = exp;
    dst_a->special = spec;
    return BREP_OK;
  }
  u64 m = brep_bi_transfer(dst_p, src_p, src_a->mant);
  if (m == BI_OOM) {
    return BREP_ERR_OOM;
  }
  dst_a->mant = m;
  dst_a->exp = exp;
  dst_a->special = ARF_SPECIAL_FINITE;
  return BREP_OK;
}

/* 4. Cross-pool arb_t transfer (arf_t midpoint + raw mag_t radius). */
u64 brep_arb_transfer(arb_t *dst_a, BiPool *dst_p, const arb_t *src_a, const BiPool *src_p) {
  if (brep_arf_transfer(&dst_a->mid, dst_p, &src_a->mid, src_p) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  dst_a->rad.man = src_a->rad.man;
  dst_a->rad.exp = src_a->rad.exp;
  return BREP_OK;
}

/* 5. Cross-pool acb_t transfer (real + imag arb_t enclosures). */
u64 brep_acb_transfer(acb_t *dst_c, BiPool *dst_p, const acb_t *src_c, const BiPool *src_p) {
  if (brep_arb_transfer(&dst_c->real, dst_p, &src_c->real, src_p) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  if (brep_arb_transfer(&dst_c->imag, dst_p, &src_c->imag, src_p) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  return BREP_OK;
}

/* 6. Cross-pool fmpz_poly_t transfer into dst_ctx->(pool, arena). */
u64 brep_zpoly_transfer(FlintPolyCtx *dst_ctx, fmpz_poly_t *dst_p,
                        const BiPool *src_pool, const fmpz_poly_t *src_p) {
  u64 len = src_p->length;
  if (len == 0ULL) {
    dst_p->coeffs = (u64 *)0ULL;
    dst_p->length = 0ULL;
    dst_p->alloc = 0ULL;
    return BREP_OK;
  }
  if (len > 0x0FFFFFFFFFFFFFFFULL) {
    return BREP_ERR_OOM;
  }
  u64 *nbuf = (u64 *)fmpz_poly_arena_alloc(dst_ctx->arena, len * 8ULL);
  if ((u64)nbuf == 0ULL) {
    return BREP_ERR_OOM;
  }
  BiPool *dp = dst_ctx->pool;
  u64 *sc = src_p->coeffs;
  u64 i = 0ULL;
  while (i < len) {
    u64 ch = brep_bi_transfer(dp, src_pool, sc[i]);
    if (ch == BI_OOM) {
      return BREP_ERR_OOM;
    }
    nbuf[i] = ch;
    i = i + 1ULL;
  }
  dst_p->coeffs = nbuf;
  dst_p->length = len;
  dst_p->alloc = len;
  return BREP_OK;
}

/* 7. Cross-pool fmpq_poly_t transfer into dst_ctx->(pool, arena). */
u64 brep_qpoly_transfer(FlintPolyCtx *dst_ctx, fmpq_poly_t *dst_p,
                        const BiPool *src_pool, const fmpq_poly_t *src_p) {
  u64 len = src_p->length;
  if (len == 0ULL) {
    dst_p->coeffs = (u64 *)0ULL;
    dst_p->den = BI_ONE;
    dst_p->length = 0ULL;
    dst_p->alloc = 0ULL;
    return BREP_OK;
  }
  if (len > 0x0FFFFFFFFFFFFFFFULL) {
    return BREP_ERR_OOM;
  }
  u64 *nbuf = (u64 *)fmpz_poly_arena_alloc(dst_ctx->arena, len * 8ULL);
  if ((u64)nbuf == 0ULL) {
    return BREP_ERR_OOM;
  }
  BiPool *dp = dst_ctx->pool;
  u64 den = brep_bi_transfer(dp, src_pool, src_p->den);
  if (den == BI_OOM) {
    return BREP_ERR_OOM;
  }
  u64 *sc = src_p->coeffs;
  u64 i = 0ULL;
  while (i < len) {
    u64 ch = brep_bi_transfer(dp, src_pool, sc[i]);
    if (ch == BI_OOM) {
      return BREP_ERR_OOM;
    }
    nbuf[i] = ch;
    i = i + 1ULL;
  }
  dst_p->coeffs = nbuf;
  dst_p->den = den;
  dst_p->length = len;
  dst_p->alloc = len;
  return BREP_OK;
}

/* 8. Cross-pool fmpz_mpoly_t transfer into dst_ctx->(pool, arena). */
u64 brep_mpoly_transfer(FlintPolyCtx *dst_ctx, fmpz_mpoly_t *dst_m,
                        const BiPool *src_pool, const fmpz_mpoly_t *src_m) {
  u64 len = src_m->length;
  u64 nv = src_m->nvars;
  if (len == 0ULL) {
    dst_m->coeffs = (u64 *)0ULL;
    dst_m->exps = (u32 *)0ULL;
    dst_m->length = 0ULL;
    dst_m->alloc = 0ULL;
    dst_m->nvars = nv;
    return BREP_OK;
  }
  if (len > 0x0FFFFFFFULL || nv > 0x0FFFFFFFULL) {
    return BREP_ERR_OOM;
  }
  u64 *cbuf = (u64 *)fmpz_poly_arena_alloc(dst_ctx->arena, len * 8ULL);
  if ((u64)cbuf == 0ULL) {
    return BREP_ERR_OOM;
  }
  u64 ecount = len * nv;
  u32 *ebuf = (u32 *)0ULL;
  if (ecount > 0ULL) {
    ebuf = (u32 *)fmpz_poly_arena_alloc(dst_ctx->arena, ecount * 4ULL);
    if ((u64)ebuf == 0ULL) {
      return BREP_ERR_OOM;
    }
  }
  BiPool *dp = dst_ctx->pool;
  u64 *sc = src_m->coeffs;
  u64 i = 0ULL;
  while (i < len) {
    u64 ch = brep_bi_transfer(dp, src_pool, sc[i]);
    if (ch == BI_OOM) {
      return BREP_ERR_OOM;
    }
    cbuf[i] = ch;
    i = i + 1ULL;
  }
  u32 *se = src_m->exps;
  u64 j = 0ULL;
  while (j < ecount) {
    ebuf[j] = se[j];
    j = j + 1ULL;
  }
  dst_m->coeffs = cbuf;
  dst_m->exps = ebuf;
  dst_m->length = len;
  dst_m->alloc = len;
  dst_m->nvars = nv;
  return BREP_OK;
}

/* 9. Cross-pool qqbar_t transfer (primitive fmpz_poly_t + isolating acb_t enclosure). */
u64 brep_qqbar_transfer(FlintPolyCtx *dst_ctx, qqbar_t *dst_q,
                        const BiPool *src_pool, const qqbar_t *src_q) {
  if (brep_zpoly_transfer(dst_ctx, &dst_q->poly, src_pool, &src_q->poly) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  if (brep_acb_transfer(&dst_q->enclosure, dst_ctx->pool,
                        &src_q->enclosure, src_pool) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  return BREP_OK;
}

/* 10. O(1) scratch pool + arena rewind between SSI/CCI pairs. */
void brep_scr_reset(BiPool *scr_pool, FlintArena *scr_arena) {
  scr_pool->len = 0ULL;
  scr_arena->top = 0ULL;
}
"

end

end LeanQbe.T.Examples.BRep.Src.PoolTransfer
