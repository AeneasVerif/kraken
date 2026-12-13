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
public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Src.Acb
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
# FLINT / Calcium `ca_ext` & `ca_field` Engine in Extended C0 (`Flint/Src/CaField.lean`)

High-fidelity port of upstream FLINT 3 / Calcium `src/ca_ext/` and `src/ca_field/`:
* Context & element management: `ca_ctx_init`, `ca_ctx_set_option`, `ca_init`, `ca_copy_struct`,
  `ca_structural_equal`
* Canonical deduplicated extension cache: `ca_ctx_ext_find_or_add_const` (`PI`, `LOG2`),
  `ca_ctx_ext_find_or_add_qqbar`, `ca_ctx_ext_find_or_add_unary` (`EXP`, `LOG`, `SQRT`)
* Field construction, ideal builders, & field joining: `ca_ctx_field_qq`,
  `ca_ctx_field_nf_from_ext`, `ca_ctx_field_mpoly_from_exts` (descending `ext_idx` order so every
  algebraic/radical tower forms a monic triangular reduced lex Gröbner basis),
  `ca_field_build_ideal_vieta` (closed-form monic scaled divided-difference Vieta lex GB for
  `hilbert_matrix.c`), `ca_reduce_in_field`, `ca_lift_to_field`, `ca_field_join`
* Certified iterative `acb_t` enclosure evaluation (`0` recursion, Krawczyk Newton refinement for
  `CA_EXT_QQBAR`): `ca_field_eval_ext_acb`, `ca_eval_acb`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.CaField

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! flintCaField "
#include \"flint_ca_types.h\"

/* BigNum externs */
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);

/* FmpzPoly / FmpqPoly / FmpzMpoly externs */
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);
extern void fmpq_poly_zero(fmpq_poly_t *p);
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_make_monic(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_set(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul_term(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                               const fmpz_mpoly_t *a, u64 coeff, const u32 *exp);
extern u64 fmpz_mpoly_divrem_ideal_monic(FlintPolyCtx *ctx, fmpz_mpoly_t *q, fmpz_mpoly_t *r,
                                         const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens,
                                         ulong ngens);
extern u64 fmpz_mpoly_q_set(FlintArena *arena, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a);
extern u64 fmpz_mpoly_q_canonicalise(FlintPolyCtx *ctx, fmpz_mpoly_q_t *x);

/* Arb / Acb externs */
extern void mag_zero(mag_t *x);
extern void arb_zero(arb_t *x);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_const_log2(ArbCtx *ctx, arb_t *res, ulong prec);
extern void acb_zero(acb_t *z);
extern void acb_one(acb_t *z);
extern void acb_indeterminate(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern ulong acb_is_real(const acb_t *z);
extern u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul_arb(ArbCtx *ctx, acb_t *res, const acb_t *x, const arb_t *c, ulong prec);
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_pow_ui(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong e, ulong prec);
extern u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_exp(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_log(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);

/* 8-byte aligned bump allocator in ctx->poly->arena. */
// -- intentional deviation: replaces flint_malloc in zero-malloc verified C0.
u8 *ca_field_arena_alloc(FlintArena *arena, u64 bytes) {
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

/* Zero-initialize a ca_t struct to rational 0 in CA_FIELD_QQ. */
void ca_init(ca_t *x) {
  x->field_idx = 0ULL;
  x->special = CA_SPECIAL_NONE;
  x->q.num = BI_ZERO;
  x->q.den = BI_ONE;
  x->nf.coeffs = (u64 *)0ULL;
  x->nf.den = BI_ONE;
  x->nf.length = 0ULL;
  x->nf.alloc = 0ULL;
  x->mq.num.coeffs = (u64 *)0ULL;
  x->mq.num.exps = (u32 *)0ULL;
  x->mq.num.length = 0ULL;
  x->mq.num.alloc = 0ULL;
  x->mq.num.nvars = 0ULL;
  x->mq.den.coeffs = (u64 *)0ULL;
  x->mq.den.exps = (u32 *)0ULL;
  x->mq.den.length = 0ULL;
  x->mq.den.alloc = 0ULL;
  x->mq.den.nvars = 0ULL;
}

/* Deep-copy ca_t src into dst (aliasing-safe; safe on uninitialized dst). */
u64 ca_copy_struct(ca_ctx_t *ctx, ca_t *dst, const ca_t *src) {
  if (dst == src) {
    return 1ULL;
  }
  ca_init(dst);
  dst->field_idx = src->field_idx;
  dst->special = src->special;
  dst->q.num = src->q.num;
  dst->q.den = src->q.den;
  if (src->special != CA_SPECIAL_NONE) {
    return 1ULL;
  }
  ulong fkind = ctx->fields[src->field_idx].kind;
  FlintArena *arena = ctx->poly->arena;
  if (fkind == CA_FIELD_QQ) {
    return 1ULL;
  }
  if (fkind == CA_FIELD_NF) {
    return fmpq_poly_set(arena, &dst->nf, &src->nf);
  }
  return fmpz_mpoly_q_set(arena, &dst->mq, &src->mq);
}

/* Fast structural equality on ca_t (exact representation match, used for ext_args dedup). */
u64 ca_structural_equal(ca_ctx_t *ctx, const ca_t *a, const ca_t *b) {
  if (a->special != b->special || a->field_idx != b->field_idx) {
    return 0ULL;
  }
  if (a->special != CA_SPECIAL_NONE) {
    return 1ULL;
  }
  BiPool *pool = ctx->poly->pool;
  ulong fkind = ctx->fields[a->field_idx].kind;
  if (fkind == CA_FIELD_QQ) {
    if (bi_cmp(pool, a->q.num, b->q.num) != 0) {
      return 0ULL;
    }
    return (bi_cmp(pool, a->q.den, b->q.den) == 0) ? 1ULL : 0ULL;
  }
  if (fkind == CA_FIELD_NF) {
    return fmpq_poly_equal(pool, &a->nf, &b->nf);
  }
  if (fmpz_mpoly_equal(pool, &a->mq.num, &b->mq.num) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_equal(pool, &a->mq.den, &b->mq.den);
}

/* Upstream src/ca/ctx_init.c: initialize Calcium context with fields[0] = CA_FIELD_QQ. */
u64 ca_ctx_init(ca_ctx_t *ctx, FlintPolyCtx *poly, ArbCtx *arb,
                QqbarCtx *qctx, const CaCtxBufs *bufs) {
  if (bufs->field_cap < 1ULL || bufs->ext_cap < 1ULL) {
    return 0ULL;
  }
  ctx->poly = poly;
  ctx->arb = arb;
  ctx->qctx = qctx;
  ctx->exts = bufs->exts;
  ctx->ext_len = 0ULL;
  ctx->ext_cap = bufs->ext_cap;
  ctx->fields = bufs->fields;
  ctx->field_len = 1ULL;
  ctx->field_cap = bufs->field_cap;
  ctx->ext_args = bufs->ext_args;
  ctx->arg_len = 0ULL;
  ctx->arg_cap = bufs->arg_cap;
  ctx->prec_limit = CA_DEFAULT_PREC_LIMIT;
  ctx->vieta_limit = CA_DEFAULT_VIETA_LIMIT;
  ctx->trig_form = CA_TRIG_EXPONENTIAL;

  ca_field_t *f0 = &ctx->fields[0ULL];
  f0->kind = CA_FIELD_QQ;
  f0->len = 0ULL;
  f0->ext_idxs = (ulong *)0ULL;
  f0->nf_mod.coeffs = (u64 *)0ULL;
  f0->nf_mod.den = BI_ONE;
  f0->nf_mod.length = 0ULL;
  f0->nf_mod.alloc = 0ULL;
  f0->ideal = (fmpz_mpoly_t *)0ULL;
  f0->ideal_len = 0ULL;
  f0->ideal_cap = 0ULL;
  f0->is_vieta = 0ULL;
  f0->vieta_scale = BI_ONE;
  return 1ULL;
}

/* Upstream src/ca/ctx_set_option.c: update Calcium context option. */
void ca_ctx_set_option(ca_ctx_t *ctx, ulong opt, ulong val) {
  if (opt == CA_OPT_VIETA_LIMIT) {
    ctx->vieta_limit = val;
  } else if (opt == CA_OPT_PREC_LIMIT) {
    ctx->prec_limit = (val > 16777216ULL) ? 16777216ULL : val;
  } else if (opt == CA_OPT_TRIG_FORM) {
    ctx->trig_form = val;
  }
}

/* Helper: deep-copy a qqbar_t into dst using arena. */
u64 ca_ext_copy_qqbar(FlintArena *arena, qqbar_t *dst, const qqbar_t *src) {
  dst->poly.coeffs = (u64 *)0ULL;
  dst->poly.length = 0ULL;
  dst->poly.alloc = 0ULL;
  if (fmpz_poly_set(arena, &dst->poly, &src->poly) == 0ULL) {
    return 0ULL;
  }
  acb_set(&dst->enclosure, &src->enclosure);
  return 1ULL;
}

/* Find or add constant transcendental generator (CA_EXT_PI or CA_EXT_LOG2). */
u64 ca_ctx_ext_find_or_add_const(ca_ctx_t *ctx, ulong *idx_out, ulong kind) {
  ulong i = 0ULL;
  while (i < ctx->ext_len) {
    if (ctx->exts[i].kind == kind) {
      *idx_out = i;
      return 1ULL;
    }
    i = i + 1ULL;
  }
  if (ctx->ext_len >= ctx->ext_cap) {
    return 0ULL;
  }
  ulong idx = ctx->ext_len;
  ca_ext_t *e = &ctx->exts[idx];
  e->kind = kind;
  e->prec = 0ULL;
  e->arg_idx = CA_NO_ARG;
  e->hash = kind * 0x9E3779B97F4A7C15ULL;
  e->qqbar.poly.coeffs = (u64 *)0ULL;
  e->qqbar.poly.length = 0ULL;
  e->qqbar.poly.alloc = 0ULL;
  acb_indeterminate(&e->qqbar.enclosure);
  acb_indeterminate(&e->enclosure);
  e->aux_flag = 0ULL;
  ctx->ext_len = idx + 1ULL;
  *idx_out = idx;
  return 1ULL;
}

/* Find or add algebraic qqbar_t generator (deduplicated by minimal poly + overlapping ball). */
u64 ca_ctx_ext_find_or_add_qqbar(ca_ctx_t *ctx, ulong *idx_out, const qqbar_t *q) {
  BiPool *pool = ctx->poly->pool;
  ulong i = 0ULL;
  while (i < ctx->ext_len) {
    ca_ext_t *e = &ctx->exts[i];
    if (e->kind == CA_EXT_QQBAR &&
        fmpz_poly_equal(pool, &e->qqbar.poly, &q->poly) != 0ULL &&
        qqbar_equal(ctx->qctx, &e->qqbar, q) != 0ULL) {
      *idx_out = i;
      return 1ULL;
    }
    i = i + 1ULL;
  }
  if (ctx->ext_len >= ctx->ext_cap) {
    return 0ULL;
  }
  ulong idx = ctx->ext_len;
  ca_ext_t *e = &ctx->exts[idx];
  e->kind = CA_EXT_QQBAR;
  e->prec = CA_DEFAULT_PREC;
  e->arg_idx = CA_NO_ARG;
  e->hash = (q->poly.length << 8ULL) ^ 0x517CC1B727220A95ULL;
  if (ca_ext_copy_qqbar(ctx->poly->arena, &e->qqbar, q) == 0ULL) {
    return 0ULL;
  }
  acb_set(&e->enclosure, &q->enclosure);
  e->aux_flag = 0ULL;
  ctx->ext_len = idx + 1ULL;
  *idx_out = idx;
  return 1ULL;
}

/* Find or add unary transcendental/radical generator (CA_EXT_EXP, CA_EXT_LOG, CA_EXT_SQRT). */
u64 ca_ctx_ext_find_or_add_unary(ca_ctx_t *ctx, ulong *idx_out,
                                 ulong kind, const ca_t *arg) {
  ulong i = 0ULL;
  while (i < ctx->ext_len) {
    ca_ext_t *e = &ctx->exts[i];
    if (e->kind == kind && e->arg_idx != CA_NO_ARG) {
      if (ca_structural_equal(ctx, &ctx->ext_args[e->arg_idx], arg) != 0ULL) {
        *idx_out = i;
        return 1ULL;
      }
    }
    i = i + 1ULL;
  }
  if (ctx->ext_len >= ctx->ext_cap || ctx->arg_len >= ctx->arg_cap) {
    return 0ULL;
  }
  ulong aidx = ctx->arg_len;
  ca_init(&ctx->ext_args[aidx]);
  if (ca_copy_struct(ctx, &ctx->ext_args[aidx], arg) == 0ULL) {
    return 0ULL;
  }
  ctx->arg_len = aidx + 1ULL;
  ulong idx = ctx->ext_len;
  ca_ext_t *e = &ctx->exts[idx];
  e->kind = kind;
  e->prec = 0ULL;
  e->arg_idx = aidx;
  e->hash = (kind << 32ULL) ^ aidx;
  e->qqbar.poly.coeffs = (u64 *)0ULL;
  e->qqbar.poly.length = 0ULL;
  e->qqbar.poly.alloc = 0ULL;
  acb_indeterminate(&e->qqbar.enclosure);
  acb_indeterminate(&e->enclosure);
  e->aux_flag = 0ULL;
  ctx->ext_len = idx + 1ULL;
  *idx_out = idx;
  return 1ULL;
}

/* Return index of canonical rational field Q (always 0). */
ulong ca_ctx_field_qq(const ca_ctx_t *ctx) {
  return (ctx->field_len > 0ULL) ? 0ULL : 0ULL;
}

/* Find or create univariate number field Q(alpha) for a CA_EXT_QQBAR generator. */
u64 ca_ctx_field_nf_from_ext(ca_ctx_t *ctx, ulong *fidx_out, ulong ext_idx) {
  if (ext_idx >= ctx->ext_len || ctx->exts[ext_idx].kind != CA_EXT_QQBAR) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < ctx->field_len) {
    ca_field_t *f = &ctx->fields[i];
    if (f->kind == CA_FIELD_NF && f->len == 1ULL && f->ext_idxs[0ULL] == ext_idx) {
      *fidx_out = i;
      return 1ULL;
    }
    i = i + 1ULL;
  }
  if (ctx->field_len >= ctx->field_cap) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong *eidxs = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eidxs == 0ULL) {
    return 0ULL;
  }
  eidxs[0ULL] = ext_idx;
  const fmpz_poly_t *zp = &ctx->exts[ext_idx].qqbar.poly;
  if (zp->length < 2ULL) {
    return 0ULL;
  }
  u64 *nc = (u64 *)ca_field_arena_alloc(arena, zp->length * 8ULL);
  if ((u64)nc == 0ULL) {
    return 0ULL;
  }
  i = 0ULL;
  while (i < zp->length) {
    nc[i] = zp->coeffs[i];
    i = i + 1ULL;
  }
  ulong fidx = ctx->field_len;
  ca_field_t *f = &ctx->fields[fidx];
  f->kind = CA_FIELD_NF;
  f->len = 1ULL;
  f->ext_idxs = eidxs;
  f->nf_mod.coeffs = nc;
  f->nf_mod.den = BI_ONE;
  f->nf_mod.length = zp->length;
  f->nf_mod.alloc = zp->length;
  if (fmpq_poly_make_monic(ctx->poly, &f->nf_mod, &f->nf_mod) == 0ULL) {
    return 0ULL;
  }
  f->ideal = (fmpz_mpoly_t *)0ULL;
  f->ideal_len = 0ULL;
  f->ideal_cap = 0ULL;
  f->is_vieta = 0ULL;
  f->vieta_scale = BI_ONE;
  ctx->field_len = fidx + 1ULL;
  *fidx_out = fidx;
  return 1ULL;
}

/* Helper: find variable position of ext_idx in field f (returns f->len if absent). */
ulong ca_field_var_pos(const ca_field_t *f, ulong ext_idx) {
  ulong k = 0ULL;
  while (k < f->len) {
    if (f->ext_idxs[k] == ext_idx) {
      return k;
    }
    k = k + 1ULL;
  }
  return f->len;
}

/* Helper: remap an fmpz_mpoly_t from src_f variables into dst_f variables (canonicalized). */
u64 ca_mpoly_remap(ca_ctx_t *ctx, fmpz_mpoly_t *dst, const fmpz_mpoly_t *src,
                   const ca_field_t *src_f, const ca_field_t *dst_f) {
  FlintArena *arena = ctx->poly->arena;
  ulong nv_src = src_f->len;
  ulong nv_dst = dst_f->len;
  dst->coeffs = (u64 *)0ULL;
  dst->exps = (u32 *)0ULL;
  dst->length = 0ULL;
  dst->alloc = 0ULL;
  dst->nvars = nv_dst;
  if (src->length == 0ULL) {
    return 1ULL;
  }
  if (fmpz_mpoly_fit_length(arena, dst, src->length) == 0ULL) {
    return 0ULL;
  }
  ulong saved_top = arena->top;
  ulong *map = (ulong *)ca_field_arena_alloc(arena, (nv_src > 0ULL ? nv_src : 1ULL) * 8ULL);
  if ((u64)map == 0ULL) {
    return 0ULL;
  }
  ulong v = 0ULL;
  while (v < nv_src) {
    ulong pos = ca_field_var_pos(dst_f, src_f->ext_idxs[v]);
    if (pos >= nv_dst) {
      arena->top = saved_top;
      return 0ULL;
    }
    map[v] = pos;
    v = v + 1ULL;
  }
  ulong i = 0ULL;
  while (i < src->length) {
    dst->coeffs[i] = src->coeffs[i];
    ulong j = 0ULL;
    while (j < nv_dst) {
      dst->exps[i * nv_dst + j] = 0u;
      j = j + 1ULL;
    }
    v = 0ULL;
    while (v < nv_src) {
      u32 ev = src->exps[i * nv_src + v];
      if (ev != 0u) {
        dst->exps[i * nv_dst + map[v]] = ev;
      }
      v = v + 1ULL;
    }
    i = i + 1ULL;
  }
  dst->length = src->length;
  arena->top = saved_top;
  return fmpz_mpoly_sort_combine(ctx->poly, dst);
}

/* Helper: build univariate fmpz_mpoly_t P(x_var_pos) from an fmpz_poly_t in nvars. */
u64 ca_mpoly_from_fmpz_poly_var(ca_ctx_t *ctx, fmpz_mpoly_t *dst,
                                const fmpz_poly_t *p, ulong var_pos, ulong nvars) {
  FlintArena *arena = ctx->poly->arena;
  dst->coeffs = (u64 *)0ULL;
  dst->exps = (u32 *)0ULL;
  dst->length = 0ULL;
  dst->alloc = 0ULL;
  dst->nvars = nvars;
  if (p->length == 0ULL) {
    return 1ULL;
  }
  if (fmpz_mpoly_fit_length(arena, dst, p->length) == 0ULL) {
    return 0ULL;
  }
  ulong out = 0ULL;
  ulong i = p->length;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 c = p->coeffs[i];
    if (c != BI_ZERO) {
      dst->coeffs[out] = c;
      ulong v = 0ULL;
      while (v < nvars) {
        dst->exps[out * nvars + v] = (v == var_pos) ? (u32)i : 0u;
        v = v + 1ULL;
      }
      out = out + 1ULL;
    }
  }
  dst->length = out;
  return 1ULL;
}

/* Helper: convert a ca_t (with integral denominator 1) to an fmpz_mpoly_t in field f. */
u64 ca_arg_to_integral_mpoly(ca_ctx_t *ctx, fmpz_mpoly_t *out,
                             const ca_t *arg, const ca_field_t *dst_f) {
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  ulong nvars = dst_f->len;
  out->coeffs = (u64 *)0ULL;
  out->exps = (u32 *)0ULL;
  out->length = 0ULL;
  out->alloc = 0ULL;
  out->nvars = nvars;
  if (arg->special != CA_SPECIAL_NONE) {
    return 0ULL;
  }
  const ca_field_t *sf = &ctx->fields[arg->field_idx];
  if (sf->kind == CA_FIELD_QQ) {
    if (bi_cmp(pool, arg->q.den, BI_ONE) != 0) {
      return 0ULL;
    }
    if (arg->q.num == BI_ZERO) {
      return 1ULL;
    }
    if (fmpz_mpoly_fit_length(arena, out, 1ULL) == 0ULL) {
      return 0ULL;
    }
    out->coeffs[0ULL] = arg->q.num;
    ulong v = 0ULL;
    while (v < nvars) {
      out->exps[v] = 0u;
      v = v + 1ULL;
    }
    out->length = 1ULL;
    return 1ULL;
  }
  if (sf->kind == CA_FIELD_NF) {
    if (bi_cmp(pool, arg->nf.den, BI_ONE) != 0) {
      return 0ULL;
    }
    ulong pos = ca_field_var_pos(dst_f, sf->ext_idxs[0ULL]);
    if (pos >= nvars) {
      return 0ULL;
    }
    fmpz_poly_t *zp = (fmpz_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_poly_t));
    if ((u64)zp == 0ULL) {
      return 0ULL;
    }
    zp->coeffs = arg->nf.coeffs;
    zp->length = arg->nf.length;
    zp->alloc = arg->nf.alloc;
    return ca_mpoly_from_fmpz_poly_var(ctx, out, zp, pos, nvars);
  }
  if (sf->is_vieta != 0ULL || fmpz_mpoly_is_one(pool, &arg->mq.den) == 0ULL) {
    return 0ULL;
  }
  return ca_mpoly_remap(ctx, out, &arg->mq.num, sf, dst_f);
}

/* Build monic triangular ideal for CA_FIELD_MPOLY (vars in descending ext_idx order).
   Every CA_EXT_QQBAR with monic poly and every CA_EXT_SQRT with integral radicand adds
   a monic generator x_k^d + ... = 0, forming a reduced lex Groebner basis automatically. */
u64 ca_field_build_ideal_algebraic(ca_ctx_t *ctx, ca_field_t *f) {
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ulong nv = f->len;
  if (nv == 0ULL) {
    f->ideal = (fmpz_mpoly_t *)0ULL;
    f->ideal_len = 0ULL;
    f->ideal_cap = 0ULL;
    return 1ULL;
  }
  fmpz_mpoly_t *gens = (fmpz_mpoly_t *)ca_field_arena_alloc(arena, nv * sizeof(fmpz_mpoly_t));
  if ((u64)gens == 0ULL) {
    return 0ULL;
  }
  ulong glen = 0ULL;
  ulong k = 0ULL;
  while (k < nv) {
    ca_ext_t *e = &ctx->exts[f->ext_idxs[k]];
    if (e->kind == CA_EXT_QQBAR && e->qqbar.poly.length >= 2ULL) {
      u64 lc = e->qqbar.poly.coeffs[e->qqbar.poly.length - 1ULL];
      if (bi_cmp(pool, lc, BI_ONE) == 0) {
        if (ca_mpoly_from_fmpz_poly_var(ctx, &gens[glen], &e->qqbar.poly, k, nv) == 0ULL) {
          return 0ULL;
        }
        glen = glen + 1ULL;
      }
    } else if (e->kind == CA_EXT_SQRT && e->arg_idx != CA_NO_ARG) {
      fmpz_mpoly_t *rad = (fmpz_mpoly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_mpoly_t));
      fmpz_mpoly_t *xsq = (fmpz_mpoly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_mpoly_t));
      if ((u64)rad == 0ULL || (u64)xsq == 0ULL) {
        return 0ULL;
      }
      if (ca_arg_to_integral_mpoly(ctx, rad, &ctx->ext_args[e->arg_idx], f) != 0ULL) {
        xsq->coeffs = (u64 *)0ULL;
        xsq->exps = (u32 *)0ULL;
        xsq->length = 0ULL;
        xsq->alloc = 0ULL;
        xsq->nvars = nv;
        if (fmpz_mpoly_fit_length(arena, xsq, 1ULL) == 0ULL) {
          return 0ULL;
        }
        xsq->coeffs[0ULL] = BI_ONE;
        ulong v = 0ULL;
        while (v < nv) {
          xsq->exps[v] = (v == k) ? 2u : 0u;
          v = v + 1ULL;
        }
        xsq->length = 1ULL;
        gens[glen].coeffs = (u64 *)0ULL;
        gens[glen].exps = (u32 *)0ULL;
        gens[glen].length = 0ULL;
        gens[glen].alloc = 0ULL;
        gens[glen].nvars = nv;
        if (fmpz_mpoly_sub(ctx->poly, &gens[glen], xsq, rad) == 0ULL) {
          return 0ULL;
        }
        if (gens[glen].length > 0ULL && bi_cmp(pool, gens[glen].coeffs[0ULL], BI_ONE) == 0) {
          glen = glen + 1ULL;
        }
      }
    }
    k = k + 1ULL;
  }
  f->ideal = gens;
  f->ideal_len = glen;
  f->ideal_cap = nv;
  return 1ULL;
}

/* Helper: collect extension indices transitively referenced by CA_EXT_SQRT generators,
   sort strictly descending, and deduplicate into out_idxs[0..*out_len). */
u64 ca_collect_exts_desc(ca_ctx_t *ctx, ulong *out_idxs, ulong *out_len,
                         const ulong *in_idxs, ulong in_len, ulong max_len) {
  ulong n = 0ULL;
  ulong i = 0ULL;
  while (i < in_len) {
    ulong eidx = in_idxs[i];
    ulong dup = 0ULL;
    ulong j = 0ULL;
    while (j < n) {
      if (out_idxs[j] == eidx) {
        dup = 1ULL;
        break;
      }
      j = j + 1ULL;
    }
    if (dup == 0ULL) {
      if (n >= max_len) {
        return 0ULL;
      }
      out_idxs[n] = eidx;
      n = n + 1ULL;
    }
    i = i + 1ULL;
  }
  /* Transitive closure over CA_EXT_SQRT arguments so defining ideals stay self-contained. */
  ulong cur = 0ULL;
  while (cur < n) {
    ca_ext_t *e = &ctx->exts[out_idxs[cur]];
    if (e->kind == CA_EXT_SQRT && e->arg_idx != CA_NO_ARG) {
      const ca_t *arg = &ctx->ext_args[e->arg_idx];
      const ca_field_t *af = &ctx->fields[arg->field_idx];
      ulong k = 0ULL;
      while (k < af->len) {
        ulong dep = af->ext_idxs[k];
        ulong dup = 0ULL;
        ulong j = 0ULL;
        while (j < n) {
          if (out_idxs[j] == dep) {
            dup = 1ULL;
            break;
          }
          j = j + 1ULL;
        }
        if (dup == 0ULL) {
          if (n >= max_len) {
            return 0ULL;
          }
          out_idxs[n] = dep;
          n = n + 1ULL;
        }
        k = k + 1ULL;
      }
    }
    cur = cur + 1ULL;
  }
  /* Insertion sort in strictly descending ext_idx order (newest ext = var 0). */
  i = 1ULL;
  while (i < n) {
    ulong key = out_idxs[i];
    ulong j = i;
    while (j > 0ULL && out_idxs[j - 1ULL] < key) {
      out_idxs[j] = out_idxs[j - 1ULL];
      j = j - 1ULL;
    }
    out_idxs[j] = key;
    i = i + 1ULL;
  }
  *out_len = n;
  return 1ULL;
}

/* Find or create CA_FIELD_MPOLY over ext_idxs (descending-sorted + radical-closed). */
u64 ca_ctx_field_mpoly_from_exts(ca_ctx_t *ctx, ulong *fidx_out,
                                 const ulong *ext_idxs, ulong len) {
  if (len == 0ULL) {
    *fidx_out = 0ULL;
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong max_n = ctx->ext_len;
  ulong saved_top = arena->top;
  ulong *sorted = (ulong *)ca_field_arena_alloc(arena, max_n * 8ULL);
  ulong *slen_slot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)sorted == 0ULL || (u64)slen_slot == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (ca_collect_exts_desc(ctx, sorted, slen_slot, ext_idxs, len, max_n) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  ulong slen = *slen_slot;
  ulong i = 0ULL;
  while (i < ctx->field_len) {
    ca_field_t *f = &ctx->fields[i];
    if (f->kind == CA_FIELD_MPOLY && f->is_vieta == 0ULL && f->len == slen) {
      ulong eq = 1ULL;
      ulong k = 0ULL;
      while (k < slen) {
        if (f->ext_idxs[k] != sorted[k]) {
          eq = 0ULL;
          break;
        }
        k = k + 1ULL;
      }
      if (eq != 0ULL) {
        arena->top = saved_top;
        *fidx_out = i;
        return 1ULL;
      }
    }
    i = i + 1ULL;
  }
  if (ctx->field_len >= ctx->field_cap) {
    arena->top = saved_top;
    return 0ULL;
  }
  ulong *perm_idxs = (ulong *)ca_field_arena_alloc(arena, slen * 8ULL);
  if ((u64)perm_idxs == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  i = 0ULL;
  while (i < slen) {
    perm_idxs[i] = sorted[i];
    i = i + 1ULL;
  }
  ulong fidx = ctx->field_len;
  ca_field_t *f = &ctx->fields[fidx];
  f->kind = CA_FIELD_MPOLY;
  f->len = slen;
  f->ext_idxs = perm_idxs;
  f->nf_mod.coeffs = (u64 *)0ULL;
  f->nf_mod.den = BI_ONE;
  f->nf_mod.length = 0ULL;
  f->nf_mod.alloc = 0ULL;
  f->ideal = (fmpz_mpoly_t *)0ULL;
  f->ideal_len = 0ULL;
  f->ideal_cap = 0ULL;
  f->is_vieta = 0ULL;
  f->vieta_scale = BI_ONE;
  if (ca_field_build_ideal_algebraic(ctx, f) == 0ULL) {
    return 0ULL;
  }
  ctx->field_len = fidx + 1ULL;
  *fidx_out = fidx;
  return 1ULL;
}

/* Closed-form monic triangular Vieta lex Groebner basis builder (upstream ca_field_build_ideal).
   Given monic rational charpoly cp(x) = (sum a_j x^j) / D of degree n (a_n = D) and n root
   extensions ext_idxs[0..n-1], sets y_k = D * lambda_k (roots of monic integer polynomial
   Q(y) = sum_{j=0}^n q_j y^j, q_n = 1, q_j = D^{n-1-j} * a_j) and constructs the n monic
   divided-difference generators g_k(y_k, ..., y_{n-1}) = sum_{j=0}^{k+1} q_{n-k-1+j} h_j. */
u64 ca_field_build_ideal_vieta(ca_ctx_t *ctx, ulong *fidx_out, const fmpq_poly_t *cp,
                               const ulong *ext_idxs, ulong n) {
  if (n == 0ULL || cp->length != n + 1ULL || ctx->field_len >= ctx->field_cap) {
    return 0ULL;
  }
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  u64 D = cp->den;
  if (bi_cmp(pool, cp->coeffs[n], D) != 0) {
    return 0ULL;
  }
  ulong *eidxs = (ulong *)ca_field_arena_alloc(arena, n * 8ULL);
  fmpz_mpoly_t *gens = (fmpz_mpoly_t *)ca_field_arena_alloc(arena, n * sizeof(fmpz_mpoly_t));
  u64 *q_coeffs = (u64 *)ca_field_arena_alloc(arena, (n + 1ULL) * 8ULL);
  fmpz_mpoly_t *h_arr =
    (fmpz_mpoly_t *)ca_field_arena_alloc(arena, (n + 1ULL) * sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *tmp = (fmpz_mpoly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  u32 *unit_exp = (u32 *)ca_field_arena_alloc(arena, n * 4ULL);
  u32 *zero_exp = (u32 *)ca_field_arena_alloc(arena, n * 4ULL);
  if ((u64)eidxs == 0ULL || (u64)gens == 0ULL || (u64)q_coeffs == 0ULL ||
      (u64)h_arr == 0ULL || (u64)tmp == 0ULL || (u64)unit_exp == 0ULL || (u64)zero_exp == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < n) {
    eidxs[i] = ext_idxs[i];
    zero_exp[i] = 0u;
    i = i + 1ULL;
  }
  /* Build monic integer Q(y) = D^n * cp(y / D): q_n = 1, q_{n-1} = a_{n-1}, q_{n-1-t} = D^t a. */
  q_coeffs[n] = BI_ONE;
  u64 dpow = BI_ONE;
  i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 qv = bi_mul(pool, cp->coeffs[i], dpow);
    if (qv == BI_OOM) {
      return 0ULL;
    }
    q_coeffs[i] = qv;
    if (i > 0ULL) {
      dpow = bi_mul(pool, dpow, D);
      if (dpow == BI_OOM) {
        return 0ULL;
      }
    }
  }
  /* Initialize h_0 = 1, h_j = 0 for j = 1..n. */
  i = 0ULL;
  while (i <= n) {
    h_arr[i].coeffs = (u64 *)0ULL;
    h_arr[i].exps = (u32 *)0ULL;
    h_arr[i].length = 0ULL;
    h_arr[i].alloc = 0ULL;
    h_arr[i].nvars = n;
    i = i + 1ULL;
  }
  if (fmpz_mpoly_one(arena, &h_arr[0ULL]) == 0ULL) {
    return 0ULL;
  }
  tmp->coeffs = (u64 *)0ULL;
  tmp->exps = (u32 *)0ULL;
  tmp->length = 0ULL;
  tmp->alloc = 0ULL;
  tmp->nvars = n;
  /* Prepend variables from k = n - 1 down to 0:
     h_j <- h_j + y_k * h_{j-1}, then g_k = sum_{j=0}^{k+1} q_{n-k-1+j} * h_j. */
  ulong k = n;
  while (k > 0ULL) {
    k = k - 1ULL;
    i = 0ULL;
    while (i < n) {
      unit_exp[i] = (i == k) ? 1u : 0u;
      i = i + 1ULL;
    }
    ulong j = 1ULL;
    while (j <= k + 1ULL) {
      if (fmpz_mpoly_mul_term(ctx->poly, tmp, &h_arr[j - 1ULL], BI_ONE, unit_exp) == 0ULL ||
          fmpz_mpoly_add(ctx->poly, &h_arr[j], &h_arr[j], tmp) == 0ULL) {
        return 0ULL;
      }
      j = j + 1ULL;
    }
    gens[k].coeffs = (u64 *)0ULL;
    gens[k].exps = (u32 *)0ULL;
    gens[k].length = 0ULL;
    gens[k].alloc = 0ULL;
    gens[k].nvars = n;
    j = 0ULL;
    while (j <= k + 1ULL) {
      u64 qc = q_coeffs[n - (k + 1ULL) + j];
      if (qc != BI_ZERO) {
        if (fmpz_mpoly_mul_term(ctx->poly, tmp, &h_arr[j], qc, zero_exp) == 0ULL ||
            fmpz_mpoly_add(ctx->poly, &gens[k], &gens[k], tmp) == 0ULL) {
          return 0ULL;
        }
      }
      j = j + 1ULL;
    }
  }
  ulong fidx = ctx->field_len;
  ca_field_t *f = &ctx->fields[fidx];
  f->kind = CA_FIELD_MPOLY;
  f->len = n;
  f->ext_idxs = eidxs;
  f->nf_mod.coeffs = (u64 *)0ULL;
  f->nf_mod.den = BI_ONE;
  f->nf_mod.length = 0ULL;
  f->nf_mod.alloc = 0ULL;
  f->ideal = gens;
  f->ideal_len = n;
  f->ideal_cap = n;
  f->is_vieta = 1ULL;
  f->vieta_scale = D;
  ctx->field_len = fidx + 1ULL;
  *fidx_out = fidx;
  return 1ULL;
}

/* Reduce ca_t x modulo its field's nf_mod or monic ideal and demote constants to CA_FIELD_QQ. */
u64 ca_reduce_in_field(ca_ctx_t *ctx, ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    return 1ULL;
  }
  ca_field_t *f = &ctx->fields[x->field_idx];
  BiPool *pool = ctx->poly->pool;
  if (f->kind == CA_FIELD_QQ) {
    return 1ULL;
  }
  if (f->kind == CA_FIELD_NF) {
    if (x->nf.length >= f->nf_mod.length) {
      if (fmpq_poly_rem(ctx->poly, &x->nf, &x->nf, &f->nf_mod) == 0ULL) {
        return 0ULL;
      }
    }
    if (x->nf.length == 0ULL) {
      x->field_idx = 0ULL;
      x->q.num = BI_ZERO;
      x->q.den = BI_ONE;
      return 1ULL;
    }
    if (x->nf.length == 1ULL) {
      x->field_idx = 0ULL;
      return br_normalize(pool, &x->q, x->nf.coeffs[0ULL], x->nf.den);
    }
    return 1ULL;
  }
  /* CA_FIELD_MPOLY: reduce num and den modulo ideal, then canonicalise and demote constants. */
  if (f->ideal_len > 0ULL) {
    if (fmpz_mpoly_divrem_ideal_monic(ctx->poly, (fmpz_mpoly_t *)0ULL, &x->mq.num,
                                      &x->mq.num, f->ideal, f->ideal_len) == 0ULL) {
      return 0ULL;
    }
    if (fmpz_mpoly_divrem_ideal_monic(ctx->poly, (fmpz_mpoly_t *)0ULL, &x->mq.den,
                                      &x->mq.den, f->ideal, f->ideal_len) == 0ULL) {
      return 0ULL;
    }
  }
  if (x->mq.den.length == 0ULL) {
    x->special = CA_SPECIAL_UNDEFINED;
    return 1ULL;
  }
  if (fmpz_mpoly_q_canonicalise(ctx->poly, &x->mq) == 0ULL) {
    return 0ULL;
  }
  if (x->mq.num.length == 0ULL) {
    x->field_idx = 0ULL;
    x->q.num = BI_ZERO;
    x->q.den = BI_ONE;
    return 1ULL;
  }
  /* Check if both num and den are constant monomials -> demote to CA_FIELD_QQ. */
  if (x->mq.num.length == 1ULL && x->mq.den.length == 1ULL) {
    ulong nv = x->mq.num.nvars;
    ulong is_const = 1ULL;
    ulong v = 0ULL;
    while (v < nv) {
      if (x->mq.num.exps[v] != 0u || x->mq.den.exps[v] != 0u) {
        is_const = 0ULL;
        break;
      }
      v = v + 1ULL;
    }
    if (is_const != 0ULL) {
      x->field_idx = 0ULL;
      return br_normalize(pool, &x->q, x->mq.num.coeffs[0ULL], x->mq.den.coeffs[0ULL]);
    }
  }
  return 1ULL;
}

/* Helper: exact BigInt exponentiation base^exp via binary squaring (0 on OOM). */
u64 ca_bi_pow_u64(BiPool *pool, u64 base, ulong exp) {
  u64 acc = BI_ONE;
  u64 cur = base;
  ulong e = exp;
  while (e > 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      acc = bi_mul(pool, acc, cur);
      if (acc == 0ULL) {
        return 0ULL;
      }
    }
    e = e >> 1ULL;
    if (e > 0ULL) {
      cur = bi_mul(pool, cur, cur);
      if (cur == 0ULL) {
        return 0ULL;
      }
    }
  }
  return acc;
}

/* Helper: homogeneously rescale every term c_i * x^{e_i} of p in place by
   s_src^{|e_i|} * s_dst^{max_deg - |e_i|} (0 on OOM or degree > max_deg). */
u64 ca_mpoly_homog_scale(BiPool *pool, fmpz_mpoly_t *p, u64 s_src, u64 s_dst, ulong max_deg) {
  ulong nv = p->nvars;
  ulong i = 0ULL;
  while (i < p->length) {
    ulong d = 0ULL;
    ulong v = 0ULL;
    while (v < nv) {
      d = d + (ulong)p->exps[i * nv + v];
      v = v + 1ULL;
    }
    if (d > max_deg) {
      return 0ULL;
    }
    u64 p1 = ca_bi_pow_u64(pool, s_src, d);
    if (p1 == 0ULL) {
      return 0ULL;
    }
    u64 p2 = ca_bi_pow_u64(pool, s_dst, max_deg - d);
    if (p2 == 0ULL) {
      return 0ULL;
    }
    u64 fac = bi_mul(pool, p1, p2);
    if (fac == 0ULL) {
      return 0ULL;
    }
    u64 nc = bi_mul(pool, p->coeffs[i], fac);
    if (nc == 0ULL) {
      return 0ULL;
    }
    p->coeffs[i] = nc;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Helper: homogeneously rescale rational function q->num / q->den from variable
   scale s_src to s_dst (no-op when s_src == s_dst). */
u64 ca_mpoly_q_rescale(BiPool *pool, fmpz_mpoly_q_t *q, u64 s_src, u64 s_dst) {
  if (bi_cmp(pool, s_src, s_dst) == 0) {
    return 1ULL;
  }
  ulong nv = q->num.nvars;
  ulong max_deg = 0ULL;
  ulong i = 0ULL;
  while (i < q->num.length) {
    ulong d = 0ULL;
    ulong v = 0ULL;
    while (v < nv) {
      d = d + (ulong)q->num.exps[i * nv + v];
      v = v + 1ULL;
    }
    if (d > max_deg) {
      max_deg = d;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < q->den.length) {
    ulong d = 0ULL;
    ulong v = 0ULL;
    while (v < nv) {
      d = d + (ulong)q->den.exps[i * nv + v];
      v = v + 1ULL;
    }
    if (d > max_deg) {
      max_deg = d;
    }
    i = i + 1ULL;
  }
  if (ca_mpoly_homog_scale(pool, &q->num, s_src, s_dst, max_deg) == 0ULL) {
    return 0ULL;
  }
  return ca_mpoly_homog_scale(pool, &q->den, s_src, s_dst, max_deg);
}

/* Lift ca_t x into target field dst_fidx (supports QQ->any, NF->MPOLY, MPOLY->MPOLY). */
u64 ca_lift_to_field(ca_ctx_t *ctx, ca_t *res, const ca_t *x, ulong dst_fidx) {
  if (x->special != CA_SPECIAL_NONE) {
    return ca_copy_struct(ctx, res, x);
  }
  if (x->field_idx == dst_fidx) {
    return ca_copy_struct(ctx, res, x);
  }
  FlintArena *arena = ctx->poly->arena;
  if (res == x) {
    ca_t *src = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)src == 0ULL) {
      return 0ULL;
    }
    ca_init(src);
    if (ca_copy_struct(ctx, src, x) == 0ULL) {
      return 0ULL;
    }
    x = src;
  }
  ca_field_t *sf = &ctx->fields[x->field_idx];
  ca_field_t *df = &ctx->fields[dst_fidx];
  ca_init(res);
  res->field_idx = dst_fidx;
  if (sf->kind == CA_FIELD_QQ) {
    if (df->kind == CA_FIELD_NF) {
      if (x->q.num == BI_ZERO) {
        fmpq_poly_zero(&res->nf);
        return 1ULL;
      }
      if (fmpq_poly_one(arena, &res->nf) == 0ULL) {
        return 0ULL;
      }
      res->nf.coeffs[0ULL] = x->q.num;
      res->nf.den = x->q.den;
      res->nf.length = 1ULL;
      return 1ULL;
    }
    /* QQ -> MPOLY */
    ulong nv = df->len;
    res->mq.num.nvars = nv;
    res->mq.den.nvars = nv;
    if (x->q.num == BI_ZERO) {
      res->mq.num.length = 0ULL;
      return fmpz_mpoly_one(arena, &res->mq.den);
    }
    if (fmpz_mpoly_fit_length(arena, &res->mq.num, 1ULL) == 0ULL ||
        fmpz_mpoly_fit_length(arena, &res->mq.den, 1ULL) == 0ULL) {
      return 0ULL;
    }
    res->mq.num.coeffs[0ULL] = x->q.num;
    res->mq.den.coeffs[0ULL] = x->q.den;
    ulong v = 0ULL;
    while (v < nv) {
      res->mq.num.exps[v] = 0u;
      res->mq.den.exps[v] = 0u;
      v = v + 1ULL;
    }
    res->mq.num.length = 1ULL;
    res->mq.den.length = 1ULL;
    return 1ULL;
  }
  if (sf->kind == CA_FIELD_NF && df->kind == CA_FIELD_MPOLY) {
    ulong nv = df->len;
    ulong pos = ca_field_var_pos(df, sf->ext_idxs[0ULL]);
    if (pos >= nv) {
      return 0ULL;
    }
    fmpz_poly_t *zp = (fmpz_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_poly_t));
    if ((u64)zp == 0ULL) {
      return 0ULL;
    }
    zp->coeffs = x->nf.coeffs;
    zp->length = x->nf.length;
    zp->alloc = x->nf.alloc;
    if (ca_mpoly_from_fmpz_poly_var(ctx, &res->mq.num, zp, pos, nv) == 0ULL) {
      return 0ULL;
    }
    res->mq.den.nvars = nv;
    if (fmpz_mpoly_fit_length(arena, &res->mq.den, 1ULL) == 0ULL) {
      return 0ULL;
    }
    res->mq.den.coeffs[0ULL] = x->nf.den;
    ulong v = 0ULL;
    while (v < nv) {
      res->mq.den.exps[v] = 0u;
      v = v + 1ULL;
    }
    res->mq.den.length = 1ULL;
    if (ca_mpoly_q_rescale(ctx->poly->pool, &res->mq, BI_ONE, df->vieta_scale) == 0ULL) {
      return 0ULL;
    }
    return fmpz_mpoly_q_canonicalise(ctx->poly, &res->mq);
  }
  if (sf->kind == CA_FIELD_MPOLY && df->kind == CA_FIELD_MPOLY) {
    if (ca_mpoly_remap(ctx, &res->mq.num, &x->mq.num, sf, df) == 0ULL ||
        ca_mpoly_remap(ctx, &res->mq.den, &x->mq.den, sf, df) == 0ULL) {
      return 0ULL;
    }
    if (ca_mpoly_q_rescale(ctx->poly->pool, &res->mq, sf->vieta_scale, df->vieta_scale) == 0ULL) {
      return 0ULL;
    }
    return fmpz_mpoly_q_canonicalise(ctx->poly, &res->mq);
  }
  return 0ULL;
}

/* Upstream src/ca_field/init.c: find or build common extension field joining f1 and f2. */
u64 ca_field_join(ca_ctx_t *ctx, ulong *fidx_out, ulong f1, ulong f2) {
  if (f1 == f2) {
    *fidx_out = f1;
    return 1ULL;
  }
  if (f1 == 0ULL) {
    *fidx_out = f2;
    return 1ULL;
  }
  if (f2 == 0ULL) {
    *fidx_out = f1;
    return 1ULL;
  }
  ca_field_t *a = &ctx->fields[f1];
  ca_field_t *b = &ctx->fields[f2];
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  ulong total = a->len + b->len;
  ulong *buf = (ulong *)ca_field_arena_alloc(arena, total * 8ULL);
  if ((u64)buf == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < a->len) {
    buf[i] = a->ext_idxs[i];
    i = i + 1ULL;
  }
  ulong j = 0ULL;
  while (j < b->len) {
    buf[a->len + j] = b->ext_idxs[j];
    j = j + 1ULL;
  }
  u64 ok = ca_ctx_field_mpoly_from_exts(ctx, fidx_out, buf, total);
  if (ok == 0ULL) {
    arena->top = saved_top;
  }
  return ok;
}

/* Helper: evaluate fmpz_poly_t p at acb_t z into res via Horner at prec bits. */
u64 ca_eval_fmpz_poly_acb(ca_ctx_t *ctx, acb_t *res, const fmpz_poly_t *p,
                          const acb_t *z, ulong prec) {
  if (p->length == 0ULL) {
    acb_zero(res);
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  acb_t *acc = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *c_ball = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)acc == 0ULL || (u64)c_ball == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  ulong i = p->length - 1ULL;
  arb_set_fmpz(&acc->real, p->coeffs[i]);
  arb_zero(&acc->imag);
  while (i > 0ULL) {
    i = i - 1ULL;
    if (acb_mul(ctx->arb, acc, acc, z, prec) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (p->coeffs[i] != BI_ZERO) {
      arb_set_fmpz(&c_ball->real, p->coeffs[i]);
      arb_zero(&c_ball->imag);
      if (acb_add(ctx->arb, acc, acc, c_ball, prec) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
    }
  }
  acb_set(res, acc);
  arena->top = saved_top;
  return 1ULL;
}

/* Certified Krawczyk / interval Newton refinement of a simple root enclosure z of p(z) = 0. */
u64 ca_qqbar_refine_acb(ca_ctx_t *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec) {
  if (p->length <= 1ULL) {
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  fmpz_poly_t *dp = (fmpz_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_poly_t));
  acb_t *mid = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *pm = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *dpz = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *step = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *nxt = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)dp == 0ULL || (u64)mid == 0ULL || (u64)pm == 0ULL ||
      (u64)dpz == 0ULL || (u64)step == 0ULL || (u64)nxt == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  dp->coeffs = (u64 *)0ULL;
  dp->length = 0ULL;
  dp->alloc = 0ULL;
  if (fmpz_poly_derivative(ctx->poly, dp, p) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  ulong wp = prec + 32ULL;
  ulong iter = 0ULL;
  while (iter < 8ULL) {
    acb_set(mid, z);
    mag_zero(&mid->real.rad);
    mag_zero(&mid->imag.rad);
    if (ca_eval_fmpz_poly_acb(ctx, pm, p, mid, wp) == 0ULL ||
        ca_eval_fmpz_poly_acb(ctx, dpz, dp, z, wp) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (acb_contains_zero(ctx->poly->pool, dpz) != 0ULL) {
      break;
    }
    if (acb_div(ctx->arb, step, pm, dpz, wp) == 0ULL ||
        acb_sub(ctx->arb, nxt, mid, step, wp) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (acb_overlaps(ctx->arb, nxt, z) != 0ULL) {
      if (acb_is_real(z) == 0ULL) {
        acb_set(z, nxt);
      } else if (acb_is_real(nxt) != 0ULL) {
        acb_set(z, nxt);
      }
    }
    iter = iter + 1ULL;
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Helper: evaluate fmpz_mpoly_t at cached extension balls in field f (no recursion). */
u64 ca_eval_mpoly_from_cached(ca_ctx_t *ctx, acb_t *res, const fmpz_mpoly_t *p,
                              const ca_field_t *f, ulong prec) {
  if (p->length == 0ULL) {
    acb_zero(res);
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  acb_t *acc = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *term = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *vp = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *gball = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  arb_t *scale = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
  if ((u64)acc == 0ULL || (u64)term == 0ULL || (u64)vp == 0ULL ||
      (u64)gball == 0ULL || (u64)scale == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  acb_zero(acc);
  ulong nv = p->nvars;
  if (f->is_vieta != 0ULL) {
    arb_set_fmpz(scale, f->vieta_scale);
  }
  ulong i = 0ULL;
  while (i < p->length) {
    arb_set_fmpz(&term->real, p->coeffs[i]);
    arb_zero(&term->imag);
    ulong v = 0ULL;
    while (v < nv) {
      u32 e = p->exps[i * nv + v];
      if (e != 0u) {
        const acb_t *raw = &ctx->exts[f->ext_idxs[v]].enclosure;
        if (f->is_vieta != 0ULL) {
          if (acb_mul_arb(ctx->arb, gball, raw, scale, prec) == 0ULL) {
            arena->top = saved_top;
            return 0ULL;
          }
          if (acb_pow_ui(ctx->arb, vp, gball, (ulong)e, prec) == 0ULL) {
            arena->top = saved_top;
            return 0ULL;
          }
        } else {
          if (acb_pow_ui(ctx->arb, vp, raw, (ulong)e, prec) == 0ULL) {
            arena->top = saved_top;
            return 0ULL;
          }
        }
        if (acb_mul(ctx->arb, term, term, vp, prec) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
      }
      v = v + 1ULL;
    }
    if (acb_add(ctx->arb, acc, acc, term, prec) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    i = i + 1ULL;
  }
  acb_set(res, acc);
  arena->top = saved_top;
  return 1ULL;
}

/* Evaluate ca_t x into certified acb_t assuming all ctx->exts[...].enclosure are cached. */
u64 ca_eval_ca_from_cached(ca_ctx_t *ctx, acb_t *res, const ca_t *x, ulong prec) {
  if (x->special != CA_SPECIAL_NONE) {
    acb_indeterminate(res);
    return 1ULL;
  }
  const ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind == CA_FIELD_QQ) {
    return acb_set_fmpq(ctx->arb, res, &x->q, prec);
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  if (f->kind == CA_FIELD_NF) {
    fmpz_poly_t *zp = (fmpz_poly_t *)ca_field_arena_alloc(arena, sizeof(fmpz_poly_t));
    acb_t *num = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    acb_t *den = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)zp == 0ULL || (u64)num == 0ULL || (u64)den == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    zp->coeffs = x->nf.coeffs;
    zp->length = x->nf.length;
    zp->alloc = x->nf.alloc;
    const acb_t *gen = &ctx->exts[f->ext_idxs[0ULL]].enclosure;
    if (ca_eval_fmpz_poly_acb(ctx, num, zp, gen, prec) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    arb_set_fmpz(&den->real, x->nf.den);
    arb_zero(&den->imag);
    u64 ok = acb_div(ctx->arb, res, num, den, prec);
    arena->top = saved_top;
    return ok;
  }
  acb_t *num = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *den = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)num == 0ULL || (u64)den == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (ca_eval_mpoly_from_cached(ctx, num, &x->mq.num, f, prec) == 0ULL ||
      ca_eval_mpoly_from_cached(ctx, den, &x->mq.den, f, prec) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 ok = acb_div(ctx->arb, res, num, den, prec);
  arena->top = saved_top;
  return ok;
}

/* Iteratively update cached certified enclosures of ctx->exts[0..ext_idx] to >= prec bits
   (topological order guarantees zero recursion) and return enclosure of ext_idx. */
u64 ca_field_eval_ext_acb(ca_ctx_t *ctx, acb_t *res, ulong ext_idx, ulong prec) {
  if (ext_idx >= ctx->ext_len || prec > 16777216ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  acb_t *arg_ball = (acb_t *)ca_field_arena_alloc(arena, 2ULL * sizeof(acb_t));
  if ((u64)arg_ball == 0ULL) {
    return 0ULL;
  }
  acb_t *tmp = arg_ball + 1;
  ulong wp = prec + 24ULL;
  ulong j = 0ULL;
  while (j <= ext_idx) {
    ca_ext_t *e = &ctx->exts[j];
    if (e->prec < prec) {
      if (e->kind == CA_EXT_PI) {
        if (arb_const_pi(ctx->arb, &tmp->real, wp) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        arb_zero(&tmp->imag);
        acb_set(&e->enclosure, tmp);
        e->prec = prec;
      } else if (e->kind == CA_EXT_LOG2) {
        if (arb_const_log2(ctx->arb, &tmp->real, wp) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        arb_zero(&tmp->imag);
        acb_set(&e->enclosure, tmp);
        e->prec = prec;
      } else if (e->kind == CA_EXT_QQBAR) {
        if (ca_qqbar_refine_acb(ctx, &e->enclosure, &e->qqbar.poly, wp) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        e->prec = prec;
      } else if (e->arg_idx != CA_NO_ARG) {
        if (ca_eval_ca_from_cached(ctx, arg_ball, &ctx->ext_args[e->arg_idx], wp) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        u64 ok = 0ULL;
        if (e->kind == CA_EXT_EXP) {
          ok = acb_exp(ctx->arb, tmp, arg_ball, wp);
        } else if (e->kind == CA_EXT_LOG) {
          ok = acb_log(ctx->arb, tmp, arg_ball, wp);
        } else if (e->kind == CA_EXT_SQRT) {
          ok = acb_sqrt(ctx->arb, tmp, arg_ball, wp);
        }
        if (ok == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
        acb_set(&e->enclosure, tmp);
        e->prec = prec;
      }
    }
    j = j + 1ULL;
  }
  acb_set(res, &ctx->exts[ext_idx].enclosure);
  arena->top = saved_top;
  return 1ULL;
}

/* Compute certified acb_t enclosure of arbitrary ca_t x at prec bits. */
u64 ca_eval_acb(ca_ctx_t *ctx, acb_t *res, const ca_t *x, ulong prec) {
  if (x->special != CA_SPECIAL_NONE) {
    acb_indeterminate(res);
    return 1ULL;
  }
  const ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind != CA_FIELD_QQ && f->len > 0ULL) {
    ulong max_ext = 0ULL;
    ulong k = 0ULL;
    while (k < f->len) {
      if (f->ext_idxs[k] > max_ext) {
        max_ext = f->ext_idxs[k];
      }
      k = k + 1ULL;
    }
    FlintArena *arena = ctx->poly->arena;
    ulong saved_top = arena->top;
    acb_t *dummy = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)dummy == 0ULL) {
      return 0ULL;
    }
    u64 ok = ca_field_eval_ext_acb(ctx, dummy, max_ext, prec);
    arena->top = saved_top;
    if (ok == 0ULL) {
      return 0ULL;
    }
  }
  return ca_eval_ca_from_cached(ctx, res, x, prec);
}
"

end

end LeanQbe.T.Examples.Flint.Src.CaField
