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
# FLINT / Calcium `ca` Exact Real & Complex Engine in Extended C0 (`Flint/Src/Ca.lean`)

High-fidelity port of upstream FLINT 3 / Calcium `src/ca/`:
* Constructors & coercions: `ca_zero`, `ca_one`, `ca_i`, `ca_pi`, `ca_set`, `ca_set_si`,
  `ca_set_fmpz`, `ca_set_fmpq`, `ca_set_qqbar`, `ca_get_fmpq`, `ca_get_acb`
* Exact field arithmetic & complex ops: `ca_neg`, `ca_add`, `ca_sub`, `ca_mul`, `ca_sqr`,
  `ca_inv`, `ca_div`, `ca_add_si`, `ca_sub_si`, `ca_mul_si`, `ca_div_si`, `ca_pow_ui`,
  `ca_pow_si`, `ca_conj`, `ca_re`, `ca_im`, `ca_abs2`, `ca_abs`
* Exact elementary functions with algebraic & log-product rewriting: `ca_sqrt` (prime-factored
  rationals, Gaussian/quadratic denesting, denominator-free conjugate-product reuse for
  `huge_expr.c`, monic radical ideals), `ca_exp`, `ca_sin`, `ca_cos`, `ca_log`, `ca_atan`,
  `ca_atanh`
* Rigorous three-valued zero-test & equality: `ca_check_is_zero` (symbolic ideal reduction +
  certified log-product `exp(S) = 1` & `|Im(S)| < 1` certification for `machin.c` + adaptive
  Arb enclosure doubling) and `ca_check_equal`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Ca

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! flintCa "
#include \"flint_ca_types.h\"

/* BigNum externs */
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);

/* Poly / Mpoly externs */
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_neg(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_q_add(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                            const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_sub(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                            const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_mul(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                            const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_inv(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a);
extern u64 fmpz_mpoly_q_div(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                            const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b);

/* Arb / Acb externs */
extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern u64 arb_mul_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x);
extern void acb_onei(acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern ulong acb_is_real(const acb_t *z);
extern u64 acb_neg(BiPool *pool, acb_t *res, const acb_t *z);
extern u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_log(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);

/* CaField externs */
extern u8 *ca_field_arena_alloc(FlintArena *arena, u64 bytes);
extern void ca_init(ca_t *x);
extern u64 ca_copy_struct(ca_ctx_t *ctx, ca_t *dst, const ca_t *src);
extern u64 ca_ctx_ext_find_or_add_const(ca_ctx_t *ctx, ulong *idx_out, ulong kind);
extern u64 ca_ctx_ext_find_or_add_qqbar(ca_ctx_t *ctx, ulong *idx_out, const qqbar_t *q);
extern u64 ca_ctx_ext_find_or_add_unary(ca_ctx_t *ctx, ulong *idx_out,
                                        ulong kind, const ca_t *arg);
extern u64 ca_ctx_field_nf_from_ext(ca_ctx_t *ctx, ulong *fidx_out, ulong ext_idx);
extern u64 ca_ctx_field_mpoly_from_exts(ca_ctx_t *ctx, ulong *fidx_out,
                                        const ulong *ext_idxs, ulong len);
extern u64 ca_reduce_in_field(ca_ctx_t *ctx, ca_t *x);
extern u64 ca_lift_to_field(ca_ctx_t *ctx, ca_t *res, const ca_t *x, ulong dst_fidx);
extern u64 ca_field_join(ca_ctx_t *ctx, ulong *fidx_out, ulong f1, ulong f2);
extern u64 ca_eval_acb(ca_ctx_t *ctx, acb_t *res, const ca_t *x, ulong prec);

/* ========== 1. Core Constructors & Coercions ========== */

void ca_zero(ca_ctx_t *ctx, ca_t *res) {
  (void)ctx;
  ca_init(res);
}

void ca_one(ca_ctx_t *ctx, ca_t *res) {
  (void)ctx;
  ca_init(res);
  res->q.num = BI_ONE;
  res->q.den = BI_ONE;
}

u64 ca_set(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  return ca_copy_struct(ctx, res, x);
}

u64 ca_set_si(ca_ctx_t *ctx, ca_t *res, slong v) {
  ca_init(res);
  u64 h = bi_from_i64(ctx->poly->pool, v);
  if (h == BI_OOM) {
    return 0ULL;
  }
  res->q.num = h;
  res->q.den = BI_ONE;
  return 1ULL;
}

u64 ca_set_fmpz(ca_ctx_t *ctx, ca_t *res, u64 z) {
  (void)ctx;
  ca_init(res);
  res->q.num = z;
  res->q.den = BI_ONE;
  return 1ULL;
}

u64 ca_set_fmpq(ca_ctx_t *ctx, ca_t *res, const BigRat *q) {
  (void)ctx;
  ca_init(res);
  res->q.num = q->num;
  res->q.den = q->den;
  return 1ULL;
}

u64 ca_get_fmpq(ca_ctx_t *ctx, BigRat *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    return 0ULL;
  }
  if (ctx->fields[x->field_idx].kind != CA_FIELD_QQ) {
    return 0ULL;
  }
  res->num = x->q.num;
  res->den = x->q.den;
  return 1ULL;
}

u64 ca_get_acb(ca_ctx_t *ctx, acb_t *res, const ca_t *x, ulong prec) {
  return ca_eval_acb(ctx, res, x, prec);
}

/* Construct ca_t representing generator ext_idx (NF for QQBAR, 1-var MPOLY otherwise). */
u64 ca_set_ext_gen(ca_ctx_t *ctx, ca_t *res, ulong ext_idx) {
  if (ext_idx >= ctx->ext_len) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  ulong *fslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)fslot == 0ULL || (u64)eslot == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  ca_init(res);
  if (ctx->exts[ext_idx].kind == CA_EXT_QQBAR) {
    if (ca_ctx_field_nf_from_ext(ctx, fslot, ext_idx) == 0ULL) {
      return 0ULL;
    }
    res->field_idx = *fslot;
    u64 *cs = (u64 *)ca_field_arena_alloc(arena, 16ULL);
    if ((u64)cs == 0ULL) {
      return 0ULL;
    }
    cs[0ULL] = BI_ZERO;
    cs[1ULL] = BI_ONE;
    res->nf.coeffs = cs;
    res->nf.den = BI_ONE;
    res->nf.length = 2ULL;
    res->nf.alloc = 2ULL;
    return 1ULL;
  }
  eslot[0ULL] = ext_idx;
  if (ca_ctx_field_mpoly_from_exts(ctx, fslot, eslot, 1ULL) == 0ULL) {
    return 0ULL;
  }
  ulong fidx = *fslot;
  ca_field_t *f = &ctx->fields[fidx];
  ulong nv = f->len;
  ulong pos = 0ULL;
  while (pos < nv && f->ext_idxs[pos] != ext_idx) {
    pos = pos + 1ULL;
  }
  if (pos >= nv) {
    return 0ULL;
  }
  res->field_idx = fidx;
  res->mq.num.nvars = nv;
  res->mq.den.nvars = nv;
  if (fmpz_mpoly_fit_length(arena, &res->mq.num, 1ULL) == 0ULL ||
      fmpz_mpoly_one(arena, &res->mq.den) == 0ULL) {
    return 0ULL;
  }
  res->mq.num.coeffs[0ULL] = BI_ONE;
  ulong v = 0ULL;
  while (v < nv) {
    res->mq.num.exps[v] = (v == pos) ? 1u : 0u;
    v = v + 1ULL;
  }
  res->mq.num.length = 1ULL;
  return 1ULL;
}

/* Upstream src/ca/set_qqbar.c: exact algebraic number coercion into ca_t. */
u64 ca_set_qqbar(ca_ctx_t *ctx, ca_t *res, const qqbar_t *q) {
  if (q->poly.length < 2ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->poly->pool;
  if (q->poly.length == 2ULL) {
    ca_init(res);
    u64 neg_c0 = bi_neg(pool, q->poly.coeffs[0ULL]);
    if (neg_c0 == BI_OOM) {
      return 0ULL;
    }
    return br_normalize(pool, &res->q, neg_c0, q->poly.coeffs[1ULL]);
  }
  FlintArena *arena = ctx->poly->arena;
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eslot == 0ULL) {
    return 0ULL;
  }
  if (ca_ctx_ext_find_or_add_qqbar(ctx, eslot, q) == 0ULL) {
    return 0ULL;
  }
  return ca_set_ext_gen(ctx, res, *eslot);
}

/* Imaginary unit i (canonical CA_EXT_QQBAR root of x^2 + 1 with Im > 0). */
u64 ca_i(ca_ctx_t *ctx, ca_t *res) {
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  qqbar_t *qi = (qqbar_t *)ca_field_arena_alloc(arena, sizeof(qqbar_t));
  u64 *cs = (u64 *)ca_field_arena_alloc(arena, 24ULL);
  if ((u64)qi == 0ULL || (u64)cs == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  cs[0ULL] = BI_ONE;
  cs[1ULL] = BI_ZERO;
  cs[2ULL] = BI_ONE;
  qi->poly.coeffs = cs;
  qi->poly.length = 3ULL;
  qi->poly.alloc = 3ULL;
  acb_onei(&qi->enclosure);
  return ca_set_qqbar(ctx, res, qi);
}

/* Constant pi (CA_EXT_PI). */
u64 ca_pi(ca_ctx_t *ctx, ca_t *res) {
  FlintArena *arena = ctx->poly->arena;
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eslot == 0ULL) {
    return 0ULL;
  }
  if (ca_ctx_ext_find_or_add_const(ctx, eslot, CA_EXT_PI) == 0ULL) {
    return 0ULL;
  }
  return ca_set_ext_gen(ctx, res, *eslot);
}

/* Constant log(2) (CA_EXT_LOG2). */
u64 ca_log2_const(ca_ctx_t *ctx, ca_t *res) {
  FlintArena *arena = ctx->poly->arena;
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eslot == 0ULL) {
    return 0ULL;
  }
  if (ca_ctx_ext_find_or_add_const(ctx, eslot, CA_EXT_LOG2) == 0ULL) {
    return 0ULL;
  }
  return ca_set_ext_gen(ctx, res, *eslot);
}

/* ========== 2. Exact Field Arithmetic ========== */

u64 ca_neg(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (ca_copy_struct(ctx, res, x) == 0ULL) {
    return 0ULL;
  }
  if (res->special != CA_SPECIAL_NONE) {
    return 1ULL;
  }
  ulong fkind = ctx->fields[res->field_idx].kind;
  if (fkind == CA_FIELD_QQ) {
    u64 nn = bi_neg(ctx->poly->pool, res->q.num);
    if (nn == BI_OOM) {
      return 0ULL;
    }
    res->q.num = nn;
    return 1ULL;
  }
  if (fkind == CA_FIELD_NF) {
    return fmpq_poly_neg(ctx->poly, &res->nf, &res->nf);
  }
  return fmpz_mpoly_neg(ctx->poly, &res->mq.num, &res->mq.num);
}

/* Shared add/sub in joined field (is_sub == 0 => add, 1 => sub; aliasing-safe). */
u64 ca_addsub(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y, ulong is_sub) {
  if (x->special != CA_SPECIAL_NONE || y->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  if (x->field_idx == 0ULL && y->field_idx == 0ULL) {
    u64 ok = (is_sub != 0ULL)
      ? br_sub(ctx->poly->pool, &res->q, (BigRat *)&x->q, (BigRat *)&y->q)
      : br_add(ctx->poly->pool, &res->q, (BigRat *)&x->q, (BigRat *)&y->q);
    res->field_idx = 0ULL;
    res->special = CA_SPECIAL_NONE;
    return ok;
  }
  if (x->field_idx == 0ULL && x->q.num == BI_ZERO) {
    return (is_sub != 0ULL) ? ca_neg(ctx, res, y) : ca_copy_struct(ctx, res, y);
  }
  if (y->field_idx == 0ULL && y->q.num == BI_ZERO) {
    return ca_copy_struct(ctx, res, x);
  }
  FlintArena *arena = ctx->poly->arena;
  ulong *fslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  ca_t *lx = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ly = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *out = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)fslot == 0ULL || (u64)lx == 0ULL || (u64)ly == 0ULL || (u64)out == 0ULL) {
    return 0ULL;
  }
  if (ca_field_join(ctx, fslot, x->field_idx, y->field_idx) == 0ULL) {
    return 0ULL;
  }
  ulong fidx = *fslot;
  if (ca_lift_to_field(ctx, lx, x, fidx) == 0ULL ||
      ca_lift_to_field(ctx, ly, y, fidx) == 0ULL) {
    return 0ULL;
  }
  ca_init(out);
  out->field_idx = fidx;
  ulong fkind = ctx->fields[fidx].kind;
  u64 ok = 0ULL;
  if (fkind == CA_FIELD_NF) {
    ok = (is_sub != 0ULL) ? fmpq_poly_sub(ctx->poly, &out->nf, &lx->nf, &ly->nf)
                          : fmpq_poly_add(ctx->poly, &out->nf, &lx->nf, &ly->nf);
  } else {
    ok = (is_sub != 0ULL) ? fmpz_mpoly_q_sub(ctx->poly, &out->mq, &lx->mq, &ly->mq)
                          : fmpz_mpoly_q_add(ctx->poly, &out->mq, &lx->mq, &ly->mq);
  }
  if (ok == 0ULL || ca_reduce_in_field(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return ca_copy_struct(ctx, res, out);
}

u64 ca_add(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y) {
  return ca_addsub(ctx, res, x, y, 0ULL);
}

u64 ca_sub(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y) {
  return ca_addsub(ctx, res, x, y, 1ULL);
}

u64 ca_mul(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y) {
  if (x->special != CA_SPECIAL_NONE || y->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  if ((x->field_idx == 0ULL && x->q.num == BI_ZERO) ||
      (y->field_idx == 0ULL && y->q.num == BI_ZERO)) {
    ca_init(res);
    return 1ULL;
  }
  if (x->field_idx == 0ULL && y->field_idx == 0ULL) {
    u64 ok = br_mul(ctx->poly->pool, &res->q, (BigRat *)&x->q, (BigRat *)&y->q);
    res->field_idx = 0ULL;
    res->special = CA_SPECIAL_NONE;
    return ok;
  }
  if (x->field_idx == 0ULL && x->q.num == BI_ONE && x->q.den == BI_ONE) {
    return ca_copy_struct(ctx, res, y);
  }
  if (y->field_idx == 0ULL && y->q.num == BI_ONE && y->q.den == BI_ONE) {
    return ca_copy_struct(ctx, res, x);
  }
  FlintArena *arena = ctx->poly->arena;
  ulong *fslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  ca_t *lx = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ly = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *out = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)fslot == 0ULL || (u64)lx == 0ULL || (u64)ly == 0ULL || (u64)out == 0ULL) {
    return 0ULL;
  }
  if (ca_field_join(ctx, fslot, x->field_idx, y->field_idx) == 0ULL) {
    return 0ULL;
  }
  ulong fidx = *fslot;
  if (ca_lift_to_field(ctx, lx, x, fidx) == 0ULL ||
      ca_lift_to_field(ctx, ly, y, fidx) == 0ULL) {
    return 0ULL;
  }
  ca_init(out);
  out->field_idx = fidx;
  ulong fkind = ctx->fields[fidx].kind;
  u64 ok = 0ULL;
  if (fkind == CA_FIELD_NF) {
    ok = fmpq_poly_mul(ctx->poly, &out->nf, &lx->nf, &ly->nf);
  } else {
    ok = fmpz_mpoly_q_mul(ctx->poly, &out->mq, &lx->mq, &ly->mq);
  }
  if (ok == 0ULL || ca_reduce_in_field(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return ca_copy_struct(ctx, res, out);
}

u64 ca_sqr(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  return ca_mul(ctx, res, x, x);
}

/* Helper: rationalize 1 / (c * x_v) when x_v satisfies monic x_v^2 - d = 0 (d nonzero int). */
u64 ca_inv_quad_monomial_fast(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind != CA_FIELD_MPOLY || f->is_vieta != 0ULL || x->mq.num.length != 1ULL) {
    return 0ULL;
  }
  ulong nv = x->mq.num.nvars;
  ulong single_v = nv;
  ulong v = 0ULL;
  while (v < nv) {
    u32 e = x->mq.num.exps[v];
    if (e == 1u) {
      if (single_v < nv) {
        return 0ULL;
      }
      single_v = v;
    } else if (e > 1u) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  if (single_v >= nv) {
    return 0ULL;
  }
  ca_ext_t *ext = &ctx->exts[f->ext_idxs[single_v]];
  if (ext->kind != CA_EXT_QQBAR || ext->qqbar.poly.length != 3ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->poly->pool;
  if (ext->qqbar.poly.coeffs[1ULL] != BI_ZERO ||
      bi_cmp(pool, ext->qqbar.poly.coeffs[2ULL], BI_ONE) != 0) {
    return 0ULL;
  }
  /* x_v^2 + c0 = 0 => x_v^2 = -c0 => 1 / x_v = x_v / (-c0). */
  u64 d = bi_neg(pool, ext->qqbar.poly.coeffs[0ULL]);
  if (d == BI_OOM || d == BI_ZERO) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ca_t *gen = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *den_ca = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *num_q = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *tmp = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)gen == 0ULL || (u64)den_ca == 0ULL || (u64)num_q == 0ULL || (u64)tmp == 0ULL) {
    return 0ULL;
  }
  /* x = (c * x_v) / D => 1/x = (D * x_v) / (c * d). */
  if (ca_set_ext_gen(ctx, gen, f->ext_idxs[single_v]) == 0ULL) {
    return 0ULL;
  }
  ca_init(num_q);
  num_q->field_idx = x->field_idx;
  num_q->mq.num.nvars = nv;
  num_q->mq.den.nvars = nv;
  if (fmpz_mpoly_one(arena, &num_q->mq.den) == 0ULL) {
    return 0ULL;
  }
  /* Copy x->mq.den as numerator poly */
  num_q->mq.num.coeffs = x->mq.den.coeffs;
  num_q->mq.num.exps = x->mq.den.exps;
  num_q->mq.num.length = x->mq.den.length;
  num_q->mq.num.alloc = x->mq.den.alloc;
  num_q->mq.num.nvars = nv;
  u64 cd = bi_mul(pool, x->mq.num.coeffs[0ULL], d);
  if (cd == BI_OOM) {
    return 0ULL;
  }
  ca_init(den_ca);
  if (br_normalize(pool, &den_ca->q, BI_ONE, cd) == 0ULL) {
    return 0ULL;
  }
  if (ca_mul(ctx, tmp, num_q, gen) == 0ULL) {
    return 0ULL;
  }
  return ca_mul(ctx, res, tmp, den_ca);
}

u64 ca_inv(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  ca_field_t *f = &ctx->fields[x->field_idx];
  BiPool *pool = ctx->poly->pool;
  if (f->kind == CA_FIELD_QQ) {
    u64 xn = x->q.num;
    u64 xd = x->q.den;
    if (xn == BI_ZERO) {
      ca_init(res);
      res->special = CA_SPECIAL_UINF;
      return 1ULL;
    }
    res->field_idx = 0ULL;
    res->special = CA_SPECIAL_NONE;
    return br_normalize(pool, &res->q, xd, xn);
  }
  FlintArena *arena = ctx->poly->arena;
  ca_t *out = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)out == 0ULL) {
    return 0ULL;
  }
  if (f->kind == CA_FIELD_NF) {
    if (x->nf.length == 0ULL) {
      ca_init(res);
      res->special = CA_SPECIAL_UINF;
      return 1ULL;
    }
    ca_init(out);
    out->field_idx = x->field_idx;
    if (fmpq_poly_invmod(ctx->poly, &out->nf, &x->nf, &f->nf_mod) == 0ULL) {
      return 0ULL;
    }
    if (ca_reduce_in_field(ctx, out) == 0ULL) {
      return 0ULL;
    }
    return ca_copy_struct(ctx, res, out);
  }
  if (x->mq.num.length == 0ULL) {
    ca_init(res);
    res->special = CA_SPECIAL_UINF;
    return 1ULL;
  }
  if (ca_inv_quad_monomial_fast(ctx, out, x) != 0ULL) {
    return ca_copy_struct(ctx, res, out);
  }
  ca_init(out);
  out->field_idx = x->field_idx;
  if (fmpz_mpoly_q_inv(ctx->poly, &out->mq, &x->mq) == 0ULL) {
    return 0ULL;
  }
  if (ca_reduce_in_field(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return ca_copy_struct(ctx, res, out);
}

u64 ca_div(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *yinv = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)yinv == 0ULL) {
    return 0ULL;
  }
  if (ca_inv(ctx, yinv, y) == 0ULL) {
    return 0ULL;
  }
  return ca_mul(ctx, res, x, yinv);
}

u64 ca_add_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v) {
  ca_t *yv = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)yv == 0ULL || ca_set_si(ctx, yv, v) == 0ULL) {
    return 0ULL;
  }
  return ca_add(ctx, res, x, yv);
}

u64 ca_sub_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v) {
  ca_t *yv = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)yv == 0ULL || ca_set_si(ctx, yv, v) == 0ULL) {
    return 0ULL;
  }
  return ca_sub(ctx, res, x, yv);
}

u64 ca_mul_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v) {
  ca_t *yv = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)yv == 0ULL || ca_set_si(ctx, yv, v) == 0ULL) {
    return 0ULL;
  }
  return ca_mul(ctx, res, x, yv);
}

u64 ca_div_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v) {
  ca_t *yv = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)yv == 0ULL || ca_set_si(ctx, yv, v) == 0ULL) {
    return 0ULL;
  }
  return ca_div(ctx, res, x, yv);
}

/* Exact binary exponentiation x^e (aliasing-safe). */
u64 ca_pow_ui(ca_ctx_t *ctx, ca_t *res, const ca_t *x, ulong e) {
  if (e == 0ULL) {
    ca_one(ctx, res);
    return 1ULL;
  }
  if (e == 1ULL) {
    return ca_copy_struct(ctx, res, x);
  }
  FlintArena *arena = ctx->poly->arena;
  ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *base = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)acc == 0ULL || (u64)base == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, acc);
  if (ca_copy_struct(ctx, base, x) == 0ULL) {
    return 0ULL;
  }
  ulong exp = e;
  while (exp != 0ULL) {
    if ((exp & 1ULL) != 0ULL) {
      if (ca_mul(ctx, acc, acc, base) == 0ULL) {
        return 0ULL;
      }
    }
    exp = exp >> 1ULL;
    if (exp != 0ULL) {
      if (ca_sqr(ctx, base, base) == 0ULL) {
        return 0ULL;
      }
    }
  }
  return ca_copy_struct(ctx, res, acc);
}

u64 ca_pow_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong e) {
  if (e >= 0) {
    return ca_pow_ui(ctx, res, x, (ulong)e);
  }
  ulong mag = (ulong)(0ULL - (u64)e);
  ca_t *tmp = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)tmp == 0ULL || ca_pow_ui(ctx, tmp, x, mag) == 0ULL) {
    return 0ULL;
  }
  return ca_inv(ctx, res, tmp);
}

/* ========== 3. Complex Conjugation, Re, Im, Abs2 ========== */

/* Helper: complex conjugate of a single extension generator ext_idx. */
u64 ca_conj_ext_gen(ca_ctx_t *ctx, ca_t *res, ulong ext_idx) {
  ca_ext_t *e = &ctx->exts[ext_idx];
  if (ca_set_ext_gen(ctx, res, ext_idx) == 0ULL) {
    return 0ULL;
  }
  if (e->kind == CA_EXT_PI || e->kind == CA_EXT_LOG2) {
    return 1ULL;
  }
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  if (e->kind == CA_EXT_QQBAR) {
    if (acb_is_real(&e->enclosure) != 0ULL) {
      return 1ULL;
    }
    ulong plen = e->qqbar.poly.length;
    if (plen == 3ULL &&
        bi_cmp(pool, e->qqbar.poly.coeffs[0ULL], BI_ONE) == 0 &&
        e->qqbar.poly.coeffs[1ULL] == BI_ZERO &&
        bi_cmp(pool, e->qqbar.poly.coeffs[2ULL], BI_ONE) == 0) {
      return ca_neg(ctx, res, res);
    }
    /* Non-real quadratic c2*z^2 + c1*z + c0 = 0 (Im(z) != 0): conj(z) = -c1/c2 - z in Q(z)! */
    if (plen == 3ULL) {
      acb_t *nb2 = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
      BigRat *tr = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
      ca_t *tr_c = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
      if ((u64)nb2 == 0ULL || (u64)tr == 0ULL || (u64)tr_c == 0ULL) {
        return 0ULL;
      }
      if (arb_is_positive(pool, &e->enclosure.imag) != 0ULL ||
          (acb_neg(pool, nb2, &e->enclosure) != 0ULL &&
           arb_is_positive(pool, &nb2->imag) != 0ULL)) {
        u64 neg_c1 = bi_neg(pool, e->qqbar.poly.coeffs[1ULL]);
        if (neg_c1 == BI_OOM ||
            br_normalize(pool, tr, neg_c1, e->qqbar.poly.coeffs[2ULL]) == 0ULL ||
            ca_set_fmpq(ctx, tr_c, tr) == 0ULL) {
          return 0ULL;
        }
        return ca_sub(ctx, res, tr_c, res);
      }
    }
    /* Certified unit-circle cyclotomic fast path (keeps conj(zeta) = 1/zeta in Q(zeta)):
       x^d +/- 1, or 1 + x + ... + x^d, or 1 - x + ... + (-1)^d x^d (d even). */
    if (plen >= 3ULL) {
      u64 c0 = e->qqbar.poly.coeffs[0ULL];
      u64 cd = e->qqbar.poly.coeffs[plen - 1ULL];
      ulong is_unit = 0ULL;
      if (bi_cmp(pool, cd, BI_ONE) == 0 &&
          (bi_cmp(pool, c0, BI_ONE) == 0 || bi_cmp(pool, c0, BI_NEG_ONE) == 0)) {
        ulong all_zero_mid = 1ULL;
        ulong all_one = 1ULL;
        ulong alt_one = 1ULL;
        ulong j = 0ULL;
        while (j < plen) {
          u64 cj = e->qqbar.poly.coeffs[j];
          if (j > 0ULL && j + 1ULL < plen && cj != BI_ZERO) {
            all_zero_mid = 0ULL;
          }
          if (bi_cmp(pool, cj, BI_ONE) != 0) {
            all_one = 0ULL;
          }
          u64 exp_alt = ((j & 1ULL) == 0ULL) ? BI_ONE : BI_NEG_ONE;
          if (bi_cmp(pool, cj, exp_alt) != 0) {
            alt_one = 0ULL;
          }
          j = j + 1ULL;
        }
        if (all_zero_mid != 0ULL || all_one != 0ULL || alt_one != 0ULL) {
          is_unit = 1ULL;
        }
      }
      if (is_unit != 0ULL) {
        return ca_inv(ctx, res, res);
      }
    }
    /* General non-real algebraic: exact conjugate qqbar (fresh poly copy, negated imag). */
    qqbar_t *qc = (qqbar_t *)ca_field_arena_alloc(arena, sizeof(qqbar_t));
    acb_t *nb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    u64 *cs_copy = (u64 *)ca_field_arena_alloc(arena, plen * 8ULL);
    if ((u64)qc == 0ULL || (u64)nb == 0ULL || (u64)cs_copy == 0ULL) {
      return 0ULL;
    }
    ulong j = 0ULL;
    while (j < plen) {
      cs_copy[j] = e->qqbar.poly.coeffs[j];
      j = j + 1ULL;
    }
    qc->poly.coeffs = cs_copy;
    qc->poly.length = plen;
    qc->poly.alloc = plen;
    if (acb_neg(pool, nb, &e->qqbar.enclosure) == 0ULL) {
      return 0ULL;
    }
    qc->enclosure.real.mid.mant = e->qqbar.enclosure.real.mid.mant;
    qc->enclosure.real.mid.exp = e->qqbar.enclosure.real.mid.exp;
    qc->enclosure.real.mid.special = e->qqbar.enclosure.real.mid.special;
    qc->enclosure.real.rad.man = e->qqbar.enclosure.real.rad.man;
    qc->enclosure.real.rad.exp = e->qqbar.enclosure.real.rad.exp;
    qc->enclosure.imag.mid.mant = nb->imag.mid.mant;
    qc->enclosure.imag.mid.exp = nb->imag.mid.exp;
    qc->enclosure.imag.mid.special = nb->imag.mid.special;
    qc->enclosure.imag.rad.man = nb->imag.rad.man;
    qc->enclosure.imag.rad.exp = nb->imag.rad.exp;
    return ca_set_qqbar(ctx, res, qc);
  }
  if (e->kind == CA_EXT_SQRT || e->kind == CA_EXT_EXP || e->kind == CA_EXT_LOG) {
    acb_t *ball = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)ball == 0ULL || ca_eval_acb(ctx, ball, res, 64ULL) == 0ULL) {
      return 0ULL;
    }
    if (acb_is_real(ball) != 0ULL) {
      return 1ULL;
    }
    if (arb_is_zero(&ball->real) != 0ULL) {
      return ca_neg(ctx, res, res);
    }
  }
  return 0ULL;
}

/* Helper: evaluate fmpz_mpoly_t p at ca_t values vals[0..nvars-1]. */
u64 ca_eval_mpoly_ca(ca_ctx_t *ctx, ca_t *res, const fmpz_mpoly_t *p, const ca_t *vals) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *term = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *vp = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)acc == 0ULL || (u64)term == 0ULL || (u64)vp == 0ULL) {
    return 0ULL;
  }
  ca_zero(ctx, acc);
  ulong nv = p->nvars;
  ulong i = 0ULL;
  while (i < p->length) {
    if (ca_set_fmpz(ctx, term, p->coeffs[i]) == 0ULL) {
      return 0ULL;
    }
    ulong v = 0ULL;
    while (v < nv) {
      u32 e = p->exps[i * nv + v];
      if (e != 0u) {
        if (ca_pow_ui(ctx, vp, &vals[v], (ulong)e) == 0ULL ||
            ca_mul(ctx, term, term, vp) == 0ULL) {
          return 0ULL;
        }
      }
      v = v + 1ULL;
    }
    if (ca_add(ctx, acc, acc, term) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return ca_copy_struct(ctx, res, acc);
}

/* Upstream src/ca/conj.c: exact complex conjugate (aliasing-safe). */
u64 ca_conj(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE || x->field_idx == 0ULL) {
    return ca_copy_struct(ctx, res, x);
  }
  ca_field_t *f = &ctx->fields[x->field_idx];
  FlintArena *arena = ctx->poly->arena;
  if (f->kind == CA_FIELD_NF) {
    ca_t *cg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *cc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)cg == 0ULL || (u64)acc == 0ULL || (u64)cc == 0ULL || (u64)den == 0ULL) {
      return 0ULL;
    }
    if (ca_conj_ext_gen(ctx, cg, f->ext_idxs[0ULL]) == 0ULL) {
      return 0ULL;
    }
    if (x->nf.length == 0ULL) {
      ca_zero(ctx, res);
      return 1ULL;
    }
    ulong i = x->nf.length - 1ULL;
    ca_set_fmpz(ctx, acc, x->nf.coeffs[i]);
    while (i > 0ULL) {
      i = i - 1ULL;
      if (ca_mul(ctx, acc, acc, cg) == 0ULL) {
        return 0ULL;
      }
      if (x->nf.coeffs[i] != BI_ZERO) {
        ca_set_fmpz(ctx, cc, x->nf.coeffs[i]);
        if (ca_add(ctx, acc, acc, cc) == 0ULL) {
          return 0ULL;
        }
      }
    }
    ca_set_fmpz(ctx, den, x->nf.den);
    return ca_div(ctx, res, acc, den);
  }
  ulong nv = f->len;
  ulong is_vieta = f->is_vieta;
  u64 vscale = f->vieta_scale;
  ca_t *cgens = (ca_t *)ca_field_arena_alloc(arena, nv * sizeof(ca_t));
  ca_t *num_v = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *den_v = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *vsc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)cgens == 0ULL || (u64)num_v == 0ULL || (u64)den_v == 0ULL || (u64)vsc == 0ULL) {
    return 0ULL;
  }
  if (is_vieta != 0ULL) {
    ca_set_fmpz(ctx, vsc, vscale);
  }
  ulong k = 0ULL;
  while (k < nv) {
    if (ca_conj_ext_gen(ctx, &cgens[k], f->ext_idxs[k]) == 0ULL) {
      return 0ULL;
    }
    if (is_vieta != 0ULL) {
      if (ca_mul(ctx, &cgens[k], &cgens[k], vsc) == 0ULL) {
        return 0ULL;
      }
    }
    k = k + 1ULL;
  }
  if (ca_eval_mpoly_ca(ctx, num_v, &x->mq.num, cgens) == 0ULL ||
      ca_eval_mpoly_ca(ctx, den_v, &x->mq.den, cgens) == 0ULL) {
    return 0ULL;
  }
  return ca_div(ctx, res, num_v, den_v);
}

u64 ca_re(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *cx = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *sum = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)cx == 0ULL || (u64)sum == 0ULL) {
    return 0ULL;
  }
  if (ca_conj(ctx, cx, x) == 0ULL || ca_add(ctx, sum, x, cx) == 0ULL) {
    return 0ULL;
  }
  return ca_div_si(ctx, res, sum, 2);
}

u64 ca_im(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *cx = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *diff = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *twoi = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)cx == 0ULL || (u64)diff == 0ULL || (u64)twoi == 0ULL) {
    return 0ULL;
  }
  if (ca_conj(ctx, cx, x) == 0ULL || ca_sub(ctx, diff, x, cx) == 0ULL ||
      ca_i(ctx, twoi) == 0ULL || ca_mul_si(ctx, twoi, twoi, 2) == 0ULL) {
    return 0ULL;
  }
  return ca_div(ctx, res, diff, twoi);
}

u64 ca_abs2(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  ca_t *cx = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)cx == 0ULL || ca_conj(ctx, cx, x) == 0ULL) {
    return 0ULL;
  }
  return ca_mul(ctx, res, x, cx);
}

/* ========== 4. Exact Square Root (Prime Factoring, Denesting, & Conjugate Reuse) ========== */

/* Exact non-negative integer square root test: returns 1 iff n = (*root_out)^2. */
u64 ca_bi_isqrt_exact(ca_ctx_t *ctx, u64 *root_out, u64 n) {
  BiPool *pool = ctx->poly->pool;
  if (bi_is_neg(pool, n) != 0ULL) {
    return 0ULL;
  }
  if (n == BI_ZERO || n == BI_ONE) {
    *root_out = n;
    return 1ULL;
  }
  /* Inline 62-bit fast path */
  if ((n & 1ULL) != 0ULL) {
    u64 v = n >> 1ULL;
    u64 x = 1ULL << 31ULL;
    u64 it = 0ULL;
    while (it < 40ULL) {
      u64 nxt = (x + v / x) >> 1ULL;
      if (nxt >= x) {
        break;
      }
      x = nxt;
      it = it + 1ULL;
    }
    while (x * x > v) {
      x = x - 1ULL;
    }
    while ((x + 1ULL) * (x + 1ULL) <= v) {
      x = x + 1ULL;
    }
    if (x * x == v) {
      u64 r = bi_from_i64(pool, (i64)x);
      if (r == BI_OOM) {
        return 0ULL;
      }
      *root_out = r;
      return 1ULL;
    }
    return 0ULL;
  }
  /* General BigInt Newton isqrt */
  u64 two = bi_from_i64(pool, 2);
  if (two == BI_OOM) {
    return 0ULL;
  }
  u64 x = n;
  u64 it = 0ULL;
  while (it < 256ULL) {
    u64 q = bi_divmod(pool, n, x, (u64 *)0ULL);
    if (q == BI_OOM) {
      return 0ULL;
    }
    u64 s = bi_add(pool, x, q);
    if (s == BI_OOM) {
      return 0ULL;
    }
    u64 nxt = bi_divmod(pool, s, two, (u64 *)0ULL);
    if (nxt == BI_OOM) {
      return 0ULL;
    }
    if (bi_cmp(pool, nxt, x) >= 0) {
      break;
    }
    x = nxt;
    it = it + 1ULL;
  }
  u64 sq = bi_mul(pool, x, x);
  if (sq == BI_OOM) {
    return 0ULL;
  }
  if (bi_cmp(pool, sq, n) == 0) {
    *root_out = x;
    return 1ULL;
  }
  return 0ULL;
}

/* Exact rational square test: returns 1 iff q >= 0 and q = (*root_out)^2. */
u64 ca_br_sqrt_exact(ca_ctx_t *ctx, BigRat *root_out, const BigRat *q) {
  BiPool *pool = ctx->poly->pool;
  if (bi_is_neg(pool, q->num) != 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ulong saved_top = arena->top;
  u64 *rn = (u64 *)ca_field_arena_alloc(arena, 8ULL);
  u64 *rd = (u64 *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)rn == 0ULL || (u64)rd == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (ca_bi_isqrt_exact(ctx, rn, q->num) == 0ULL ||
      ca_bi_isqrt_exact(ctx, rd, q->den) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  root_out->num = *rn;
  root_out->den = *rd;
  arena->top = saved_top;
  return 1ULL;
}

/* Construct canonical sqrt(d) as CA_EXT_QQBAR (x^2 - d = 0, positive real) for squarefree d > 1. */
u64 ca_sqrt_squarefree_int(ca_ctx_t *ctx, ca_t *res, u64 d) {
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  qqbar_t *qd = (qqbar_t *)ca_field_arena_alloc(arena, sizeof(qqbar_t));
  u64 *cs = (u64 *)ca_field_arena_alloc(arena, 24ULL);
  arb_t *db = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
  if ((u64)qd == 0ULL || (u64)cs == 0ULL || (u64)db == 0ULL) {
    return 0ULL;
  }
  u64 neg_d = bi_neg(pool, d);
  if (neg_d == BI_OOM) {
    return 0ULL;
  }
  cs[0ULL] = neg_d;
  cs[1ULL] = BI_ZERO;
  cs[2ULL] = BI_ONE;
  qd->poly.coeffs = cs;
  qd->poly.length = 3ULL;
  qd->poly.alloc = 3ULL;
  arb_set_fmpz(db, d);
  if (arb_sqrt(ctx->arb, &qd->enclosure.real, db, 128ULL) == 0ULL ||
      arb_is_positive(pool, &qd->enclosure.real) == 0ULL) {
    return 0ULL;
  }
  arb_zero(&qd->enclosure.imag);
  return ca_set_qqbar(ctx, res, qd);
}

/* Exact sqrt(n) for positive BigInt n > 0 via small-prime squarefree factorization. */
u64 ca_sqrt_pos_int(ca_ctx_t *ctx, ca_t *res, u64 n) {
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  u64 *rslot = (u64 *)ca_field_arena_alloc(arena, 8ULL);
  u64 *rem_slot = (u64 *)ca_field_arena_alloc(arena, 8ULL);
  ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *fac = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)rslot == 0ULL || (u64)rem_slot == 0ULL || (u64)acc == 0ULL || (u64)fac == 0ULL) {
    return 0ULL;
  }
  if (ca_bi_isqrt_exact(ctx, rslot, n) != 0ULL) {
    return ca_set_fmpz(ctx, res, *rslot);
  }
  u64 sq_part = BI_ONE;
  u64 cur = n;
  ca_one(ctx, acc);
  ulong p = 2ULL;
  while (p <= 1000ULL && bi_cmp(pool, cur, BI_ONE) > 0) {
    u64 ph = bi_from_i64(pool, (i64)p);
    if (ph == BI_OOM) {
      return 0ULL;
    }
    u64 q = bi_divmod(pool, cur, ph, rem_slot);
    if (q == BI_OOM) {
      return 0ULL;
    }
    if (*rem_slot == BI_ZERO) {
      ulong cnt = 0ULL;
      while (*rem_slot == BI_ZERO) {
        cur = q;
        cnt = cnt + 1ULL;
        q = bi_divmod(pool, cur, ph, rem_slot);
        if (q == BI_OOM) {
          return 0ULL;
        }
      }
      ulong pairs = cnt >> 1ULL;
      while (pairs > 0ULL) {
        sq_part = bi_mul(pool, sq_part, ph);
        if (sq_part == BI_OOM) {
          return 0ULL;
        }
        pairs = pairs - 1ULL;
      }
      if ((cnt & 1ULL) != 0ULL) {
        if (ca_sqrt_squarefree_int(ctx, fac, ph) == 0ULL ||
            ca_mul(ctx, acc, acc, fac) == 0ULL) {
          return 0ULL;
        }
      }
    }
    p = (p == 2ULL) ? 3ULL : (p + 2ULL);
  }
  if (bi_cmp(pool, cur, BI_ONE) > 0) {
    if (ca_bi_isqrt_exact(ctx, rslot, cur) != 0ULL) {
      sq_part = bi_mul(pool, sq_part, *rslot);
      if (sq_part == BI_OOM) {
        return 0ULL;
      }
    } else {
      if (ca_sqrt_squarefree_int(ctx, fac, cur) == 0ULL ||
          ca_mul(ctx, acc, acc, fac) == 0ULL) {
        return 0ULL;
      }
    }
  }
  ca_set_fmpz(ctx, fac, sq_part);
  return ca_mul(ctx, res, acc, fac);
}

/* Exact sqrt(q) for rational q = num / den (extracts i if q < 0). */
u64 ca_sqrt_rat(ca_ctx_t *ctx, ca_t *res, const BigRat *q) {
  if (q->num == BI_ZERO) {
    ca_zero(ctx, res);
    return 1ULL;
  }
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  u64 is_neg = bi_is_neg(pool, q->num);
  u64 abs_n = (is_neg != 0ULL) ? bi_neg(pool, q->num) : q->num;
  if (abs_n == BI_OOM) {
    return 0ULL;
  }
  u64 nd = bi_mul(pool, abs_n, q->den);
  if (nd == BI_OOM) {
    return 0ULL;
  }
  ca_t *sr = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *den_c = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)sr == 0ULL || (u64)den_c == 0ULL || (u64)ic == 0ULL) {
    return 0ULL;
  }
  if (ca_sqrt_pos_int(ctx, sr, nd) == 0ULL) {
    return 0ULL;
  }
  ca_set_fmpz(ctx, den_c, q->den);
  if (ca_div(ctx, sr, sr, den_c) == 0ULL) {
    return 0ULL;
  }
  if (is_neg != 0ULL) {
    if (ca_i(ctx, ic) == 0ULL || ca_mul(ctx, sr, sr, ic) == 0ULL) {
      return 0ULL;
    }
  }
  return ca_copy_struct(ctx, res, sr);
}

/* Helper: choose sign of candidate cand so cand matches principal acb_sqrt(x_ball). */
u64 ca_certify_sqrt_sign(ca_ctx_t *ctx, ca_t *cand, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  acb_t *xb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *tb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *cb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  acb_t *ncb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)xb == 0ULL || (u64)tb == 0ULL || (u64)cb == 0ULL || (u64)ncb == 0ULL) {
    return 0ULL;
  }
  ulong prec = 64ULL;
  while (prec <= 512ULL) {
    if (ca_eval_acb(ctx, xb, x, prec) == 0ULL ||
        acb_sqrt(ctx->arb, tb, xb, prec) == 0ULL ||
        ca_eval_acb(ctx, cb, cand, prec) == 0ULL ||
        acb_neg(ctx->poly->pool, ncb, cb) == 0ULL) {
      return 0ULL;
    }
    ulong ov_pos = acb_overlaps(ctx->arb, cb, tb);
    ulong ov_neg = acb_overlaps(ctx->arb, ncb, tb);
    if (ov_pos != 0ULL && ov_neg == 0ULL) {
      return 1ULL;
    }
    if (ov_neg != 0ULL && ov_pos == 0ULL) {
      return ca_neg(ctx, cand, cand);
    }
    prec = prec << 1ULL;
  }
  return 0ULL;
}

/* Helper: Gaussian-rational & quadratic-real denesting for sqrt(a + b * gen).
   Returns 1 on successful denesting (writing res), 0 if not denestable. */
u64 ca_sqrt_denest_nf(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind != CA_FIELD_NF || x->nf.length != 2ULL) {
    return 0ULL;
  }
  ca_ext_t *e = &ctx->exts[f->ext_idxs[0ULL]];
  if (e->kind != CA_EXT_QQBAR || e->qqbar.poly.length != 3ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->poly->pool;
  if (e->qqbar.poly.coeffs[1ULL] != BI_ZERO ||
      bi_cmp(pool, e->qqbar.poly.coeffs[2ULL], BI_ONE) != 0) {
    return 0ULL;
  }
  /* gen^2 = d = -poly[0] */
  u64 d_bi = bi_neg(pool, e->qqbar.poly.coeffs[0ULL]);
  if (d_bi == BI_OOM) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BigRat *a = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *b = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *d_r = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *a2 = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *b2 = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *db2 = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *norm = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *c = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *half_p = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *half_m = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  BigRat *two_r = (BigRat *)ca_field_arena_alloc(arena, sizeof(BigRat));
  if ((u64)a == 0ULL || (u64)b == 0ULL || (u64)d_r == 0ULL || (u64)a2 == 0ULL ||
      (u64)b2 == 0ULL || (u64)db2 == 0ULL || (u64)norm == 0ULL || (u64)c == 0ULL ||
      (u64)half_p == 0ULL || (u64)half_m == 0ULL || (u64)two_r == 0ULL) {
    return 0ULL;
  }
  if (br_normalize(pool, a, x->nf.coeffs[0ULL], x->nf.den) == 0ULL ||
      br_normalize(pool, b, x->nf.coeffs[1ULL], x->nf.den) == 0ULL ||
      br_from_i64(pool, two_r, 2) == 0ULL) {
    return 0ULL;
  }
  d_r->num = d_bi;
  d_r->den = BI_ONE;
  if (br_mul(pool, a2, a, a) == 0ULL || br_mul(pool, b2, b, b) == 0ULL ||
      br_mul(pool, db2, d_r, b2) == 0ULL || br_sub(pool, norm, a2, db2) == 0ULL) {
    return 0ULL;
  }
  if (ca_br_sqrt_exact(ctx, c, norm) == 0ULL) {
    return 0ULL;
  }
  /* Case 1: Gaussian rational (d == -1, x = a + b*(+/-i)): u=sqrt((c+a)/2), v=sqrt((c-a)/2). */
  if (bi_cmp(pool, d_bi, BI_NEG_ONE) == 0) {
    acb_t *neg_enc = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    ca_t *cand = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)neg_enc == 0ULL || (u64)cand == 0ULL) {
      return 0ULL;
    }
    ulong gen_neg = 0ULL;
    if (arb_is_positive(pool, &e->enclosure.imag) != 0ULL) {
      gen_neg = 0ULL;
    } else if (acb_neg(pool, neg_enc, &e->enclosure) != 0ULL &&
               arb_is_positive(pool, &neg_enc->imag) != 0ULL) {
      gen_neg = 1ULL;
    } else {
      return 0ULL;
    }
    if (br_add(pool, half_p, c, a) == 0ULL || br_div(pool, half_p, half_p, two_r) == 0ULL ||
        br_sub(pool, half_m, c, a) == 0ULL || br_div(pool, half_m, half_m, two_r) == 0ULL) {
      return 0ULL;
    }
    ca_t *u = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *v = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)ic == 0ULL) {
      return 0ULL;
    }
    if (ca_sqrt_rat(ctx, u, half_p) == 0ULL || ca_sqrt_rat(ctx, v, half_m) == 0ULL ||
        ca_i(ctx, ic) == 0ULL || ca_mul(ctx, v, v, ic) == 0ULL) {
      return 0ULL;
    }
    ulong b_neg = (bi_is_neg(pool, b->num) != 0ULL) ? 1ULL : 0ULL;
    ulong eff_neg = b_neg ^ gen_neg;
    if (eff_neg != 0ULL) {
      if (ca_sub(ctx, cand, u, v) == 0ULL) {
        return 0ULL;
      }
    } else {
      if (ca_add(ctx, cand, u, v) == 0ULL) {
        return 0ULL;
      }
    }
    if (ca_certify_sqrt_sign(ctx, cand, x) == 0ULL) {
      return 0ULL;
    }
    return ca_copy_struct(ctx, res, cand);
  }
  /* Case 2: Real quadratic (d > 0, a > 0, norm = a^2 - d*b^2 = c^2 > 0):
     sqrt(a + b*(+/-sqrt(d))) = sqrt((a+c)/2) + sgn(b * gen)*sqrt((a-c)/2). */
  if (bi_is_neg(pool, d_bi) == 0ULL && bi_is_neg(pool, a->num) == 0ULL && a->num != BI_ZERO) {
    acb_t *neg_enc = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    ca_t *cand = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)neg_enc == 0ULL || (u64)cand == 0ULL) {
      return 0ULL;
    }
    ulong gen_neg = 0ULL;
    if (arb_is_positive(pool, &e->enclosure.real) != 0ULL) {
      gen_neg = 0ULL;
    } else if (acb_neg(pool, neg_enc, &e->enclosure) != 0ULL &&
               arb_is_positive(pool, &neg_enc->real) != 0ULL) {
      gen_neg = 1ULL;
    } else {
      return 0ULL;
    }
    if (br_add(pool, half_p, a, c) == 0ULL || br_div(pool, half_p, half_p, two_r) == 0ULL ||
        br_sub(pool, half_m, a, c) == 0ULL || br_div(pool, half_m, half_m, two_r) == 0ULL) {
      return 0ULL;
    }
    if (bi_is_neg(pool, half_m->num) != 0ULL) {
      return 0ULL;
    }
    ca_t *u = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *v = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)u == 0ULL || (u64)v == 0ULL) {
      return 0ULL;
    }
    if (ca_sqrt_rat(ctx, u, half_p) == 0ULL || ca_sqrt_rat(ctx, v, half_m) == 0ULL) {
      return 0ULL;
    }
    ulong b_neg = (bi_is_neg(pool, b->num) != 0ULL) ? 1ULL : 0ULL;
    ulong eff_neg = b_neg ^ gen_neg;
    if (eff_neg != 0ULL) {
      if (ca_sub(ctx, cand, u, v) == 0ULL) {
        return 0ULL;
      }
    } else {
      if (ca_add(ctx, cand, u, v) == 0ULL) {
        return 0ULL;
      }
    }
    if (ca_certify_sqrt_sign(ctx, cand, x) == 0ULL) {
      return 0ULL;
    }
    return ca_copy_struct(ctx, res, cand);
  }
  return 0ULL;
}

/* Upstream src/ca/sqrt.c: exact square root with prime factoring, denesting, conjugate-product
   reuse (denominator-free for huge_expr.c), and monic radical ideal adjoining. */
u64 ca_sqrt(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ca_t *xin = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)xin == 0ULL) {
    return 0ULL;
  }
  if (ctx->fields[x->field_idx].is_vieta != 0ULL) {
    ca_field_t *xf0 = &ctx->fields[x->field_idx];
    ulong xlen = xf0->len;
    ulong *ufslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
    ulong *ebuf = (ulong *)ca_field_arena_alloc(arena, xlen * 8ULL);
    if ((u64)ufslot == 0ULL || (u64)ebuf == 0ULL) {
      return 0ULL;
    }
    ulong ui = 0ULL;
    while (ui < xlen) {
      ebuf[ui] = xf0->ext_idxs[ui];
      ui = ui + 1ULL;
    }
    if (ca_ctx_field_mpoly_from_exts(ctx, ufslot, ebuf, xlen) == 0ULL ||
        ca_lift_to_field(ctx, xin, x, *ufslot) == 0ULL) {
      return 0ULL;
    }
  } else {
    if (ca_copy_struct(ctx, xin, x) == 0ULL) {
      return 0ULL;
    }
  }
  if (xin->field_idx == 0ULL) {
    return ca_sqrt_rat(ctx, res, &xin->q);
  }
  if (ca_sqrt_denest_nf(ctx, res, xin) != 0ULL) {
    return 1ULL;
  }
  ca_t *prod = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *rat = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *w = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *g = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *cand = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)prod == 0ULL || (u64)rat == 0ULL || (u64)w == 0ULL ||
      (u64)g == 0ULL || (u64)cand == 0ULL) {
    return 0ULL;
  }
  /* Conjugate-product & rational-ratio reuse against existing CA_EXT_SQRT generators. */
  ulong k = 0ULL;
  while (k < ctx->ext_len) {
    ca_ext_t *ek = &ctx->exts[k];
    if (ek->kind == CA_EXT_SQRT && ek->arg_idx != CA_NO_ARG) {
      const ca_t *rk = &ctx->ext_args[ek->arg_idx];
      if (ca_mul(ctx, prod, xin, rk) != 0ULL && prod->special == CA_SPECIAL_NONE &&
          prod->field_idx == 0ULL && prod->q.num != BI_ZERO) {
        /* xin * rk = q (rational) => sqrt(xin) = +/-(sqrt(q) * xin / q) * g_k (no g_k in den!). */
        if (ca_sqrt_rat(ctx, w, &prod->q) != 0ULL &&
            ca_mul(ctx, cand, w, xin) != 0ULL &&
            ca_div(ctx, cand, cand, prod) != 0ULL &&
            ca_set_ext_gen(ctx, g, k) != 0ULL &&
            ca_mul(ctx, cand, cand, g) != 0ULL &&
            ca_certify_sqrt_sign(ctx, cand, xin) != 0ULL) {
          return ca_copy_struct(ctx, res, cand);
        }
      }
      if (ca_div(ctx, rat, xin, rk) != 0ULL && rat->special == CA_SPECIAL_NONE &&
          rat->field_idx == 0ULL && rat->q.num != BI_ZERO) {
        /* xin / rk = q (rational) => sqrt(xin) = +/-sqrt(q) * g_k. */
        if (ca_sqrt_rat(ctx, w, &rat->q) != 0ULL &&
            ca_set_ext_gen(ctx, g, k) != 0ULL &&
            ca_mul(ctx, cand, w, g) != 0ULL &&
            ca_certify_sqrt_sign(ctx, cand, xin) != 0ULL) {
          return ca_copy_struct(ctx, res, cand);
        }
      }
    }
    k = k + 1ULL;
  }
  /* Clear denominator so stored radicand is integral (den == 1 => monic ideal x_0^2 - rad = 0). */
  ca_t *rad = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *scale = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)rad == 0ULL || (u64)scale == 0ULL || (u64)eslot == 0ULL) {
    return 0ULL;
  }
  ca_field_t *xf = &ctx->fields[xin->field_idx];
  ca_one(ctx, scale);
  if (xf->kind == CA_FIELD_NF && bi_cmp(pool, xin->nf.den, BI_ONE) != 0) {
    ca_set_fmpz(ctx, scale, xin->nf.den);
    if (ca_mul(ctx, rad, xin, scale) == 0ULL || ca_mul(ctx, rad, rad, scale) == 0ULL) {
      return 0ULL;
    }
  } else if (xf->kind == CA_FIELD_MPOLY && fmpz_mpoly_is_one(pool, &xin->mq.den) == 0ULL) {
    ca_init(scale);
    scale->field_idx = xin->field_idx;
    scale->mq.num.coeffs = xin->mq.den.coeffs;
    scale->mq.num.exps = xin->mq.den.exps;
    scale->mq.num.length = xin->mq.den.length;
    scale->mq.num.alloc = xin->mq.den.alloc;
    scale->mq.num.nvars = xin->mq.den.nvars;
    scale->mq.den.nvars = xin->mq.den.nvars;
    if (fmpz_mpoly_one(arena, &scale->mq.den) == 0ULL ||
        ca_mul(ctx, rad, xin, scale) == 0ULL || ca_mul(ctx, rad, rad, scale) == 0ULL) {
      return 0ULL;
    }
  } else {
    if (ca_copy_struct(ctx, rad, xin) == 0ULL) {
      return 0ULL;
    }
  }
  if (ca_ctx_ext_find_or_add_unary(ctx, eslot, CA_EXT_SQRT, rad) == 0ULL ||
      ca_set_ext_gen(ctx, cand, *eslot) == 0ULL) {
    return 0ULL;
  }
  if (!(scale->field_idx == 0ULL && scale->q.num == BI_ONE && scale->q.den == BI_ONE)) {
    if (ca_div(ctx, cand, cand, scale) == 0ULL) {
      return 0ULL;
    }
  }
  if (ca_certify_sqrt_sign(ctx, cand, xin) == 0ULL) {
    return 0ULL;
  }
  return ca_copy_struct(ctx, res, cand);
}

u64 ca_abs(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  ca_t *a2 = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)a2 == 0ULL || ca_abs2(ctx, a2, x) == 0ULL) {
    return 0ULL;
  }
  return ca_sqrt(ctx, res, a2);
}

/* ========== 5. Roots of Unity, Exp, Sin, Cos, Log, Atan, Atanh ========== */

/* Exact root of unity exp(2 * pi * i * p / q) for q >= 1.
   Uses exact Q(i, sqrt(2), sqrt(3)) forms for q in {1, 2, 3, 4, 6, 8, 12} and Phi_q otherwise. */
u64 ca_root_of_unity(ca_ctx_t *ctx, ca_t *res, slong p_in, ulong q_in) {
  if (q_in == 0ULL || q_in >= 4611686018427387904ULL) {
    return 0ULL;
  }
  slong qs = (slong)q_in;
  slong pm = p_in % qs;
  if (pm < 0) {
    pm = pm + qs;
  }
  ulong p = (ulong)pm;
  ulong q = q_in;
  /* Reduce p / q by gcd */
  ulong u = p;
  ulong v = q;
  while (v != 0ULL) {
    ulong t = u % v;
    u = v;
    v = t;
  }
  if (u > 1ULL) {
    p = p / u;
    q = q / u;
  }
  if (q == 1ULL) {
    ca_one(ctx, res);
    return 1ULL;
  }
  if (q == 2ULL) {
    return ca_set_si(ctx, res, -1);
  }
  FlintArena *arena = ctx->poly->arena;
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *s = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *t = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ic == 0ULL || (u64)s == 0ULL || (u64)t == 0ULL) {
    return 0ULL;
  }
  if (q == 4ULL) {
    if (ca_i(ctx, ic) == 0ULL) {
      return 0ULL;
    }
    return (p == 1ULL) ? ca_copy_struct(ctx, res, ic) : ca_neg(ctx, res, ic);
  }
  if (q == 3ULL || q == 6ULL) {
    /* e^{2pi i p / 6}: p=1 -> (1+i*s3)/2, p=2 -> (-1+i*s3)/2, p=4/5 conjugate. */
    ulong p6 = (q == 3ULL) ? (p * 2ULL) : p;
    slong re_s = (p6 == 1ULL || p6 == 5ULL) ? 1 : -1;
    slong im_s = (p6 == 1ULL || p6 == 2ULL) ? 1 : -1;
    if (ca_set_si(ctx, t, 3) == 0ULL || ca_sqrt(ctx, s, t) == 0ULL ||
        ca_i(ctx, ic) == 0ULL || ca_mul(ctx, s, s, ic) == 0ULL ||
        ca_mul_si(ctx, s, s, im_s) == 0ULL || ca_add_si(ctx, s, s, re_s) == 0ULL) {
      return 0ULL;
    }
    return ca_div_si(ctx, res, s, 2);
  }
  if (q == 8ULL) {
    slong re_s = (p == 1ULL || p == 7ULL) ? 1 : -1;
    slong im_s = (p == 1ULL || p == 3ULL) ? 1 : -1;
    if (ca_i(ctx, ic) == 0ULL || ca_mul_si(ctx, ic, ic, im_s) == 0ULL ||
        ca_add_si(ctx, ic, ic, re_s) == 0ULL ||
        ca_set_si(ctx, t, 2) == 0ULL || ca_sqrt(ctx, s, t) == 0ULL) {
      return 0ULL;
    }
    return ca_div(ctx, res, ic, s);
  }
  if (q == 12ULL) {
    /* p in {1, 5, 7, 11}: (+/-sqrt(3) +/- i) / 2 */
    slong re_s = (p == 1ULL || p == 11ULL) ? 1 : -1;
    slong im_s = (p == 1ULL || p == 5ULL) ? 1 : -1;
    if (ca_set_si(ctx, t, 3) == 0ULL || ca_sqrt(ctx, s, t) == 0ULL ||
        ca_mul_si(ctx, s, s, re_s) == 0ULL || ca_i(ctx, ic) == 0ULL ||
        ca_mul_si(ctx, ic, ic, im_s) == 0ULL || ca_add(ctx, s, s, ic) == 0ULL) {
      return 0ULL;
    }
    return ca_div_si(ctx, res, s, 2);
  }
  /* General cyclotomic root of unity via certified qqbar_root_of_unity. */
  qqbar_t *qz = (qqbar_t *)ca_field_arena_alloc(arena, sizeof(qqbar_t));
  if ((u64)qz == 0ULL) {
    return 0ULL;
  }
  qqbar_init(qz);
  if (qqbar_root_of_unity(ctx->qctx, qz, (slong)p, q) == 0ULL) {
    return 0ULL;
  }
  return ca_set_qqbar(ctx, res, qz);
}

/* Helper: exact exp(term) for a single additive term (checks i*pi*p/q, m*log(u), m*exp_arg). */
u64 ca_exp_single(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  if (x->field_idx == 0ULL && x->q.num == BI_ZERO) {
    ca_one(ctx, res);
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ca_t *ipi = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *pi_c = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ratio = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ipi == 0ULL || (u64)pi_c == 0ULL || (u64)ratio == 0ULL) {
    return 0ULL;
  }
  /* 1. Check if x / (i * pi) is rational p / q with |q| <= 128 => root of unity. */
  if (ca_i(ctx, ipi) != 0ULL && ca_pi(ctx, pi_c) != 0ULL &&
      ca_mul(ctx, ipi, ipi, pi_c) != 0ULL && ca_div(ctx, ratio, x, ipi) != 0ULL &&
      ratio->special == CA_SPECIAL_NONE && ratio->field_idx == 0ULL) {
    if ((ratio->q.num & 1ULL) != 0ULL && (ratio->q.den & 1ULL) != 0ULL) {
      slong p_val = (slong)((i64)ratio->q.num >> 1);
      ulong q_val = ratio->q.den >> 1ULL;
      if (q_val >= 1ULL && q_val <= 128ULL) {
        return ca_root_of_unity(ctx, res, p_val, 2ULL * q_val);
      }
    }
  }
  /* 2. Check if x is an integer multiple m * ext for CA_EXT_LOG2, CA_EXT_LOG, or CA_EXT_EXP. */
  ulong k = 0ULL;
  while (k < ctx->ext_len) {
    ca_ext_t *ek = &ctx->exts[k];
    if (ek->kind == CA_EXT_LOG2 || (ek->kind == CA_EXT_LOG && ek->arg_idx != CA_NO_ARG)) {
      if (ca_set_ext_gen(ctx, pi_c, k) != 0ULL && ca_div(ctx, ratio, x, pi_c) != 0ULL &&
          ratio->special == CA_SPECIAL_NONE && ratio->field_idx == 0ULL &&
          bi_cmp(pool, ratio->q.den, BI_ONE) == 0 && (ratio->q.num & 1ULL) != 0ULL) {
        slong m = (slong)((i64)ratio->q.num >> 1);
        if (m >= -64 && m <= 64) {
          if (ek->kind == CA_EXT_LOG2) {
            if (ca_set_si(ctx, pi_c, 2) == 0ULL) {
              return 0ULL;
            }
            return ca_pow_si(ctx, res, pi_c, m);
          }
          return ca_pow_si(ctx, res, &ctx->ext_args[ek->arg_idx], m);
        }
      }
    } else if (ek->kind == CA_EXT_EXP && ek->arg_idx != CA_NO_ARG) {
      if (ca_div(ctx, ratio, x, &ctx->ext_args[ek->arg_idx]) != 0ULL &&
          ratio->special == CA_SPECIAL_NONE && ratio->field_idx == 0ULL &&
          bi_cmp(pool, ratio->q.den, BI_ONE) == 0 && (ratio->q.num & 1ULL) != 0ULL) {
        slong m = (slong)((i64)ratio->q.num >> 1);
        if (m >= -64 && m <= 64) {
          if (ca_set_ext_gen(ctx, pi_c, k) == 0ULL) {
            return 0ULL;
          }
          return ca_pow_si(ctx, res, pi_c, m);
        }
      }
    }
    k = k + 1ULL;
  }
  /* 3. Adjoin new CA_EXT_EXP(arg), lifting Vieta-scaled inputs to an unscaled field first. */
  ca_t *arg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)arg == 0ULL) {
    return 0ULL;
  }
  if (ctx->fields[x->field_idx].is_vieta != 0ULL) {
    ca_field_t *xf0 = &ctx->fields[x->field_idx];
    ulong xlen = xf0->len;
    ulong *ufslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
    ulong *ebuf = (ulong *)ca_field_arena_alloc(arena, xlen * 8ULL);
    if ((u64)ufslot == 0ULL || (u64)ebuf == 0ULL) {
      return 0ULL;
    }
    ulong ui = 0ULL;
    while (ui < xlen) {
      ebuf[ui] = xf0->ext_idxs[ui];
      ui = ui + 1ULL;
    }
    if (ca_ctx_field_mpoly_from_exts(ctx, ufslot, ebuf, xlen) == 0ULL ||
        ca_lift_to_field(ctx, arg, x, *ufslot) == 0ULL) {
      return 0ULL;
    }
  } else {
    if (ca_copy_struct(ctx, arg, x) == 0ULL) {
      return 0ULL;
    }
  }
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eslot == 0ULL || ca_ctx_ext_find_or_add_unary(ctx, eslot, CA_EXT_EXP, arg) == 0ULL) {
    return 0ULL;
  }
  return ca_set_ext_gen(ctx, res, *eslot);
}

/* Upstream src/ca/exp.c: exact exponential splitting additive sums when denominator is constant. */
u64 ca_exp(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  if (x->field_idx == 0ULL && x->q.num == BI_ZERO) {
    ca_one(ctx, res);
    return 1ULL;
  }
  ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind == CA_FIELD_MPOLY && x->mq.num.length > 1ULL && x->mq.den.length == 1ULL) {
    ulong nv = x->mq.num.nvars;
    ulong den_const = 1ULL;
    ulong v = 0ULL;
    while (v < nv) {
      if (x->mq.den.exps[v] != 0u) {
        den_const = 0ULL;
        break;
      }
      v = v + 1ULL;
    }
    if (den_const != 0ULL) {
      FlintArena *arena = ctx->poly->arena;
      ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
      ca_t *term = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
      ca_t *efac = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
      if ((u64)acc == 0ULL || (u64)term == 0ULL || (u64)efac == 0ULL) {
        return 0ULL;
      }
      ca_one(ctx, acc);
      ulong i = 0ULL;
      while (i < x->mq.num.length) {
        ca_init(term);
        term->field_idx = x->field_idx;
        term->mq.num.nvars = nv;
        term->mq.den.nvars = nv;
        if (fmpz_mpoly_fit_length(arena, &term->mq.num, 1ULL) == 0ULL ||
            fmpz_mpoly_fit_length(arena, &term->mq.den, 1ULL) == 0ULL) {
          return 0ULL;
        }
        term->mq.num.coeffs[0ULL] = x->mq.num.coeffs[i];
        term->mq.den.coeffs[0ULL] = x->mq.den.coeffs[0ULL];
        v = 0ULL;
        while (v < nv) {
          term->mq.num.exps[v] = x->mq.num.exps[i * nv + v];
          term->mq.den.exps[v] = 0u;
          v = v + 1ULL;
        }
        term->mq.num.length = 1ULL;
        term->mq.den.length = 1ULL;
        if (ca_reduce_in_field(ctx, term) == 0ULL ||
            ca_exp_single(ctx, efac, term) == 0ULL ||
            ca_mul(ctx, acc, acc, efac) == 0ULL) {
          return 0ULL;
        }
        i = i + 1ULL;
      }
      return ca_copy_struct(ctx, res, acc);
    }
  }
  return ca_exp_single(ctx, res, x);
}

/* Upstream src/ca/sin_cos.c (CA_TRIG_EXPONENTIAL): cos(x) = (e^{ix} + e^{-ix}) / 2. */
u64 ca_cos(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *ix = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *e = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ei = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *sum = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ix == 0ULL || (u64)e == 0ULL || (u64)ei == 0ULL || (u64)sum == 0ULL) {
    return 0ULL;
  }
  if (ca_i(ctx, ix) == 0ULL || ca_mul(ctx, ix, ix, x) == 0ULL ||
      ca_exp(ctx, e, ix) == 0ULL || ca_inv(ctx, ei, e) == 0ULL ||
      ca_add(ctx, sum, e, ei) == 0ULL) {
    return 0ULL;
  }
  return ca_div_si(ctx, res, sum, 2);
}

/* Upstream src/ca/sin_cos.c (CA_TRIG_EXPONENTIAL): sin(x) = (e^{ix} - e^{-ix}) / (2i). */
u64 ca_sin(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ix = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *e = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ei = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *diff = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ic == 0ULL || (u64)ix == 0ULL || (u64)e == 0ULL ||
      (u64)ei == 0ULL || (u64)diff == 0ULL) {
    return 0ULL;
  }
  if (ca_i(ctx, ic) == 0ULL || ca_mul(ctx, ix, ic, x) == 0ULL ||
      ca_exp(ctx, e, ix) == 0ULL || ca_inv(ctx, ei, e) == 0ULL ||
      ca_sub(ctx, diff, e, ei) == 0ULL || ca_mul_si(ctx, ic, ic, 2) == 0ULL) {
    return 0ULL;
  }
  return ca_div(ctx, res, diff, ic);
}

/* Helper: add sign * log(n) to acc via prime factorization for positive BigInt n > 0. */
u64 ca_log_add_pos_int(ca_ctx_t *ctx, ca_t *acc, u64 n, slong sign) {
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  u64 *rem_slot = (u64 *)ca_field_arena_alloc(arena, 8ULL);
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  ca_t *pc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *lg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)rem_slot == 0ULL || (u64)eslot == 0ULL || (u64)pc == 0ULL || (u64)lg == 0ULL) {
    return 0ULL;
  }
  u64 cur = n;
  ulong p = 2ULL;
  while (p <= 10000ULL && bi_cmp(pool, cur, BI_ONE) > 0) {
    u64 ph = bi_from_i64(pool, (i64)p);
    if (ph == BI_OOM) {
      return 0ULL;
    }
    u64 q = bi_divmod(pool, cur, ph, rem_slot);
    if (q == BI_OOM) {
      return 0ULL;
    }
    if (*rem_slot == BI_ZERO) {
      slong cnt = 0;
      while (*rem_slot == BI_ZERO) {
        cur = q;
        cnt = cnt + 1;
        q = bi_divmod(pool, cur, ph, rem_slot);
        if (q == BI_OOM) {
          return 0ULL;
        }
      }
      if (p == 2ULL) {
        if (ca_log2_const(ctx, lg) == 0ULL) {
          return 0ULL;
        }
      } else {
        if (ca_set_fmpz(ctx, pc, ph) == 0ULL ||
            ca_ctx_ext_find_or_add_unary(ctx, eslot, CA_EXT_LOG, pc) == 0ULL ||
            ca_set_ext_gen(ctx, lg, *eslot) == 0ULL) {
          return 0ULL;
        }
      }
      if (ca_mul_si(ctx, lg, lg, sign * cnt) == 0ULL || ca_add(ctx, acc, acc, lg) == 0ULL) {
        return 0ULL;
      }
    }
    p = (p == 2ULL) ? 3ULL : (p + 2ULL);
  }
  if (bi_cmp(pool, cur, BI_ONE) > 0) {
    if (ca_set_fmpz(ctx, pc, cur) == 0ULL ||
        ca_ctx_ext_find_or_add_unary(ctx, eslot, CA_EXT_LOG, pc) == 0ULL ||
        ca_set_ext_gen(ctx, lg, *eslot) == 0ULL ||
        ca_mul_si(ctx, lg, lg, sign) == 0ULL ||
        ca_add(ctx, acc, acc, lg) == 0ULL) {
      return 0ULL;
    }
  }
  return 1ULL;
}

/* Upstream src/ca/log.c: exact principal log with prime splitting & log(exp(y)) = y + 2piik. */
u64 ca_log(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    ca_init(res);
    res->special = CA_SPECIAL_UNKNOWN;
    return 1ULL;
  }
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  if (x->field_idx == 0ULL) {
    if (x->q.num == BI_ZERO) {
      ca_init(res);
      res->special = CA_SPECIAL_UNDEFINED;
      return 1ULL;
    }
    if (x->q.num == BI_ONE && x->q.den == BI_ONE) {
      ca_zero(ctx, res);
      return 1ULL;
    }
    ca_t *acc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *ipi = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    ca_t *pic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    if ((u64)acc == 0ULL || (u64)ipi == 0ULL || (u64)pic == 0ULL) {
      return 0ULL;
    }
    ca_zero(ctx, acc);
    u64 neg = bi_is_neg(pool, x->q.num);
    u64 an = (neg != 0ULL) ? bi_neg(pool, x->q.num) : x->q.num;
    if (an == BI_OOM || ca_log_add_pos_int(ctx, acc, an, 1) == 0ULL ||
        ca_log_add_pos_int(ctx, acc, x->q.den, -1) == 0ULL) {
      return 0ULL;
    }
    if (neg != 0ULL) {
      if (ca_i(ctx, ipi) == 0ULL || ca_pi(ctx, pic) == 0ULL ||
          ca_mul(ctx, ipi, ipi, pic) == 0ULL || ca_add(ctx, acc, acc, ipi) == 0ULL) {
        return 0ULL;
      }
    }
    return ca_copy_struct(ctx, res, acc);
  }
  /* Check x == +/- i */
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *pic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *diff = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ic == 0ULL || (u64)pic == 0ULL || (u64)diff == 0ULL) {
    return 0ULL;
  }
  if (ca_i(ctx, ic) == 0ULL) {
    return 0ULL;
  }
  if (ca_sub(ctx, diff, x, ic) != 0ULL && diff->field_idx == 0ULL && diff->q.num == BI_ZERO) {
    if (ca_pi(ctx, pic) == 0ULL || ca_mul(ctx, pic, pic, ic) == 0ULL) {
      return 0ULL;
    }
    return ca_div_si(ctx, res, pic, 2);
  }
  if (ca_add(ctx, diff, x, ic) != 0ULL && diff->field_idx == 0ULL && diff->q.num == BI_ZERO) {
    if (ca_pi(ctx, pic) == 0ULL || ca_mul(ctx, pic, pic, ic) == 0ULL ||
        ca_neg(ctx, pic, pic) == 0ULL) {
      return 0ULL;
    }
    return ca_div_si(ctx, res, pic, 2);
  }
  /* Check if x is a single CA_EXT_EXP(y) generator => log(exp(y)) = y + 2*pi*i*k (certified). */
  ca_field_t *f = &ctx->fields[x->field_idx];
  if (f->kind == CA_FIELD_MPOLY && f->is_vieta == 0ULL &&
      x->mq.num.length == 1ULL && x->mq.den.length == 1ULL &&
      bi_cmp(pool, x->mq.num.coeffs[0ULL], BI_ONE) == 0 &&
      fmpz_mpoly_is_one(pool, &x->mq.den) != 0ULL) {
    ulong nv = x->mq.num.nvars;
    ulong hit = nv;
    ulong ok_mon = 1ULL;
    ulong v = 0ULL;
    while (v < nv) {
      u32 e = x->mq.num.exps[v];
      if (e == 1u && ctx->exts[f->ext_idxs[v]].kind == CA_EXT_EXP &&
          ctx->exts[f->ext_idxs[v]].arg_idx != CA_NO_ARG) {
        if (hit < nv) {
          ok_mon = 0ULL;
        }
        hit = v;
      } else if (e != 0u) {
        ok_mon = 0ULL;
      }
      v = v + 1ULL;
    }
    if (ok_mon != 0ULL && hit < nv) {
      const ca_t *y = &ctx->ext_args[ctx->exts[f->ext_idxs[hit]].arg_idx];
      acb_t *xb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
      acb_t *lb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
      acb_t *yb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
      arb_t *im_d = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
      arb_t *twopi = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
      u64 *k_bi = (u64 *)ca_field_arena_alloc(arena, 8ULL);
      if ((u64)xb != 0ULL && (u64)lb != 0ULL && (u64)yb != 0ULL &&
          (u64)im_d != 0ULL && (u64)twopi != 0ULL && (u64)k_bi != 0ULL &&
          ca_eval_acb(ctx, xb, x, 96ULL) != 0ULL &&
          acb_log(ctx->arb, lb, xb, 96ULL) != 0ULL &&
          ca_eval_acb(ctx, yb, y, 96ULL) != 0ULL &&
          arb_sub(ctx->arb, im_d, &lb->imag, &yb->imag, 96ULL) != 0ULL &&
          arb_const_pi(ctx->arb, twopi, 96ULL) != 0ULL &&
          arb_mul_si(ctx->arb, twopi, twopi, 2, 96ULL) != 0ULL &&
          arb_div(ctx->arb, im_d, im_d, twopi, 96ULL) != 0ULL &&
          arb_get_unique_fmpz(ctx->arb, k_bi, im_d) != 0ULL) {
        if (*k_bi == BI_ZERO) {
          return ca_copy_struct(ctx, res, y);
        }
        ca_t *kc = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
        if ((u64)kc == 0ULL || ca_pi(ctx, pic) == 0ULL || ca_mul(ctx, pic, pic, ic) == 0ULL ||
            ca_mul_si(ctx, pic, pic, 2) == 0ULL || ca_set_fmpz(ctx, kc, *k_bi) == 0ULL ||
            ca_mul(ctx, pic, pic, kc) == 0ULL) {
          return 0ULL;
        }
        return ca_add(ctx, res, y, pic);
      }
    }
  }
  /* Unscale Vieta inputs and certify arg != 0 via Arb before adjoining CA_EXT_LOG(arg). */
  ca_t *arg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  acb_t *ball = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)arg == 0ULL || (u64)ball == 0ULL) {
    return 0ULL;
  }
  if (ctx->fields[x->field_idx].is_vieta != 0ULL) {
    ca_field_t *xf0 = &ctx->fields[x->field_idx];
    ulong xlen = xf0->len;
    ulong *ufslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
    ulong *ebuf = (ulong *)ca_field_arena_alloc(arena, xlen * 8ULL);
    if ((u64)ufslot == 0ULL || (u64)ebuf == 0ULL) {
      return 0ULL;
    }
    ulong ui = 0ULL;
    while (ui < xlen) {
      ebuf[ui] = xf0->ext_idxs[ui];
      ui = ui + 1ULL;
    }
    if (ca_ctx_field_mpoly_from_exts(ctx, ufslot, ebuf, xlen) == 0ULL ||
        ca_lift_to_field(ctx, arg, x, *ufslot) == 0ULL) {
      return 0ULL;
    }
  } else {
    if (ca_copy_struct(ctx, arg, x) == 0ULL) {
      return 0ULL;
    }
  }
  ulong lim = ctx->prec_limit;
  if (lim > 16777216ULL) {
    lim = 16777216ULL;
  }
  ulong nz_ok = 0ULL;
  ulong prec = CA_DEFAULT_PREC;
  while (prec <= lim) {
    if (ca_eval_acb(ctx, ball, arg, prec) == 0ULL) {
      break;
    }
    if (acb_contains_zero(pool, ball) == 0ULL) {
      nz_ok = 1ULL;
      break;
    }
    prec = prec << 1ULL;
  }
  if (nz_ok == 0ULL) {
    return 0ULL;
  }
  ulong *eslot = (ulong *)ca_field_arena_alloc(arena, 8ULL);
  if ((u64)eslot == 0ULL || ca_ctx_ext_find_or_add_unary(ctx, eslot, CA_EXT_LOG, arg) == 0ULL) {
    return 0ULL;
  }
  return ca_set_ext_gen(ctx, res, *eslot);
}

/* Upstream src/ca/atan.c: atan(x) = (1 / (2i)) * log((1 + ix) / (1 - ix)). */
u64 ca_atan(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ix = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *num = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *one = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *q = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *lg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ic == 0ULL || (u64)ix == 0ULL || (u64)num == 0ULL || (u64)den == 0ULL ||
      (u64)one == 0ULL || (u64)q == 0ULL || (u64)lg == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, one);
  if (ca_i(ctx, ic) == 0ULL || ca_mul(ctx, ix, ic, x) == 0ULL ||
      ca_add(ctx, num, one, ix) == 0ULL || ca_sub(ctx, den, one, ix) == 0ULL ||
      ca_div(ctx, q, num, den) == 0ULL || ca_log(ctx, lg, q) == 0ULL ||
      ca_mul_si(ctx, ic, ic, 2) == 0ULL) {
    return 0ULL;
  }
  return ca_div(ctx, res, lg, ic);
}

/* Upstream src/ca/atanh.c: atanh(x) = (1 / 2) * log((1 + x) / (1 - x)). */
u64 ca_atanh(ca_ctx_t *ctx, ca_t *res, const ca_t *x) {
  FlintArena *arena = ctx->poly->arena;
  ca_t *one = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *num = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *q = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *lg = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)one == 0ULL || (u64)num == 0ULL || (u64)den == 0ULL ||
      (u64)q == 0ULL || (u64)lg == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, one);
  if (ca_add(ctx, num, one, x) == 0ULL || ca_sub(ctx, den, one, x) == 0ULL ||
      ca_div(ctx, q, num, den) == 0ULL || ca_log(ctx, lg, q) == 0ULL) {
    return 0ULL;
  }
  return ca_div_si(ctx, res, lg, 2);
}

/* ========== 6. Certified Log-Product Zero Test & ca_check_is_zero / ca_check_equal ========== */

/* Helper: check if ext_idx is the canonical imaginary unit i (x^2 + 1 = 0, Im > 0). */
u64 ca_ext_is_i(ca_ctx_t *ctx, ulong ext_idx) {
  ca_ext_t *e = &ctx->exts[ext_idx];
  BiPool *pool = ctx->poly->pool;
  if (e->kind != CA_EXT_QQBAR || e->qqbar.poly.length != 3ULL) {
    return 0ULL;
  }
  if (bi_cmp(pool, e->qqbar.poly.coeffs[0ULL], BI_ONE) == 0 &&
      e->qqbar.poly.coeffs[1ULL] == BI_ZERO &&
      bi_cmp(pool, e->qqbar.poly.coeffs[2ULL], BI_ONE) == 0 &&
      arb_is_positive(pool, &e->enclosure.imag) != 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}

/* Certified log-product zero test on a single MPOLY candidate z:
   Checks if z->mq.num = sum m_j log(a_j) + c_pi * i * pi (m_j, c_pi in Z),
   computes exact algebraic product P = prod a_j^{m_j}, verifies P * (-1)^{c_pi} == 1
   (so exp(S) == 1 => S in 2*pi*i*Z), and certifies |Re(S)| < 1 and |Im(S)| < 1 < 2*pi via Arb! */
u64 ca_check_log_lincomb_zero_cand(ca_ctx_t *ctx, const ca_t *z) {
  if (z->special != CA_SPECIAL_NONE) {
    return 0ULL;
  }
  ca_field_t *f = &ctx->fields[z->field_idx];
  if (f->kind != CA_FIELD_MPOLY || f->is_vieta != 0ULL || z->mq.num.length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  const fmpz_mpoly_t *num = &z->mq.num;
  ulong nv = num->nvars;
  ca_t *prod = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *base = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *pw = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)prod == 0ULL || (u64)base == 0ULL || (u64)pw == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, prod);
  ulong has_log = 0ULL;
  slong c_pi = 0;
  ulong i = 0ULL;
  while (i < num->length) {
    u64 ci = num->coeffs[i];
    if ((ci & 1ULL) == 0ULL) {
      return 0ULL;
    }
    slong m = (slong)((i64)ci >> 1);
    ulong log_v = nv;
    ulong pi_cnt = 0ULL;
    ulong i_cnt = 0ULL;
    ulong other = 0ULL;
    ulong v = 0ULL;
    while (v < nv) {
      u32 e = num->exps[i * nv + v];
      if (e != 0u) {
        ulong eidx = f->ext_idxs[v];
        ulong kind = ctx->exts[eidx].kind;
        if ((kind == CA_EXT_LOG || kind == CA_EXT_LOG2) && e == 1u) {
          if (log_v < nv) {
            other = 1ULL;
          }
          log_v = v;
        } else if (kind == CA_EXT_PI && e == 1u) {
          pi_cnt = pi_cnt + 1ULL;
        } else if (ca_ext_is_i(ctx, eidx) != 0ULL && e == 1u) {
          i_cnt = i_cnt + 1ULL;
        } else {
          other = 1ULL;
        }
      }
      v = v + 1ULL;
    }
    if (other != 0ULL) {
      return 0ULL;
    }
    if (log_v < nv && pi_cnt == 0ULL && i_cnt == 0ULL) {
      if (m < -256 || m > 256) {
        return 0ULL;
      }
      has_log = 1ULL;
      ca_ext_t *le = &ctx->exts[f->ext_idxs[log_v]];
      if (le->kind == CA_EXT_LOG2) {
        if (ca_set_si(ctx, base, 2) == 0ULL) {
          return 0ULL;
        }
      } else if (le->arg_idx != CA_NO_ARG) {
        if (ca_copy_struct(ctx, base, &ctx->ext_args[le->arg_idx]) == 0ULL) {
          return 0ULL;
        }
      } else {
        return 0ULL;
      }
      if (ca_pow_si(ctx, pw, base, m) == 0ULL || ca_mul(ctx, prod, prod, pw) == 0ULL) {
        return 0ULL;
      }
    } else if (log_v == nv && pi_cnt == 1ULL && i_cnt == 1ULL) {
      c_pi = c_pi + m;
    } else {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  if (has_log == 0ULL || prod->special != CA_SPECIAL_NONE || prod->field_idx != 0ULL) {
    return 0ULL;
  }
  /* Require P * (-1)^{c_pi} == 1, i.e. P == 1 (c_pi even) or P == -1 (c_pi odd). */
  ulong pi_odd = ((u64)c_pi) & 1ULL;
  u64 expect_num = (pi_odd != 0ULL) ? BI_NEG_ONE : BI_ONE;
  if (bi_cmp(pool, prod->q.num, expect_num) != 0 || bi_cmp(pool, prod->q.den, BI_ONE) != 0) {
    return 0ULL;
  }
  /* Certify z->mq.den != 0 so z = 0 / den is genuinely 0 (not a 0/0 pole!). */
  if (fmpz_mpoly_is_one(pool, &z->mq.den) == 0ULL) {
    ca_t *s_den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    acb_t *db = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)s_den == 0ULL || (u64)db == 0ULL) {
      return 0ULL;
    }
    ca_init(s_den);
    s_den->field_idx = z->field_idx;
    s_den->mq.num.coeffs = z->mq.den.coeffs;
    s_den->mq.num.exps = z->mq.den.exps;
    s_den->mq.num.length = z->mq.den.length;
    s_den->mq.num.alloc = z->mq.den.alloc;
    s_den->mq.num.nvars = nv;
    s_den->mq.den.nvars = nv;
    if (fmpz_mpoly_one(arena, &s_den->mq.den) == 0ULL) {
      return 0ULL;
    }
    ulong den_nz = 0ULL;
    ulong dprec = 64ULL;
    while (dprec <= 512ULL) {
      if (ca_eval_acb(ctx, db, s_den, dprec) == 0ULL) {
        return 0ULL;
      }
      if (acb_contains_zero(pool, db) == 0ULL) {
        den_nz = 1ULL;
        break;
      }
      dprec = dprec << 1ULL;
    }
    if (den_nz == 0ULL) {
      return 0ULL;
    }
  }
  /* Now exp(S) == 1 => S in 2*pi*i*Z! Certify |Re(S)| < 1 and |Im(S)| < 1 < 2*pi via Arb. */
  ca_t *s_num = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  acb_t *sb = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  arb_t *ar = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
  arb_t *ai = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
  arb_t *one_b = (arb_t *)ca_field_arena_alloc(arena, sizeof(arb_t));
  if ((u64)s_num == 0ULL || (u64)sb == 0ULL || (u64)ar == 0ULL ||
      (u64)ai == 0ULL || (u64)one_b == 0ULL) {
    return 0ULL;
  }
  ca_init(s_num);
  s_num->field_idx = z->field_idx;
  s_num->mq.num.coeffs = z->mq.num.coeffs;
  s_num->mq.num.exps = z->mq.num.exps;
  s_num->mq.num.length = z->mq.num.length;
  s_num->mq.num.alloc = z->mq.num.alloc;
  s_num->mq.num.nvars = nv;
  s_num->mq.den.nvars = nv;
  if (fmpz_mpoly_one(arena, &s_num->mq.den) == 0ULL) {
    return 0ULL;
  }
  arb_one(one_b);
  ulong prec = 96ULL;
  while (prec <= 512ULL) {
    if (ca_eval_acb(ctx, sb, s_num, prec) == 0ULL ||
        arb_abs(pool, ar, &sb->real) == 0ULL ||
        arb_abs(pool, ai, &sb->imag) == 0ULL) {
      return 0ULL;
    }
    if (arb_lt(ctx->arb, ar, one_b) != 0ULL && arb_lt(ctx->arb, ai, one_b) != 0ULL) {
      return 1ULL;
    }
    prec = prec << 1ULL;
  }
  return 0ULL;
}

/* Certified log-product zero test on x and i*x (covers both real atanh and complex atan). */
u64 ca_simplify_logs_is_zero(ca_ctx_t *ctx, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    return 0ULL;
  }
  if (ca_check_log_lincomb_zero_cand(ctx, x) != 0ULL) {
    return 1ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ca_field_t *xf = &ctx->fields[x->field_idx];
  if (xf->kind == CA_FIELD_MPOLY && fmpz_mpoly_is_one(pool, &x->mq.den) == 0ULL) {
    ca_t *x_den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    acb_t *db = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)x_den == 0ULL || (u64)db == 0ULL) {
      return 0ULL;
    }
    ulong nv = x->mq.den.nvars;
    ca_init(x_den);
    x_den->field_idx = x->field_idx;
    x_den->mq.num.coeffs = x->mq.den.coeffs;
    x_den->mq.num.exps = x->mq.den.exps;
    x_den->mq.num.length = x->mq.den.length;
    x_den->mq.num.alloc = x->mq.den.alloc;
    x_den->mq.num.nvars = nv;
    x_den->mq.den.nvars = nv;
    if (fmpz_mpoly_one(arena, &x_den->mq.den) == 0ULL) {
      return 0ULL;
    }
    ulong den_nz = 0ULL;
    ulong dprec = 64ULL;
    while (dprec <= 512ULL) {
      if (ca_eval_acb(ctx, db, x_den, dprec) == 0ULL) {
        return 0ULL;
      }
      if (acb_contains_zero(pool, db) == 0ULL) {
        den_nz = 1ULL;
        break;
      }
      dprec = dprec << 1ULL;
    }
    if (den_nz == 0ULL) {
      return 0ULL;
    }
  }
  ca_t *ic = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  ca_t *ix = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)ic == 0ULL || (u64)ix == 0ULL) {
    return 0ULL;
  }
  if (ca_i(ctx, ic) == 0ULL || ca_mul(ctx, ix, ic, x) == 0ULL) {
    return 0ULL;
  }
  if (ix->special == CA_SPECIAL_NONE && ix->field_idx == 0ULL && ix->q.num == BI_ZERO) {
    return 1ULL;
  }
  return ca_check_log_lincomb_zero_cand(ctx, ix);
}

/* Upstream src/ca/check_is_zero.c: rigorous three-valued zero check (T_TRUE/FALSE/UNKNOWN). */
truth_t ca_check_is_zero(ca_ctx_t *ctx, const ca_t *x) {
  if (x->special != CA_SPECIAL_NONE) {
    return T_UNKNOWN;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ulong lim = ctx->prec_limit;
  if (lim > 16777216ULL) {
    lim = 16777216ULL;
  }
  /* Certify x->mq.den != 0 up front so 0/0 poles never get cancelled by ca_reduce_in_field! */
  ca_field_t *xf = &ctx->fields[x->field_idx];
  if (xf->kind == CA_FIELD_MPOLY && fmpz_mpoly_is_one(pool, &x->mq.den) == 0ULL) {
    ca_t *x_den = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
    acb_t *db = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
    if ((u64)x_den == 0ULL || (u64)db == 0ULL) {
      return T_UNKNOWN;
    }
    ulong nv = x->mq.den.nvars;
    ca_init(x_den);
    x_den->field_idx = x->field_idx;
    x_den->mq.num.coeffs = x->mq.den.coeffs;
    x_den->mq.num.exps = x->mq.den.exps;
    x_den->mq.num.length = x->mq.den.length;
    x_den->mq.num.alloc = x->mq.den.alloc;
    x_den->mq.num.nvars = nv;
    x_den->mq.den.nvars = nv;
    if (fmpz_mpoly_one(arena, &x_den->mq.den) == 0ULL) {
      return T_UNKNOWN;
    }
    ulong den_nz = 0ULL;
    ulong dprec = CA_DEFAULT_PREC;
    while (dprec <= lim) {
      if (ca_eval_acb(ctx, db, x_den, dprec) == 0ULL) {
        return T_UNKNOWN;
      }
      if (acb_contains_zero(pool, db) == 0ULL) {
        den_nz = 1ULL;
        break;
      }
      dprec = dprec << 1ULL;
    }
    if (den_nz == 0ULL) {
      return T_UNKNOWN;
    }
  }
  ca_t *tmp = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  acb_t *ball = (acb_t *)ca_field_arena_alloc(arena, sizeof(acb_t));
  if ((u64)tmp == 0ULL || (u64)ball == 0ULL) {
    return T_UNKNOWN;
  }
  if (ca_copy_struct(ctx, tmp, x) == 0ULL || ca_reduce_in_field(ctx, tmp) == 0ULL) {
    return T_UNKNOWN;
  }
  if (tmp->special != CA_SPECIAL_NONE) {
    return T_UNKNOWN;
  }
  if (tmp->field_idx == 0ULL) {
    return (tmp->q.num == BI_ZERO) ? T_TRUE : T_FALSE;
  }
  /* Fast Arb non-zero certification at 64 bits. */
  if (ca_eval_acb(ctx, ball, tmp, CA_DEFAULT_PREC) != 0ULL) {
    if (acb_contains_zero(pool, ball) == 0ULL) {
      return T_FALSE;
    }
  }
  /* Certified algebraic log-product simplification pass (Machin/Euler/Stormer/Takano/log2). */
  if (ca_simplify_logs_is_zero(ctx, tmp) != 0ULL) {
    return T_TRUE;
  }
  /* Adaptive precision doubling up to clamped ctx->prec_limit. */
  ulong prec = CA_DEFAULT_PREC << 1ULL;
  while (prec <= lim) {
    if (ca_eval_acb(ctx, ball, tmp, prec) == 0ULL) {
      break;
    }
    if (acb_contains_zero(pool, ball) == 0ULL) {
      return T_FALSE;
    }
    prec = prec << 1ULL;
  }
  return T_UNKNOWN;
}

/* Upstream src/ca/check_equal.c: rigorous three-valued equality via ca_sub + ca_check_is_zero. */
truth_t ca_check_equal(ca_ctx_t *ctx, const ca_t *x, const ca_t *y) {
  if (x->special != CA_SPECIAL_NONE || y->special != CA_SPECIAL_NONE) {
    return T_UNKNOWN;
  }
  ca_t *diff = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)diff == 0ULL || ca_sub(ctx, diff, x, y) == 0ULL) {
    return T_UNKNOWN;
  }
  return ca_check_is_zero(ctx, diff);
}
"

end

end LeanQbe.T.Examples.Flint.Src.Ca
