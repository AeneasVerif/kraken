/* Upstream FLINT 3 / Arb / QQbar / Calcium C11 compatibility shim.
 * Forwards upstream 1-element array / void-returning APIs directly to
 * LeanQbe's verified zero-malloc explicit-context C0 library.
 */
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "c0.h"
#include "flint_ca_types.h"

#ifndef ARF_PREC_EXACT
#define ARF_PREC_EXACT INT64_MAX
#endif


/* ---- Verified C0 extern declarations ---- */
/* BigInt / BigRat */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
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
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);

/* UlongExtras */
extern ulong n_gcd(ulong x, ulong y);

/* Mag */
extern void mag_zero(mag_t *x);
extern void mag_one(mag_t *x);
extern void mag_inf(mag_t *x);
extern ulong mag_is_zero(const mag_t *x);
extern ulong mag_is_inf(const mag_t *x);
extern ulong mag_is_finite(const mag_t *x);
extern void mag_set(mag_t *res, const mag_t *x);
extern void mag_set_ui(mag_t *res, ulong x);
extern void mag_set_ui_2exp_si(mag_t *res, ulong x, slong e);
extern void mag_set_ui_lower(mag_t *res, ulong x);
extern i64 mag_cmp(const mag_t *x, const mag_t *y);
extern void mag_max(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_min(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_add_ui_2exp_si(mag_t *z, const mag_t *x, ulong c, slong e);
extern void mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_div(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_sqrt(mag_t *z, const mag_t *x);
extern void mag_pow_ui(mag_t *z, const mag_t *x, ulong e);
extern void mag_geom_series(mag_t *res, const mag_t *x, ulong n);

/* Arf */
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift);
extern void arf_zero(arf_t *x);
extern void arf_one(arf_t *x);
extern void arf_pos_inf(arf_t *x);
extern void arf_neg_inf(arf_t *x);
extern void arf_nan(arf_t *x);
extern ulong arf_is_zero(const arf_t *x);
extern ulong arf_is_finite(const arf_t *x);
extern ulong arf_is_nan(const arf_t *x);
extern i64 arf_sgn(BiPool *pool, const arf_t *x);
extern void arf_set(arf_t *res, const arf_t *x);
extern u64 arf_neg(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_abs(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_set_si(BiPool *pool, arf_t *res, slong v);
extern u64 arf_set_fmpz(arf_t *res, u64 z);
extern u64 arf_set_fmpz_2exp(BiPool *pool, arf_t *res, u64 z, slong e);
extern i64 arf_cmp(BiPool *pool, const arf_t *x, const arf_t *y);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);
extern void arf_get_mag_lower(BiPool *pool, mag_t *res, const arf_t *x);
extern i64 arf_cmp_abs_mag(BiPool *pool, const arf_t *x, const mag_t *m);
extern u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_mul_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_div_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sqrt_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, ulong prec);

/* Arb */
extern ulong arb_is_finite(const arb_t *x);
extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern void arb_indeterminate(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_set_round(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_neg(BiPool *pool, arb_t *res, const arb_t *x);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern void arb_add_error_mag(arb_t *x, const mag_t *err);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_nonzero(BiPool *pool, const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sqr(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_mul_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_inv(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_pow_ui(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong e, ulong prec);
extern u64 arb_hypot(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_atan(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_atanh(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_const_log2(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_exp(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_log(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec);

/* Acb */
extern ulong acb_is_finite(const acb_t *z);
extern void acb_zero(acb_t *z);
extern void acb_one(acb_t *z);
extern void acb_onei(acb_t *z);
extern void acb_indeterminate(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern void acb_set_arb(acb_t *res, const arb_t *x);
extern u64 acb_set_si(BiPool *pool, acb_t *res, slong v);
extern u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec);
extern u64 acb_set_round(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_neg(BiPool *pool, acb_t *res, const acb_t *z);
extern u64 acb_conj(BiPool *pool, acb_t *res, const acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_is_zero(const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern ulong acb_is_real(const acb_t *z);
extern u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul_arb(ArbCtx *ctx, acb_t *res, const acb_t *x, const arb_t *c, ulong prec);
extern u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_pow_ui(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong e, ulong prec);
extern u64 acb_abs(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec);
extern u64 acb_arg(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec);
extern u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_exp(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_log(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_sin(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_cos(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_atan(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_atanh(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);

/* FmpzPoly */
extern u64 fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len);
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern void fmpz_poly_zero(fmpz_poly_t *p);
extern u64 fmpz_poly_one(FlintArena *arena, fmpz_poly_t *p);
extern u64 fmpz_poly_set_si(FlintPolyCtx *ctx, fmpz_poly_t *p, slong v);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_is_zero(const fmpz_poly_t *p);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_sub(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_scalar_divexact_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_inflate(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a, ulong n);
extern u64 fmpz_poly_cyclotomic(FlintPolyCtx *ctx, fmpz_poly_t *res, ulong n);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res, const fmpz_poly_t *p, const BigRat *x);
extern u64 fmpz_poly_resultant(FlintPolyCtx *ctx, const fmpz_poly_t *a, const fmpz_poly_t *b);

/* FmpqPoly */
extern u64 fmpq_poly_fit_length(FlintArena *arena, fmpq_poly_t *p, u64 len);
extern void fmpq_poly_normalise(fmpq_poly_t *p);
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);
extern void fmpq_poly_zero(fmpq_poly_t *p);
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_is_zero(const fmpq_poly_t *p);
extern u64 fmpq_poly_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_make_monic(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_gcd(FlintPolyCtx *ctx, fmpq_poly_t *g, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b);

/* FmpqMat */
extern void fmpq_mat_zero(fmpq_mat_t *mat);
extern void fmpq_mat_one(fmpq_mat_t *mat);
extern u64 fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_equal(BiPool *pool, const fmpq_mat_t *a, const fmpq_mat_t *b);
extern u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat);
extern u64 fmpq_mat_mul(FlintPolyCtx *ctx, fmpq_mat_t *res, const fmpq_mat_t *a, const fmpq_mat_t *b);
extern u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);

/* FmpzMpoly */
extern u64 fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp);
extern void fmpz_mpoly_zero(fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_set_si(FlintPolyCtx *ctx, fmpz_mpoly_t *p, slong v);
extern u64 fmpz_mpoly_set(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_is_zero(const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_neg(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_divexact(FlintPolyCtx *ctx, fmpz_mpoly_t *q, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);

/* Qqbar */
extern u64 qqbar_arf_set_mag(BiPool *pool, arf_t *res, const mag_t *m);
extern ulong qqbar_arb_contains(ArbCtx *ctx, const arb_t *outer, const arb_t *inner);
extern ulong qqbar_acb_contains(ArbCtx *ctx, const acb_t *outer, const acb_t *inner);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p, const acb_t *z, ulong prec);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_zero(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_one(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_i(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_set(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v);
extern u64 qqbar_set_fmpz(QqbarCtx *ctx, qqbar_t *res, u64 z);
extern u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern ulong qqbar_degree(const qqbar_t *x);
extern ulong qqbar_is_rational(const qqbar_t *x);
extern ulong qqbar_is_zero(const qqbar_t *x);
extern ulong qqbar_is_one(const qqbar_t *x);
extern u64 qqbar_get_fmpq(QqbarCtx *ctx, BigRat *res, const qqbar_t *x);
extern u64 qqbar_get_acb(QqbarCtx *ctx, acb_t *res, const qqbar_t *x, ulong prec);
extern u64 qqbar_get_arb_re(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec);
extern u64 qqbar_get_arb_im(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec);
extern ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n);
extern u64 qqbar_neg(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_inv(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_sqrt(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_pow_ui(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, ulong e);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_abs2(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_abs(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_im(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_root_order(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out, const fmpq_poly_t *p);
extern ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p);

/* Calcium (optional when linking qqbar-only LeanQbe binary via weak/ifdef) */
#ifndef FLINT_COMPAT_QQBAR_ONLY
extern u64 ca_ctx_init(ca_ctx_t *ctx, FlintPolyCtx *poly, ArbCtx *arb,
                       QqbarCtx *qctx, const CaCtxBufs *bufs);
extern void ca_ctx_set_option(ca_ctx_t *ctx, ulong opt, ulong val);
extern void ca_init(ca_t *x);
extern void ca_zero(ca_ctx_t *ctx, ca_t *res);
extern void ca_one(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_i(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_pi(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_set(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_set_si(ca_ctx_t *ctx, ca_t *res, slong v);
extern u64 ca_set_fmpz(ca_ctx_t *ctx, ca_t *res, u64 z);
extern u64 ca_set_fmpq(ca_ctx_t *ctx, ca_t *res, const BigRat *q);
extern u64 ca_set_qqbar(ca_ctx_t *ctx, ca_t *res, const qqbar_t *q);
extern u64 ca_get_fmpq(ca_ctx_t *ctx, BigRat *res, const ca_t *x);
extern u64 ca_get_acb(ca_ctx_t *ctx, acb_t *res, const ca_t *x, ulong prec);
extern u64 ca_neg(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_add(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_sub(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_mul(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_sqr(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_inv(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_div(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_add_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v);
extern u64 ca_sub_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v);
extern u64 ca_mul_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v);
extern u64 ca_div_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong v);
extern u64 ca_pow_ui(ca_ctx_t *ctx, ca_t *res, const ca_t *x, ulong e);
extern u64 ca_pow_si(ca_ctx_t *ctx, ca_t *res, const ca_t *x, slong e);
extern u64 ca_conj(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_re(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_im(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs2(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sqrt(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_exp(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_log(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sin(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_cos(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atan(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atanh(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern truth_t ca_check_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern truth_t ca_check_equal(ca_ctx_t *ctx, const ca_t *x, const ca_t *y);
extern u64 ca_poly_fit_length(ca_ctx_t *ctx, ca_poly_t *p, ulong len);
extern void ca_poly_normalise(ca_ctx_t *ctx, ca_poly_t *p);
extern void ca_poly_zero(ca_ctx_t *ctx, ca_poly_t *p);
extern u64 ca_poly_one(ca_ctx_t *ctx, ca_poly_t *p);
extern u64 ca_poly_set(ca_ctx_t *ctx, ca_poly_t *res, const ca_poly_t *a);
extern u64 ca_poly_mul(ca_ctx_t *ctx, ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b);
extern u64 ca_poly_evaluate(ca_ctx_t *ctx, ca_t *res, const ca_poly_t *p, const ca_t *x);
extern void ca_mat_zero(ca_ctx_t *ctx, ca_mat_t *mat);
extern void ca_mat_one(ca_ctx_t *ctx, ca_mat_t *mat);
extern u64 ca_mat_set(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *mat);
extern u64 ca_mat_dft(ca_ctx_t *ctx, ca_mat_t *mat, ulong N, slong dir);
extern u64 ca_mat_mul(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_sub(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_trace(ca_ctx_t *ctx, ca_t *res, const ca_mat_t *mat);
extern u64 ca_mat_det(ca_ctx_t *ctx, ca_t *det, const ca_mat_t *mat);
extern u64 ca_mat_charpoly(ca_ctx_t *ctx, ca_poly_t *cp, const ca_mat_t *mat);
#endif

/* ---- Global default arena + pool context ---- */
#define COMPAT_POOL_WORDS   (32ULL * 1024ULL * 1024ULL)
#define COMPAT_ARENA_BYTES  (64ULL * 1024ULL * 1024ULL)
#define COMPAT_SCR_BYTES    (8ULL * 1024ULL * 1024ULL)

static u64 *g_pool_buf = NULL;
static u8  *g_arena_buf = NULL;
static u8  *g_scr_buf = NULL;

static BiPool       g_pool;
static FlintArena   g_arena;
static FlintPolyCtx g_pctx;
static ArbCtx       g_actx;
static QqbarCtx     g_qctx;

static slong g_live_objs = 0;
static slong g_live_ca_ctxs = 0;

static void compat_reset_buffers(void) {
    if (!bi_pool_init(&g_pool, g_pool_buf, COMPAT_POOL_WORDS, COMPAT_POOL_WORDS / 4)) {
        fprintf(stderr, "flint_compat: bi_pool_init failed\n");
        abort();
    }
    g_arena.buf = g_arena_buf;
    g_arena.top = 0;
    g_arena.cap = COMPAT_ARENA_BYTES;
    g_pctx.pool = &g_pool;
    g_pctx.arena = &g_arena;
    g_actx.pool = &g_pool;
    g_actx.scratch = g_scr_buf;
    g_actx.scratch_cap = COMPAT_SCR_BYTES;
    g_qctx.poly = &g_pctx;
    g_qctx.arb = &g_actx;
}

static void compat_maybe_reset(void) {
    if (g_live_objs == 0 && g_live_ca_ctxs == 0) {
        g_pool.len = 0;
        g_arena.top = 0;
    }
}

void flint_compat_init(void) {
    if (!g_pool_buf) {
        g_pool_buf = (u64 *)calloc(COMPAT_POOL_WORDS, sizeof(u64));
        g_arena_buf = (u8 *)calloc(COMPAT_ARENA_BYTES, 1);
        g_scr_buf = (u8 *)calloc(COMPAT_SCR_BYTES, 1);
        if (!g_pool_buf || !g_arena_buf || !g_scr_buf) {
            fprintf(stderr, "flint_compat: out of host memory\n");
            abort();
        }
    }
    g_live_objs = 0;
    g_live_ca_ctxs = 0;
    compat_reset_buffers();
}

void flint_compat_cleanup(void) {
    free(g_pool_buf);  g_pool_buf = NULL;
    free(g_arena_buf); g_arena_buf = NULL;
    free(g_scr_buf);   g_scr_buf = NULL;
}

double flint_test_multiplier(void) {
    const char *env = getenv("FLINT_TEST_MULTIPLIER");
    if (env && *env) {
        double v = strtod(env, NULL);
        if (v > 0.0) return v;
    }
    return 1.0;
}

int compat_flint_printf(const char *fmt, ...) {
    /* Translate FLINT's %wd / %wu to %ld / %lu safely. */
    char buf[512];
    size_t i = 0, j = 0;
    while (fmt[i] && j + 4 < sizeof(buf)) {
        if (fmt[i] == '%' && fmt[i + 1] == 'w' &&
            (fmt[i + 2] == 'd' || fmt[i + 2] == 'u' || fmt[i + 2] == 'x')) {
            buf[j++] = '%';
            buf[j++] = 'l';
            buf[j++] = fmt[i + 2];
            i += 3;
        } else if (fmt[i] == '%' && fmt[i + 1] == '{') {
            /* Skip FLINT custom format %{...}, print placeholder. */
            i += 2;
            while (fmt[i] && fmt[i] != '}') i++;
            if (fmt[i] == '}') i++;
            buf[j++] = '<'; buf[j++] = 'p'; buf[j++] = '>';
            /* Consume pointer arg as %p? Safer: emit %p so va_list stays aligned. */
            j -= 3;
            buf[j++] = '%'; buf[j++] = 'p';
        } else {
            buf[j++] = fmt[i++];
        }
    }
    buf[j] = '\0';
    va_list ap;
    va_start(ap, fmt);
    int r = vfprintf(stderr, buf, ap);
    va_end(ap);
    return r;
}

void compat_flint_abort(void) {
    fprintf(stderr, "flint_abort() called!\n");
    abort();
}

void *compat_flint_malloc(size_t size) { return malloc(size ? size : 1); }
void *compat_flint_calloc(size_t num, size_t size) { return calloc(num ? num : 1, size ? size : 1); }
void compat_flint_free(void *ptr) { free(ptr); }

/* ---- Deterministic PRNG (xorshift128+) ---- */
typedef struct { uint64_t s[2]; } compat_rand_s;

void compat_flint_rand_init(compat_rand_s *state) {
    const char *seed_env = getenv("FLINT_TEST_SEED");
    uint64_t seed = seed_env ? (uint64_t)strtoull(seed_env, NULL, 10) : 0x9e3779b97f4a7c15ULL;
    state->s[0] = seed ^ 0x243f6a8885a308d3ULL;
    state->s[1] = (seed * 6364136223846793005ULL) ^ 0x13198a2e03707344ULL;
    if (state->s[0] == 0 && state->s[1] == 0) state->s[0] = 1;
}

void compat_flint_rand_clear(compat_rand_s *state) { (void)state; }

ulong compat_n_randlimb(compat_rand_s *state) {
    uint64_t s1 = state->s[0];
    const uint64_t s0 = state->s[1];
    state->s[0] = s0;
    s1 ^= s1 << 23;
    state->s[1] = s1 ^ s0 ^ (s1 >> 18) ^ (s0 >> 5);
    return state->s[1] + s0;
}

ulong compat_n_randint(compat_rand_s *state, ulong limit) {
    if (limit <= 1) return 0;
    return compat_n_randlimb(state) % limit;
}

ulong compat_n_randbits(compat_rand_s *state, unsigned int bits) {
    if (bits == 0) return 0;
    if (bits >= 64) return compat_n_randlimb(state) | (1ULL << 63);
    ulong mask = (1ULL << bits) - 1ULL;
    return (compat_n_randlimb(state) & mask) | (1ULL << (bits - 1));
}

ulong compat_n_randtest(compat_rand_s *state) {
    ulong c = compat_n_randint(state, 4);
    if (c == 0) return 0;
    if (c == 1) return compat_n_randint(state, 16);
    if (c == 2) return compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, 16)));
    return compat_n_randlimb(state);
}

ulong compat_n_randtest_bits(compat_rand_s *state, int bits) {
    if (bits <= 0) return 0;
    if (bits > 64) bits = 64;
    ulong c = compat_n_randint(state, 3);
    if (c == 0) return compat_n_randint(state, bits < 6 ? (1ULL << bits) : 32);
    return compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)bits)));
}

ulong compat_n_randtest_not_zero(compat_rand_s *state) {
    ulong r = compat_n_randtest(state);
    return r ? r : 1ULL;
}

ulong compat_n_gcd(ulong x, ulong y) {
    while (y != 0) { ulong t = x % y; x = y; y = t; }
    return x;
}

int compat_n_moebius_mu(ulong n) {
    if (n == 0) return 0;
    int mu = 1;
    for (ulong p = 2; p * p <= n; p++) {
        if (n % p == 0) {
            n /= p;
            if (n % p == 0) return 0;
            mu = -mu;
        }
    }
    if (n > 1) mu = -mu;
    return mu;
}

slong compat_z_randtest(compat_rand_s *state) {
    ulong c = compat_n_randint(state, 4);
    if (c == 0) return 0;
    slong v = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, 30)));
    return compat_n_randint(state, 2) ? -v : v;
}

static void check_ok(u64 ok, const char *fn) {
    if (!ok) {
        fprintf(stderr, "flint_compat: C0 call %s returned OOM/failure (pool=%llu/%llu, arena=%llu/%llu)\n",
                fn, (unsigned long long)g_pool.len, (unsigned long long)g_pool.cap,
                (unsigned long long)g_arena.top, (unsigned long long)g_arena.cap);
        abort();
    }
}

/* ---- fmpz ---- */
void compat_fmpz_init(u64 *x) { g_live_objs++; *x = BI_ZERO; }
void compat_fmpz_clear(u64 *x) { *x = BI_ZERO; g_live_objs--; compat_maybe_reset(); }
void compat_fmpz_zero(u64 *x) { *x = BI_ZERO; }
void compat_fmpz_one(u64 *x) { *x = BI_ONE; }
void compat_fmpz_set(u64 *res, const u64 *x) { *res = *x; }
void compat_fmpz_set_si(u64 *res, slong v) {
    u64 h = bi_from_i64(&g_pool, v);
    check_ok(h != BI_OOM, "bi_from_i64");
    *res = h;
}
void compat_fmpz_set_ui(u64 *res, ulong v) {
    u64 h = bi_from_mag1(&g_pool, 0, v);
    check_ok(h != BI_OOM, "bi_from_mag1");
    *res = h;
}
slong compat_fmpz_get_si(const u64 *x) {
    if ((*x & 1ULL) == 1ULL) return ((slong)*x) >> 1;
    u64 limbs[4] = {0};
    u64 n = bi_unpack_mag(&g_pool, *x, limbs);
    if (n == 0) return 0;
    slong v = (slong)limbs[0];
    return bi_is_neg(&g_pool, *x) ? -v : v;
}
int compat_fmpz_is_zero(const u64 *x) { return *x == BI_ZERO; }
int compat_fmpz_is_one(const u64 *x) { return *x == BI_ONE; }
int compat_fmpz_equal(const u64 *a, const u64 *b) { return bi_cmp(&g_pool, *a, *b) == 0; }
int compat_fmpz_equal_si(const u64 *a, slong b) {
    u64 bh = bi_from_i64(&g_pool, b);
    check_ok(bh != BI_OOM, "fmpz_equal_si");
    return bi_cmp(&g_pool, *a, bh) == 0;
}
int compat_fmpz_cmp(const u64 *a, const u64 *b) {
    i64 c = bi_cmp(&g_pool, *a, *b);
    return (c > 0) - (c < 0);
}
int compat_fmpz_sgn(const u64 *a) {
    if (*a == BI_ZERO) return 0;
    return bi_is_neg(&g_pool, *a) ? -1 : 1;
}
void compat_fmpz_neg(u64 *res, const u64 *a) {
    u64 h = bi_neg(&g_pool, *a);
    check_ok(h != BI_OOM, "bi_neg");
    *res = h;
}
void compat_fmpz_abs(u64 *res, const u64 *a) {
    if (bi_is_neg(&g_pool, *a)) compat_fmpz_neg(res, a);
    else *res = *a;
}
void compat_fmpz_add(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_add(&g_pool, *a, *b); check_ok(h != BI_OOM, "bi_add"); *res = h;
}
void compat_fmpz_add_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&g_pool, 0, b); check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_add(&g_pool, *a, bh); check_ok(h != BI_OOM, "bi_add"); *res = h;
}
void compat_fmpz_sub(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_sub(&g_pool, *a, *b); check_ok(h != BI_OOM, "bi_sub"); *res = h;
}
void compat_fmpz_sub_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&g_pool, 0, b); check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_sub(&g_pool, *a, bh); check_ok(h != BI_OOM, "bi_sub"); *res = h;
}
void compat_fmpz_mul(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_mul(&g_pool, *a, *b); check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_mul_si(u64 *res, const u64 *a, slong b) {
    u64 bh = bi_from_i64(&g_pool, b); check_ok(bh != BI_OOM, "bi_from_i64");
    u64 h = bi_mul(&g_pool, *a, bh); check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_mul_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&g_pool, 0, b); check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_mul(&g_pool, *a, bh); check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_gcd(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_gcd(&g_pool, *a, *b); check_ok(h != BI_OOM, "bi_gcd"); *res = h;
}
void compat_fmpz_divexact(u64 *res, const u64 *a, const u64 *b) {
    u64 rem = BI_ZERO;
    u64 q = bi_divmod(&g_pool, *a, *b, &rem);
    check_ok(q != BI_OOM, "bi_divmod");
    *res = q;
}
void compat_fmpz_randtest_unsigned(u64 *f, compat_rand_s *state, slong bits) {
    if (bits <= 0 || compat_n_randint(state, 5) == 0) { *f = BI_ZERO; return; }
    slong b = 1 + (slong)compat_n_randint(state, (ulong)bits);
    if (b <= 62) {
        ulong v = compat_n_randbits(state, (unsigned)b);
        compat_fmpz_set_ui(f, v);
        return;
    }
    slong nlimbs = (b + 63) / 64;
    if (nlimbs > 16) nlimbs = 16;
    u64 limbs[16];
    for (slong i = 0; i < nlimbs; i++) limbs[i] = compat_n_randlimb(state);
    unsigned rem_bits = (unsigned)(b % 64);
    if (rem_bits != 0) limbs[nlimbs - 1] &= ((1ULL << rem_bits) - 1ULL);
    while (nlimbs > 0 && limbs[nlimbs - 1] == 0) nlimbs--;
    if (nlimbs == 0) { *f = BI_ZERO; return; }
    u64 h = bi_pack_limbs(&g_pool, 0, limbs, (u64)nlimbs);
    check_ok(h != BI_OOM, "bi_pack_limbs");
    *f = h;
}
void compat_fmpz_randtest(u64 *f, compat_rand_s *state, slong bits) {
    compat_fmpz_randtest_unsigned(f, state, bits);
    if (*f != BI_ZERO && compat_n_randint(state, 2)) compat_fmpz_neg(f, f);
}
void compat_fmpz_randtest_not_zero(u64 *f, compat_rand_s *state, slong bits) {
    if (bits <= 0) bits = 1;
    compat_fmpz_randtest(f, state, bits);
    if (*f == BI_ZERO) *f = compat_n_randint(state, 2) ? BI_ONE : BI_NEG_ONE;
}
void compat_fmpz_print(const u64 *x) {
    if ((*x & 1ULL) == 1ULL) fprintf(stderr, "%ld", (long)(((slong)*x) >> 1));
    else fprintf(stderr, "<bigint %llu limbs>", (unsigned long long)bi_limb_len(&g_pool, *x));
}

/* ---- fmpq ---- */
void compat_fmpq_init(BigRat *x) { g_live_objs++; x->num = BI_ZERO; x->den = BI_ONE; }
void compat_fmpq_clear(BigRat *x) { x->num = BI_ZERO; x->den = BI_ONE; g_live_objs--; compat_maybe_reset(); }
void compat_fmpq_zero(BigRat *x) { x->num = BI_ZERO; x->den = BI_ONE; }
void compat_fmpq_one(BigRat *x) { x->num = BI_ONE; x->den = BI_ONE; }
void compat_fmpq_set(BigRat *res, const BigRat *x) { *res = *x; }
void compat_fmpq_set_si(BigRat *res, slong p, ulong q) {
    u64 pn = bi_from_i64(&g_pool, p);
    u64 qd = bi_from_mag1(&g_pool, 0, q);
    check_ok(pn != BI_OOM && qd != BI_OOM, "fmpq_set_si");
    check_ok(br_normalize(&g_pool, res, pn, qd), "br_normalize");
}
void compat_fmpq_set_fmpz_frac(BigRat *res, const u64 *p, const u64 *q) {
    check_ok(br_normalize(&g_pool, res, *p, *q), "br_normalize");
}
int compat_fmpq_is_zero(const BigRat *x) { return x->num == BI_ZERO; }
int compat_fmpq_is_one(const BigRat *x) { return x->num == BI_ONE && x->den == BI_ONE; }
int compat_fmpq_equal(const BigRat *a, const BigRat *b) {
    return bi_cmp(&g_pool, a->num, b->num) == 0 && bi_cmp(&g_pool, a->den, b->den) == 0;
}
int compat_fmpq_cmp(const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    i64 c = br_cmp(&g_pool, &aa, &bb);
    return (c > 0) - (c < 0);
}
void compat_fmpq_neg(BigRat *res, const BigRat *a) {
    u64 n = bi_neg(&g_pool, a->num); check_ok(n != BI_OOM, "bi_neg");
    res->num = n; res->den = a->den;
}
void compat_fmpq_add(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    check_ok(br_add(&g_pool, res, &aa, &bb), "br_add");
}
void compat_fmpq_add_fmpz(BigRat *res, const BigRat *a, const u64 *b) {
    BigRat aa = *a, bb = {*b, BI_ONE};
    check_ok(br_add(&g_pool, res, &aa, &bb), "br_add");
}
void compat_fmpq_sub(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    check_ok(br_sub(&g_pool, res, &aa, &bb), "br_sub");
}
void compat_fmpq_mul(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    check_ok(br_mul(&g_pool, res, &aa, &bb), "br_mul");
}
void compat_fmpq_div(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    check_ok(br_div(&g_pool, res, &aa, &bb), "br_div");
}
void compat_fmpq_inv(BigRat *res, const BigRat *a) {
    check_ok(br_normalize(&g_pool, res, a->den, a->num), "br_normalize");
}
void compat_fmpq_canonicalise(BigRat *res) {
    check_ok(br_normalize(&g_pool, res, res->num, res->den), "br_normalize");
}
void compat_fmpq_randtest(BigRat *res, compat_rand_s *state, slong bits) {
    u64 n, d;
    compat_fmpz_randtest(&n, state, bits);
    compat_fmpz_randtest_unsigned(&d, state, bits);
    if (d == BI_ZERO) d = BI_ONE;
    check_ok(br_normalize(&g_pool, res, n, d), "br_normalize");
}
void compat_fmpq_randtest_not_zero(BigRat *res, compat_rand_s *state, slong bits) {
    u64 n, d;
    compat_fmpz_randtest_not_zero(&n, state, bits);
    compat_fmpz_randtest_unsigned(&d, state, bits);
    if (d == BI_ZERO) d = BI_ONE;
    check_ok(br_normalize(&g_pool, res, n, d), "br_normalize");
}
void compat_fmpq_print(const BigRat *x) {
    compat_fmpz_print(&x->num); fprintf(stderr, "/"); compat_fmpz_print(&x->den);
}

/* ---- mag ---- */
void compat_mag_init(mag_t *x) { g_live_objs++; mag_zero(x); }
void compat_mag_clear(mag_t *x) { (void)x; g_live_objs--; compat_maybe_reset(); }
void compat_mag_zero(mag_t *x) { mag_zero(x); }
void compat_mag_one(mag_t *x) { mag_one(x); }
void compat_mag_inf(mag_t *x) { mag_inf(x); }
int compat_mag_is_zero(const mag_t *x) { return (int)mag_is_zero(x); }
int compat_mag_is_inf(const mag_t *x) { return (int)mag_is_inf(x); }
int compat_mag_is_finite(const mag_t *x) { return (int)mag_is_finite(x); }
void compat_mag_set(mag_t *res, const mag_t *x) { mag_set(res, x); }
void compat_mag_set_ui(mag_t *res, ulong x) { mag_set_ui(res, x); }
void compat_mag_set_ui_2exp_si(mag_t *res, ulong x, slong e) { mag_set_ui_2exp_si(res, x, e); }
void compat_mag_set_ui_lower(mag_t *res, ulong x) { mag_set_ui_lower(res, x); }
void compat_mag_set_d(mag_t *res, double x) {
    if (isnan(x) || isinf(x)) { mag_inf(res); return; }
    x = fabs(x);
    if (x == 0.0) { mag_zero(res); return; }
    int e = 0;
    double m = frexp(x, &e);
    ulong man = (ulong)ceil(ldexp(m, 30));
    mag_set_ui_2exp_si(res, man, (slong)e - 30);
}
int compat_mag_cmp(const mag_t *x, const mag_t *y) {
    i64 c = mag_cmp(x, y); return (c > 0) - (c < 0);
}
int compat_mag_equal(const mag_t *x, const mag_t *y) {
    return mag_cmp(x, y) == 0;
}
void compat_mag_get_fmpq(BigRat *res, const mag_t *x) {
    if (mag_is_zero(x)) { res->num = BI_ZERO; res->den = BI_ONE; return; }
    u64 m = bi_from_mag1(&g_pool, 0, x->man); check_ok(m != BI_OOM, "bi_from_mag1");
    slong e = x->exp - 30;
    u64 num = m, den = BI_ONE;
    if (e > 0) {
        num = arf_bi_shl(&g_pool, m, (u64)e); check_ok(num != BI_OOM, "arf_bi_shl");
    } else if (e < 0) {
        den = arf_bi_shl(&g_pool, BI_ONE, (u64)(-e)); check_ok(den != BI_OOM, "arf_bi_shl");
    }
    check_ok(br_normalize(&g_pool, res, num, den), "br_normalize");
}
int compat_mag_cmp_2exp_si(const mag_t *x, slong e) {
    mag_t t; mag_set_ui_2exp_si(&t, 1ULL, e);
    return compat_mag_cmp(x, &t);
}
void compat_mag_max(mag_t *z, const mag_t *x, const mag_t *y) { mag_max(z, x, y); }
void compat_mag_min(mag_t *z, const mag_t *x, const mag_t *y) { mag_min(z, x, y); }
void compat_mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e) { mag_mul_2exp_si(z, x, e); }
void compat_mag_add(mag_t *z, const mag_t *x, const mag_t *y) { mag_add(z, x, y); }
void compat_mag_add_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    /* Lower bound on x + y: if either inf -> inf; else floor((x+y)). */
    if (mag_is_inf(x) || mag_is_inf(y)) { mag_inf(z); return; }
    if (mag_is_zero(x)) { mag_set(z, y); return; }
    if (mag_is_zero(y)) { mag_set(z, x); return; }
    arf_t ax, ay, az; mag_t err;
    check_ok(qqbar_arf_set_mag(&g_pool, &ax, x), "arf_set_mag");
    check_ok(qqbar_arf_set_mag(&g_pool, &ay, y), "arf_set_mag");
    check_ok(arf_add_err(&g_actx, &az, &err, &ax, &ay, 64), "arf_add_err");
    arf_get_mag_lower(&g_pool, z, &az);
}
void compat_mag_add_ui_2exp_si(mag_t *z, const mag_t *x, ulong c, slong e) { mag_add_ui_2exp_si(z, x, c, e); }
void compat_mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y) { mag_sub_lower(z, x, y); }
void compat_mag_mul(mag_t *z, const mag_t *x, const mag_t *y) { mag_mul(z, x, y); }
void compat_mag_mul_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    if (mag_is_zero(x) || mag_is_zero(y)) { mag_zero(z); return; }
    if (mag_is_inf(x) || mag_is_inf(y)) { mag_inf(z); return; }
    arf_t ax, ay, az; mag_t err;
    check_ok(qqbar_arf_set_mag(&g_pool, &ax, x), "arf_set_mag");
    check_ok(qqbar_arf_set_mag(&g_pool, &ay, y), "arf_set_mag");
    check_ok(arf_mul_err(&g_actx, &az, &err, &ax, &ay, 64), "arf_mul_err");
    arf_get_mag_lower(&g_pool, z, &az);
}
void compat_mag_mul_ui(mag_t *z, const mag_t *x, ulong y) {
    mag_t my; mag_set_ui(&my, y); mag_mul(z, x, &my);
}
void compat_mag_div(mag_t *z, const mag_t *x, const mag_t *y) { mag_div(z, x, y); }
void compat_mag_div_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    if (mag_is_zero(x) || mag_is_inf(y)) { mag_zero(z); return; }
    if (mag_is_inf(x) || mag_is_zero(y)) { mag_inf(z); return; }
    arf_t ax, ay, az; mag_t err;
    check_ok(qqbar_arf_set_mag(&g_pool, &ax, x), "arf_set_mag");
    check_ok(qqbar_arf_set_mag(&g_pool, &ay, y), "arf_set_mag");
    check_ok(arf_div_err(&g_actx, &az, &err, &ax, &ay, 64), "arf_div_err");
    arf_get_mag_lower(&g_pool, z, &az);
}
void compat_mag_sqrt(mag_t *z, const mag_t *x) { mag_sqrt(z, x); }
void compat_mag_pow_ui(mag_t *z, const mag_t *x, ulong e) { mag_pow_ui(z, x, e); }
void compat_mag_geom_series(mag_t *res, const mag_t *x, ulong n) { mag_geom_series(res, x, n); }
void compat_mag_randtest(mag_t *x, compat_rand_s *state, slong expbits) {
    if (compat_n_randint(state, 8) == 0) { mag_zero(x); return; }
    /* Keep exponent within slong MAG_EXP_BOUND (clamp expbits <= 40). */
    slong eb = expbits > 40 ? 40 : (expbits < 1 ? 1 : expbits);
    ulong man = MAG_LIMB_MIN + compat_n_randint(state, MAG_LIMB_MIN);
    slong e = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)eb)));
    if (compat_n_randint(state, 2)) e = -e;
    x->man = man;
    x->exp = e;
}
void compat_mag_randtest_special(mag_t *x, compat_rand_s *state, slong expbits) {
    if (compat_n_randint(state, 12) == 0) { mag_inf(x); return; }
    compat_mag_randtest(x, state, expbits);
}
void compat_mag_print(const mag_t *x) {
    if (mag_is_zero(x)) fprintf(stderr, "0");
    else if (mag_is_inf(x)) fprintf(stderr, "+inf");
    else fprintf(stderr, "(%llu * 2^%ld)", (unsigned long long)x->man, (long)(x->exp - 30));
}
void compat_mag_printd(const mag_t *x, slong d) { (void)d; compat_mag_print(x); }

/* ---- arf ---- */
void compat_arf_init(arf_t *x) { g_live_objs++; arf_zero(x); }
void compat_arf_clear(arf_t *x) { (void)x; g_live_objs--; compat_maybe_reset(); }
void compat_arf_zero(arf_t *x) { arf_zero(x); }
void compat_arf_one(arf_t *x) { arf_one(x); }
void compat_arf_pos_inf(arf_t *x) { arf_pos_inf(x); }
void compat_arf_neg_inf(arf_t *x) { arf_neg_inf(x); }
void compat_arf_nan(arf_t *x) { arf_nan(x); }
int compat_arf_is_zero(const arf_t *x) { return (int)arf_is_zero(x); }
int compat_arf_is_one(const arf_t *x) {
    return x->special == ARF_SPECIAL_FINITE && x->mant == BI_ONE && x->exp == 0;
}
int compat_arf_is_finite(const arf_t *x) { return (int)arf_is_finite(x); }
int compat_arf_is_nan(const arf_t *x) { return (int)arf_is_nan(x); }
int compat_arf_is_pos_inf(const arf_t *x) { return x->special == ARF_SPECIAL_POS_INF; }
int compat_arf_is_neg_inf(const arf_t *x) { return x->special == ARF_SPECIAL_NEG_INF; }
int compat_arf_is_inf(const arf_t *x) {
    return x->special == ARF_SPECIAL_POS_INF || x->special == ARF_SPECIAL_NEG_INF;
}
int compat_arf_sgn(const arf_t *x) { i64 s = arf_sgn(&g_pool, x); return (s > 0) - (s < 0); }
void compat_arf_set(arf_t *res, const arf_t *x) { arf_set(res, x); }
void compat_arf_neg(arf_t *res, const arf_t *x) { check_ok(arf_neg(&g_pool, res, x), "arf_neg"); }
void compat_arf_abs(arf_t *res, const arf_t *x) { check_ok(arf_abs(&g_pool, res, x), "arf_abs"); }
void compat_arf_set_si(arf_t *res, slong v) { check_ok(arf_set_si(&g_pool, res, v), "arf_set_si"); }
void compat_arf_set_ui(arf_t *res, ulong v) {
    u64 h = bi_from_mag1(&g_pool, 0, v); check_ok(h != BI_OOM, "bi_from_mag1");
    check_ok(arf_set_fmpz(res, h), "arf_set_fmpz");
}
void compat_arf_set_fmpz(arf_t *res, const u64 *z) { check_ok(arf_set_fmpz(res, *z), "arf_set_fmpz"); }
void compat_arf_set_fmpz_2exp(arf_t *res, const u64 *z, const u64 *e) {
    slong es = compat_fmpz_get_si(e);
    check_ok(arf_set_fmpz_2exp(&g_pool, res, *z, es), "arf_set_fmpz_2exp");
}
void compat_arf_set_mag(arf_t *res, const mag_t *m) {
    if (mag_is_inf(m)) { arf_pos_inf(res); return; }
    check_ok(qqbar_arf_set_mag(&g_pool, res, m), "qqbar_arf_set_mag");
}
void compat_arf_get_mag(mag_t *res, const arf_t *x) { arf_get_mag(&g_pool, res, x); }
void compat_arf_get_mag_lower(mag_t *res, const arf_t *x) { arf_get_mag_lower(&g_pool, res, x); }
void compat_arf_get_fmpq(BigRat *res, const arf_t *x) {
    if (arf_is_zero(x) || !arf_is_finite(x)) { res->num = BI_ZERO; res->den = BI_ONE; return; }
    u64 num = x->mant, den = BI_ONE;
    if (x->exp > 0) {
        num = arf_bi_shl(&g_pool, x->mant, (u64)x->exp); check_ok(num != BI_OOM, "arf_bi_shl");
    } else if (x->exp < 0) {
        den = arf_bi_shl(&g_pool, BI_ONE, (u64)(-x->exp)); check_ok(den != BI_OOM, "arf_bi_shl");
    }
    check_ok(br_normalize(&g_pool, res, num, den), "br_normalize");
}
int compat_arf_cmp(const arf_t *x, const arf_t *y) {
    i64 c = arf_cmp(&g_pool, x, y); return (c > 0) - (c < 0);
}
int compat_arf_cmpabs(const arf_t *x, const arf_t *y) {
    arf_t ax, ay;
    check_ok(arf_abs(&g_pool, &ax, x), "arf_abs");
    check_ok(arf_abs(&g_pool, &ay, y), "arf_abs");
    return compat_arf_cmp(&ax, &ay);
}
int compat_arf_cmpabs_mag(const arf_t *x, const mag_t *m) {
    i64 c = arf_cmp_abs_mag(&g_pool, x, m); return (c > 0) - (c < 0);
}
int compat_arf_equal(const arf_t *x, const arf_t *y) {
    if (x->special != y->special) return 0;
    if (x->special != ARF_SPECIAL_FINITE) return 1;
    return arf_cmp(&g_pool, x, y) == 0;
}
void compat_arf_mul_2exp_si(arf_t *y, const arf_t *x, slong e) {
    arf_set(y, x);
    if (y->special == ARF_SPECIAL_FINITE && y->mant != BI_ZERO) y->exp += e;
}
static int compat_arf_apply_rnd(arf_t *res, const mag_t *err, int rnd) {
    if (mag_is_zero(err) || res->special != ARF_SPECIAL_FINITE) return 0;
    arf_t e_arf, tmp; mag_t e2;
    check_ok(qqbar_arf_set_mag(&g_pool, &e_arf, err), "arf_set_mag");
    int s = compat_arf_sgn(res);
    int add_e = 0, sub_e = 0;
    if (rnd == (int)ARF_RND_UP) { if (s >= 0) add_e = 1; else sub_e = 1; }
    else if (rnd == (int)ARF_RND_DOWN) { if (s > 0) sub_e = 1; else if (s < 0) add_e = 1; }
    else if (rnd == (int)ARF_RND_CEIL) { add_e = 1; }
    else if (rnd == (int)ARF_RND_FLOOR) { sub_e = 1; }
    if (add_e) {
        check_ok(arf_add_err(&g_actx, &tmp, &e2, res, &e_arf, 256), "arf_add_err");
        arf_set(res, &tmp);
    } else if (sub_e) {
        check_ok(arf_sub_err(&g_actx, &tmp, &e2, res, &e_arf, 256), "arf_sub_err");
        arf_set(res, &tmp);
    }
    return 1;
}
static ulong clamp_arf_prec(slong prec) {
    if (prec <= 0 || prec > 4096) return 4096;
    return (ulong)prec;
}
int compat_arf_add(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    check_ok(arf_add_err(&g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_add_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_sub(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    check_ok(arf_sub_err(&g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_sub_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_mul(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    check_ok(arf_mul_err(&g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_mul_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_mul_ui(arf_t *res, const arf_t *x, ulong y, slong prec, int rnd) {
    arf_t ay; compat_arf_set_ui(&ay, y);
    return compat_arf_mul(res, x, &ay, prec, rnd);
}
int compat_arf_div(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    check_ok(arf_div_err(&g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_div_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_sqrt(arf_t *res, const arf_t *x, slong prec, int rnd) {
    mag_t err;
    check_ok(arf_sqrt_err(&g_actx, res, &err, x, clamp_arf_prec(prec)), "arf_sqrt_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
void compat_arf_randtest(arf_t *x, compat_rand_s *state, slong bits, slong mag_bits) {
    if (compat_n_randint(state, 8) == 0) { arf_zero(x); return; }
    u64 m;
    compat_fmpz_randtest(&m, state, bits > 0 ? bits : 1);
    slong eb = mag_bits > 20 ? 20 : (mag_bits < 1 ? 1 : mag_bits);
    slong e = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)eb)));
    if (compat_n_randint(state, 2)) e = -e;
    check_ok(arf_set_fmpz_2exp(&g_pool, x, m, e), "arf_set_fmpz_2exp");
}
void compat_arf_randtest_special(arf_t *x, compat_rand_s *state, slong bits, slong mag_bits) {
    ulong c = compat_n_randint(state, 16);
    if (c == 0) { arf_pos_inf(x); return; }
    if (c == 1) { arf_neg_inf(x); return; }
    if (c == 2) { arf_nan(x); return; }
    compat_arf_randtest(x, state, bits, mag_bits);
}
void compat_arf_print(const arf_t *x) {
    if (x->special == ARF_SPECIAL_POS_INF) fprintf(stderr, "+inf");
    else if (x->special == ARF_SPECIAL_NEG_INF) fprintf(stderr, "-inf");
    else if (x->special == ARF_SPECIAL_NAN) fprintf(stderr, "nan");
    else { compat_fmpz_print(&x->mant); fprintf(stderr, "*2^%ld", (long)x->exp); }
}
void compat_arf_printd(const arf_t *x, slong d) { (void)d; compat_arf_print(x); }

/* ---- arb ---- */
void compat_arb_init(arb_t *x) { g_live_objs++; arb_zero(x); }
void compat_arb_clear(arb_t *x) { (void)x; g_live_objs--; compat_maybe_reset(); }
void compat_arb_zero(arb_t *x) { arb_zero(x); }
void compat_arb_one(arb_t *x) { arb_one(x); }
void compat_arb_indeterminate(arb_t *x) { arb_indeterminate(x); }
int compat_arb_is_finite(const arb_t *x) { return (int)arb_is_finite(x); }
int compat_arb_is_zero(const arb_t *x) { return (int)arb_is_zero(x); }
int compat_arb_is_nonzero(const arb_t *x) { return (int)arb_is_nonzero(&g_pool, x); }
int compat_arb_is_positive(const arb_t *x) { return (int)arb_is_positive(&g_pool, x); }
int compat_arb_is_negative(const arb_t *x) { return (int)arb_is_negative(&g_pool, x); }
int compat_arb_contains_zero(const arb_t *x) { return (int)arb_contains_zero(&g_pool, x); }
void compat_arb_set(arb_t *res, const arb_t *x) { arb_set(res, x); }
void compat_arb_set_si(arb_t *res, slong v) { check_ok(arb_set_si(&g_pool, res, v), "arb_set_si"); }
void compat_arb_set_ui(arb_t *res, ulong v) {
    u64 h = bi_from_mag1(&g_pool, 0, v); check_ok(h != BI_OOM, "bi_from_mag1");
    check_ok(arb_set_fmpz(res, h), "arb_set_fmpz");
}
void compat_arb_set_fmpz(arb_t *res, const u64 *z) { check_ok(arb_set_fmpz(res, *z), "arb_set_fmpz"); }
void compat_arb_set_fmpq(arb_t *res, const BigRat *q, slong prec) {
    check_ok(arb_set_fmpq(&g_actx, res, q, (ulong)(prec > 1 ? prec : 2)), "arb_set_fmpq");
}
void compat_arb_set_round(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_set_round(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_set_round");
}
void compat_arb_neg(arb_t *res, const arb_t *x) { check_ok(arb_neg(&g_pool, res, x), "arb_neg"); }
void compat_arb_abs(arb_t *res, const arb_t *x) { check_ok(arb_abs(&g_pool, res, x), "arb_abs"); }
void compat_arb_add_error_mag(arb_t *x, const mag_t *err) { arb_add_error_mag(x, err); }
void compat_arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e) { arb_mul_2exp_si(res, x, e); }
void compat_arb_add(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    check_ok(arb_add(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_add");
}
void compat_arb_add_si(arb_t *res, const arb_t *x, slong y, slong prec) {
    arb_t t; check_ok(arb_set_si(&g_pool, &t, y), "arb_set_si");
    compat_arb_add(res, x, &t, prec);
}
void compat_arb_add_ui(arb_t *res, const arb_t *x, ulong y, slong prec) {
    arb_t t; compat_arb_set_ui(&t, y); compat_arb_add(res, x, &t, prec);
}
void compat_arb_sub(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    check_ok(arb_sub(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_sub");
}
void compat_arb_sub_si(arb_t *res, const arb_t *x, slong y, slong prec) {
    arb_t t; check_ok(arb_set_si(&g_pool, &t, y), "arb_set_si");
    compat_arb_sub(res, x, &t, prec);
}
void compat_arb_sub_ui(arb_t *res, const arb_t *x, ulong y, slong prec) {
    arb_t t; compat_arb_set_ui(&t, y); compat_arb_sub(res, x, &t, prec);
}
void compat_arb_mul(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    check_ok(arb_mul(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_mul");
}
void compat_arb_sqr(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_sqr(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_sqr");
}
void compat_arb_mul_si(arb_t *res, const arb_t *x, slong c, slong prec) {
    check_ok(arb_mul_si(&g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "arb_mul_si");
}
void compat_arb_mul_ui(arb_t *res, const arb_t *x, ulong c, slong prec) {
    arb_t t; compat_arb_set_ui(&t, c); compat_arb_mul(res, x, &t, prec);
}
void compat_arb_div(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    check_ok(arb_div(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_div");
}
void compat_arb_div_si(arb_t *res, const arb_t *x, slong c, slong prec) {
    check_ok(arb_div_si(&g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "arb_div_si");
}
void compat_arb_div_ui(arb_t *res, const arb_t *x, ulong c, slong prec) {
    arb_t t; compat_arb_set_ui(&t, c); compat_arb_div(res, x, &t, prec);
}
void compat_arb_inv(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_inv(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_inv");
}
void compat_arb_sqrt(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_sqrt(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_sqrt");
}
void compat_arb_pow_ui(arb_t *res, const arb_t *x, ulong e, slong prec) {
    check_ok(arb_pow_ui(&g_actx, res, x, e, (ulong)(prec > 1 ? prec : 2)), "arb_pow_ui");
}
void compat_arb_hypot(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    check_ok(arb_hypot(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_hypot");
}
void compat_arb_atan(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_atan(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_atan");
}
void compat_arb_atanh(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_atanh(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_atanh");
}
void compat_arb_const_pi(arb_t *res, slong prec) {
    check_ok(arb_const_pi(&g_actx, res, (ulong)(prec > 1 ? prec : 2)), "arb_const_pi");
}
void compat_arb_const_log2(arb_t *res, slong prec) {
    check_ok(arb_const_log2(&g_actx, res, (ulong)(prec > 1 ? prec : 2)), "arb_const_log2");
}
void compat_arb_exp(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_exp(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_exp");
}
void compat_arb_log(arb_t *res, const arb_t *x, slong prec) {
    check_ok(arb_log(&g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_log");
}
void compat_arb_sin_cos(arb_t *s, arb_t *c, const arb_t *x, slong prec) {
    check_ok(arb_sin_cos(&g_actx, s, c, x, (ulong)(prec > 1 ? prec : 2)), "arb_sin_cos");
}
void compat_arb_sin(arb_t *s, const arb_t *x, slong prec) {
    arb_t c; compat_arb_sin_cos(s, &c, x, prec);
}
void compat_arb_cos(arb_t *c, const arb_t *x, slong prec) {
    arb_t s; compat_arb_sin_cos(&s, c, x, prec);
}
int compat_arb_overlaps(const arb_t *x, const arb_t *y) { return (int)arb_overlaps(&g_actx, x, y); }
int compat_arb_equal(const arb_t *x, const arb_t *y) {
    return compat_arf_equal(&x->mid, &y->mid) && mag_cmp(&x->rad, &y->rad) == 0;
}
int compat_arb_contains(const arb_t *x, const arb_t *y) {
    if (!arb_is_finite(x)) return 1;
    if (!arb_is_finite(y)) return 0;
    /* Exact check: |y->mid - x->mid| + y->rad <= x->rad using high precision. */
    u64 bx = arf_is_zero(&x->mid) ? 1 : arf_bi_bitlen(&g_pool, x->mid.mant);
    u64 by = arf_is_zero(&y->mid) ? 1 : arf_bi_bitlen(&g_pool, y->mid.mant);
    ulong prec = (bx > by ? bx : by) + 128;
    if (prec < 256) prec = 256;
    arf_t dm, xr, yr, lhs; mag_t e1, e2;
    check_ok(arf_sub_err(&g_actx, &dm, &e1, &y->mid, &x->mid, prec), "arf_sub_err");
    check_ok(arf_abs(&g_pool, &dm, &dm), "arf_abs");
    check_ok(qqbar_arf_set_mag(&g_pool, &xr, &x->rad), "arf_set_mag");
    check_ok(qqbar_arf_set_mag(&g_pool, &yr, &y->rad), "arf_set_mag");
    if (mag_is_zero(&e1)) {
        check_ok(arf_add_err(&g_actx, &lhs, &e2, &dm, &yr, prec + 64), "arf_add_err");
        if (mag_is_zero(&e2)) return arf_cmp(&g_pool, &lhs, &xr) <= 0;
    }
    /* Fallback to conservative check with e1+e2 */
    mag_t dmag; arf_get_mag(&g_pool, &dmag, &dm);
    mag_add(&dmag, &dmag, &e1);
    mag_add(&dmag, &dmag, &y->rad);
    return mag_cmp(&dmag, &x->rad) <= 0;
}
int compat_arb_contains_fmpq(const arb_t *x, const BigRat *y) {
    if (!arb_is_finite(x)) return 1;
    arb_t q;
    check_ok(arb_set_fmpq(&g_actx, &q, y, 256), "arb_set_fmpq");
    return (int)arb_overlaps(&g_actx, x, &q);
}
void compat_arb_get_rand_fmpq(BigRat *q, compat_rand_s *state, const arb_t *x, slong bits) {
    (void)bits;
    if (!arb_is_finite(x)) { compat_fmpq_randtest(q, state, 10); return; }
    BigRat m, r;
    compat_arf_get_fmpq(&m, &x->mid);
    if (mag_is_zero(&x->rad)) { *q = m; return; }
    compat_mag_get_fmpq(&r, &x->rad);
    slong k = (slong)compat_n_randint(state, 5) - 2; /* -2..2 */
    BigRat frac; compat_fmpq_set_si(&frac, k, 2);
    BigRat off; compat_fmpq_mul(&off, &r, &frac);
    compat_fmpq_add(q, &m, &off);
}
void compat_arb_addmul(arb_t *z, const arb_t *x, const arb_t *y, slong prec) {
    arb_t t; compat_arb_mul(&t, x, y, prec); compat_arb_add(z, z, &t, prec);
}
void compat_arb_randtest(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits);
void compat_arb_randtest_special(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    if (compat_n_randint(state, 16) == 0) { arb_indeterminate(x); return; }
    compat_arb_randtest(x, state, prec, mag_bits);
}
int compat_arb_gt(const arb_t *x, const arb_t *y) { return (int)arb_gt(&g_actx, x, y); }
int compat_arb_lt(const arb_t *x, const arb_t *y) { return (int)arb_lt(&g_actx, x, y); }
int compat_arb_get_unique_fmpz(u64 *z, const arb_t *x) { return (int)arb_get_unique_fmpz(&g_actx, z, x); }
slong compat_arb_rel_accuracy_bits(const arb_t *x) {
    if (!arb_is_finite(x)) return -ARF_PREC_EXACT;
    if (mag_is_zero(&x->rad)) return ARF_PREC_EXACT;
    if (arf_is_zero(&x->mid)) return -ARF_PREC_EXACT;
    mag_t m; arf_get_mag_lower(&g_pool, &m, &x->mid);
    if (mag_is_zero(&m)) return -ARF_PREC_EXACT;
    return m.exp - x->rad.exp - 1;
}
void compat_arb_randtest_exact(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    mag_zero(&x->rad);
}
void compat_arb_randtest_precise(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    if (arf_is_zero(&x->mid) || compat_n_randint(state, 4) == 0) {
        mag_zero(&x->rad);
    } else {
        mag_t m; arf_get_mag(&g_pool, &m, &x->mid);
        mag_mul_2exp_si(&x->rad, &m, -(prec > 4 ? prec : 4));
    }
}
void compat_arb_randtest(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_precise(x, state, prec, mag_bits);
    if (compat_n_randint(state, 4) == 0) {
        mag_t r; compat_mag_randtest(&r, state, mag_bits > 8 ? 8 : mag_bits);
        arb_add_error_mag(x, &r);
    }
}
void compat_arb_randtest_wide(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    compat_mag_randtest(&x->rad, state, mag_bits > 8 ? 8 : mag_bits);
}
void compat_arb_print(const arb_t *x) {
    fprintf(stderr, "["); compat_arf_print(&x->mid); fprintf(stderr, " +/- ");
    compat_mag_print(&x->rad); fprintf(stderr, "]");
}
void compat_arb_printd(const arb_t *x, slong d) { (void)d; compat_arb_print(x); }
void compat_arb_printn(const arb_t *x, slong d, ulong flags) { (void)d; (void)flags; compat_arb_print(x); }

/* ---- acb ---- */
void compat_acb_init(acb_t *z) { g_live_objs++; acb_zero(z); }
void compat_acb_clear(acb_t *z) { (void)z; g_live_objs--; compat_maybe_reset(); }
void compat_acb_zero(acb_t *z) { acb_zero(z); }
void compat_acb_one(acb_t *z) { acb_one(z); }
void compat_acb_onei(acb_t *z) { acb_onei(z); }
void compat_acb_indeterminate(acb_t *z) { acb_indeterminate(z); }
int compat_acb_is_finite(const acb_t *z) { return (int)acb_is_finite(z); }
int compat_acb_is_zero(const acb_t *z) { return (int)acb_is_zero(z); }
int compat_acb_is_real(const acb_t *z) { return (int)acb_is_real(z); }
int compat_acb_contains_zero(const acb_t *z) { return (int)acb_contains_zero(&g_pool, z); }
int compat_acb_overlaps(const acb_t *x, const acb_t *y) { return (int)acb_overlaps(&g_actx, x, y); }
int compat_acb_equal(const acb_t *x, const acb_t *y) {
    return compat_arb_equal(&x->real, &y->real) && compat_arb_equal(&x->imag, &y->imag);
}
int compat_acb_contains(const acb_t *x, const acb_t *y) {
    return compat_arb_contains(&x->real, &y->real) && compat_arb_contains(&x->imag, &y->imag);
}
void compat_acb_randtest_special(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_special(&x->real, state, prec, mag_bits);
    compat_arb_randtest_special(&x->imag, state, prec, mag_bits);
}
void compat_acb_set(acb_t *res, const acb_t *z) { acb_set(res, z); }
void compat_acb_set_arb(acb_t *res, const arb_t *x) { acb_set_arb(res, x); }
void compat_acb_set_si(acb_t *res, slong v) { check_ok(acb_set_si(&g_pool, res, v), "acb_set_si"); }
void compat_acb_set_fmpq(acb_t *res, const BigRat *q, slong prec) {
    check_ok(acb_set_fmpq(&g_actx, res, q, (ulong)(prec > 1 ? prec : 2)), "acb_set_fmpq");
}
void compat_acb_set_round(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_set_round(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_set_round");
}
void compat_acb_neg(acb_t *res, const acb_t *z) { check_ok(acb_neg(&g_pool, res, z), "acb_neg"); }
void compat_acb_conj(acb_t *res, const acb_t *z) { check_ok(acb_conj(&g_pool, res, z), "acb_conj"); }
void compat_acb_add(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    check_ok(acb_add(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_add");
}
void compat_acb_sub(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    check_ok(acb_sub(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_sub");
}
void compat_acb_mul(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    check_ok(acb_mul(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_mul");
}
void compat_acb_mul_arb(acb_t *res, const acb_t *x, const arb_t *c, slong prec) {
    check_ok(acb_mul_arb(&g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "acb_mul_arb");
}
void compat_acb_inv(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_inv(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_inv");
}
void compat_acb_div(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    check_ok(acb_div(&g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_div");
}
void compat_acb_pow_ui(acb_t *res, const acb_t *z, ulong e, slong prec) {
    check_ok(acb_pow_ui(&g_actx, res, z, e, (ulong)(prec > 1 ? prec : 2)), "acb_pow_ui");
}
void compat_acb_abs(arb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_abs(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_abs");
}
void compat_acb_arg(arb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_arg(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_arg");
}
void compat_acb_sqrt(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_sqrt(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_sqrt");
}
void compat_acb_exp(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_exp(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_exp");
}
void compat_acb_log(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_log(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_log");
}
void compat_acb_sin(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_sin(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_sin");
}
void compat_acb_cos(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_cos(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_cos");
}
void compat_acb_sin_cos(acb_t *s, acb_t *c, const acb_t *z, slong prec) {
    acb_t tz = *z;
    compat_acb_sin(s, &tz, prec);
    compat_acb_cos(c, &tz, prec);
}
void compat_acb_atan(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_atan(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_atan");
}
void compat_acb_atanh(acb_t *res, const acb_t *z, slong prec) {
    check_ok(acb_atanh(&g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_atanh");
}
void compat_acb_randtest(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest(&x->real, state, prec, mag_bits);
    compat_arb_randtest(&x->imag, state, prec, mag_bits);
}
void compat_acb_randtest_precise(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_precise(&x->real, state, prec, mag_bits);
    compat_arb_randtest_precise(&x->imag, state, prec, mag_bits);
}
void compat_acb_print(const acb_t *x) {
    compat_arb_print(&x->real); fprintf(stderr, " + "); compat_arb_print(&x->imag); fprintf(stderr, "*I");
}
void compat_acb_printd(const acb_t *x, slong d) { (void)d; compat_acb_print(x); }
void compat_acb_printn(const acb_t *x, slong d, ulong flags) { (void)d; (void)flags; compat_acb_print(x); }

/* ---- fmpz_poly ---- */
void compat_fmpz_poly_init(fmpz_poly_t *p) { g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0; }
void compat_fmpz_poly_init2(fmpz_poly_t *p, slong alloc) {
    g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0;
    if (alloc > 0) check_ok(fmpz_poly_fit_length(&g_arena, p, (u64)alloc), "fmpz_poly_fit_length");
}
void compat_fmpz_poly_clear(fmpz_poly_t *p) { p->coeffs = NULL; p->length = 0; p->alloc = 0; g_live_objs--; compat_maybe_reset(); }
void compat_fmpz_poly_zero(fmpz_poly_t *p) { fmpz_poly_zero(p); }
void compat_fmpz_poly_one(fmpz_poly_t *p) { check_ok(fmpz_poly_one(&g_arena, p), "fmpz_poly_one"); }
void compat_fmpz_poly_set(fmpz_poly_t *res, const fmpz_poly_t *a) { check_ok(fmpz_poly_set(&g_arena, res, a), "fmpz_poly_set"); }
void compat_fmpz_poly_set_si(fmpz_poly_t *p, slong v) { check_ok(fmpz_poly_set_si(&g_pctx, p, v), "fmpz_poly_set_si"); }
void compat_fmpz_poly_set_ui(fmpz_poly_t *p, ulong v) {
    u64 h = bi_from_mag1(&g_pool, 0, v); check_ok(h != BI_OOM, "bi_from_mag1");
    if (h == BI_ZERO) { fmpz_poly_zero(p); return; }
    check_ok(fmpz_poly_fit_length(&g_arena, p, 1), "fit");
    p->coeffs[0] = h; p->length = 1;
}
void compat_fmpz_poly_set_coeff_fmpz(fmpz_poly_t *p, slong n, const u64 *x) {
    if (n < 0) return;
    if ((u64)n >= p->length) {
        if (*x == BI_ZERO) return;
        check_ok(fmpz_poly_fit_length(&g_arena, p, (u64)n + 1), "fit");
        for (u64 i = p->length; i < (u64)n; i++) p->coeffs[i] = BI_ZERO;
        p->coeffs[n] = *x; p->length = (u64)n + 1;
    } else {
        p->coeffs[n] = *x;
        fmpz_poly_normalise(p);
    }
}
void compat_fmpz_poly_set_coeff_si(fmpz_poly_t *p, slong n, slong x) {
    u64 h; compat_fmpz_set_si(&h, x); compat_fmpz_poly_set_coeff_fmpz(p, n, &h);
}
void compat_fmpz_poly_get_coeff_fmpz(u64 *x, const fmpz_poly_t *p, slong n) {
    if (n < 0 || (u64)n >= p->length) *x = BI_ZERO;
    else *x = p->coeffs[n];
}
slong compat_fmpz_poly_length(const fmpz_poly_t *p) { return (slong)p->length; }
slong compat_fmpz_poly_degree(const fmpz_poly_t *p) { return (slong)p->length - 1; }
int compat_fmpz_poly_is_zero(const fmpz_poly_t *p) { return (int)fmpz_poly_is_zero(p); }
int compat_fmpz_poly_is_one(const fmpz_poly_t *p) { return p->length == 1 && p->coeffs[0] == BI_ONE; }
int compat_fmpz_poly_equal(const fmpz_poly_t *a, const fmpz_poly_t *b) { return (int)fmpz_poly_equal(&g_pool, a, b); }
void compat_fmpz_poly_neg(fmpz_poly_t *res, const fmpz_poly_t *a) { check_ok(fmpz_poly_neg(&g_pctx, res, a), "fmpz_poly_neg"); }
void compat_fmpz_poly_add(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { check_ok(fmpz_poly_add(&g_pctx, res, a, b), "fmpz_poly_add"); }
void compat_fmpz_poly_sub(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { check_ok(fmpz_poly_sub(&g_pctx, res, a, b), "fmpz_poly_sub"); }
void compat_fmpz_poly_scalar_mul_fmpz(fmpz_poly_t *res, const fmpz_poly_t *a, const u64 *c) {
    check_ok(fmpz_poly_scalar_mul_fmpz(&g_pctx, res, a, *c), "fmpz_poly_scalar_mul_fmpz");
}
void compat_fmpz_poly_scalar_mul_si(fmpz_poly_t *res, const fmpz_poly_t *a, slong c) {
    u64 ch; compat_fmpz_set_si(&ch, c); compat_fmpz_poly_scalar_mul_fmpz(res, a, &ch);
}
void compat_fmpz_poly_scalar_divexact_fmpz(fmpz_poly_t *res, const fmpz_poly_t *a, const u64 *c) {
    check_ok(fmpz_poly_scalar_divexact_fmpz(&g_pctx, res, a, *c), "fmpz_poly_scalar_divexact_fmpz");
}
void compat_fmpz_poly_mul(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { check_ok(fmpz_poly_mul(&g_pctx, res, a, b), "fmpz_poly_mul"); }
void compat_fmpz_poly_pow(fmpz_poly_t *res, const fmpz_poly_t *a, ulong e) {
    fmpz_poly_t base = {0}, acc = {0};
    check_ok(fmpz_poly_set(&g_arena, &base, a), "set");
    check_ok(fmpz_poly_one(&g_arena, &acc), "one");
    while (e > 0) {
        if (e & 1ULL) check_ok(fmpz_poly_mul(&g_pctx, &acc, &acc, &base), "mul");
        e >>= 1;
        if (e > 0) check_ok(fmpz_poly_mul(&g_pctx, &base, &base, &base), "sqr");
    }
    check_ok(fmpz_poly_set(&g_arena, res, &acc), "set");
}
void compat_fmpz_poly_fit_length(fmpz_poly_t *p, slong len) {
    if (len > 0) check_ok(fmpz_poly_fit_length(&g_arena, p, (u64)len), "fit");
}
void compat__fmpz_poly_set_length(fmpz_poly_t *p, slong len) { p->length = (u64)len; }
void compat_fmpz_poly_div(fmpz_poly_t *q, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    check_ok(fmpz_poly_divexact(&g_pctx, q, a, b), "fmpz_poly_divexact");
}
void compat_fmpz_poly_print(const fmpz_poly_t *p);
void compat_fmpz_poly_print_pretty(const fmpz_poly_t *p, const char *x) { (void)x; compat_fmpz_poly_print(p); }
void compat_fmpz_poly_sqr(fmpz_poly_t *res, const fmpz_poly_t *a) { check_ok(fmpz_poly_mul(&g_pctx, res, a, a), "fmpz_poly_sqr"); }
void compat_fmpz_poly_content(u64 *res, const fmpz_poly_t *p) {
    u64 h = fmpz_poly_content(&g_pool, p); check_ok(h != BI_OOM, "fmpz_poly_content"); *res = h;
}
void compat_fmpz_poly_primitive_part(fmpz_poly_t *res, const fmpz_poly_t *p) {
    check_ok(fmpz_poly_primitive_part(&g_pctx, res, p), "fmpz_poly_primitive_part");
}
void compat_fmpz_poly_derivative(fmpz_poly_t *res, const fmpz_poly_t *p) {
    check_ok(fmpz_poly_derivative(&g_pctx, res, p), "fmpz_poly_derivative");
}
void compat_fmpz_poly_divexact(fmpz_poly_t *q, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    check_ok(fmpz_poly_divexact(&g_pctx, q, a, b), "fmpz_poly_divexact");
}
void compat_fmpz_poly_gcd(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    check_ok(fmpz_poly_gcd(&g_pctx, res, a, b), "fmpz_poly_gcd");
}
void compat_fmpz_poly_inflate(fmpz_poly_t *res, const fmpz_poly_t *a, ulong n) {
    check_ok(fmpz_poly_inflate(&g_arena, res, a, n), "fmpz_poly_inflate");
}
void compat_fmpz_poly_cyclotomic(fmpz_poly_t *res, ulong n) {
    check_ok(fmpz_poly_cyclotomic(&g_pctx, res, n), "fmpz_poly_cyclotomic");
}
void compat_fmpz_poly_evaluate_fmpq(BigRat *res, const fmpz_poly_t *p, const BigRat *x) {
    check_ok(fmpz_poly_evaluate_fmpq(&g_pool, res, p, x), "fmpz_poly_evaluate_fmpq");
}
void compat_fmpz_poly_resultant(u64 *res, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    u64 h = fmpz_poly_resultant(&g_pctx, a, b); check_ok(h != BI_OOM, "fmpz_poly_resultant"); *res = h;
}
void compat_fmpz_poly_randtest(fmpz_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) { fmpz_poly_zero(f); return; }
    slong l = (slong)compat_n_randint(state, (ulong)len + 1);
    if (l == 0) { fmpz_poly_zero(f); return; }
    check_ok(fmpz_poly_fit_length(&g_arena, f, (u64)l), "fit");
    for (slong i = 0; i < l; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
    f->length = (u64)l;
    fmpz_poly_normalise(f);
}
void compat_fmpz_poly_randtest_not_zero(fmpz_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) len = 1;
    compat_fmpz_poly_randtest(f, state, len, bits);
    if (f->length == 0) {
        u64 c; compat_fmpz_randtest_not_zero(&c, state, bits > 0 ? bits : 4);
        check_ok(fmpz_poly_fit_length(&g_arena, f, 1), "fit");
        f->coeffs[0] = c; f->length = 1;
    }
}
void compat_fmpz_poly_randtest_irreducible(fmpz_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    /* Generate a squarefree primitive polynomial of degree in [1, len-1].
     * (Eisenstein or random squarefree; enough for root-isolation tests.) */
    if (len < 2) len = 2;
    slong deg = 1 + (slong)compat_n_randint(state, (ulong)(len - 1));
    if (deg > 8) deg = 1 + (slong)compat_n_randint(state, 8);
    for (int tries = 0; tries < 32; tries++) {
        check_ok(fmpz_poly_fit_length(&g_arena, f, (u64)deg + 1), "fit");
        for (slong i = 0; i < deg; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
        compat_fmpz_randtest_not_zero(&f->coeffs[deg], state, bits > 0 ? bits : 4);
        if (bi_is_neg(&g_pool, f->coeffs[deg])) {
            u64 neg = bi_neg(&g_pool, f->coeffs[deg]); check_ok(neg != BI_OOM, "bi_neg");
            f->coeffs[deg] = neg;
        }
        f->length = (u64)deg + 1;
        fmpz_poly_normalise(f);
        fmpz_poly_t prim = {0}, dp = {0}, g = {0};
        check_ok(fmpz_poly_primitive_part(&g_pctx, &prim, f), "prim");
        check_ok(fmpz_poly_derivative(&g_pctx, &dp, &prim), "deriv");
        check_ok(fmpz_poly_gcd(&g_pctx, &g, &prim, &dp), "gcd");
        if (g.length == 1 && prim.length == (u64)deg + 1) {
            check_ok(fmpz_poly_set(&g_arena, f, &prim), "set");
            return;
        }
    }
    /* Fallback: x^deg - 2 (Eisenstein at p=2, guaranteed irreducible) */
    check_ok(fmpz_poly_fit_length(&g_arena, f, (u64)deg + 1), "fit");
    for (slong i = 0; i <= deg; i++) f->coeffs[i] = BI_ZERO;
    compat_fmpz_set_si(&f->coeffs[0], -2);
    f->coeffs[deg] = BI_ONE;
    f->length = (u64)deg + 1;
}
void compat_fmpz_poly_print(const fmpz_poly_t *p) {
    fprintf(stderr, "[");
    for (u64 i = 0; i < p->length; i++) {
        if (i) fprintf(stderr, ", ");
        compat_fmpz_print(&p->coeffs[i]);
    }
    fprintf(stderr, "]");
}
void compat_arb_fmpz_poly_evaluate_acb(acb_t *res, const fmpz_poly_t *poly, const acb_t *x, slong prec) {
    check_ok(qqbar_eval_poly_acb(&g_actx, res, poly, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_eval_poly_acb");
}

/* ---- fmpq_poly ---- */
void compat_fmpq_poly_init(fmpq_poly_t *p) { g_live_objs++; p->coeffs = NULL; p->den = BI_ONE; p->length = 0; p->alloc = 0; }
void compat_fmpq_poly_clear(fmpq_poly_t *p) { p->coeffs = NULL; p->den = BI_ONE; p->length = 0; p->alloc = 0; g_live_objs--; compat_maybe_reset(); }
void compat_fmpq_poly_zero(fmpq_poly_t *p) { fmpq_poly_zero(p); }
void compat_fmpq_poly_one(fmpq_poly_t *p) { check_ok(fmpq_poly_one(&g_arena, p), "fmpq_poly_one"); }
void compat_fmpq_poly_set(fmpq_poly_t *res, const fmpq_poly_t *a) { check_ok(fmpq_poly_set(&g_arena, res, a), "fmpq_poly_set"); }
void compat_fmpq_poly_set_si(fmpq_poly_t *p, slong v) {
    if (v == 0) { fmpq_poly_zero(p); return; }
    check_ok(fmpq_poly_fit_length(&g_arena, p, 1), "fit");
    compat_fmpz_set_si(&p->coeffs[0], v); p->den = BI_ONE; p->length = 1;
}
void compat_fmpq_poly_set_fmpz_poly(fmpq_poly_t *res, const fmpz_poly_t *a) {
    if (a->length == 0) { fmpq_poly_zero(res); return; }
    check_ok(fmpq_poly_fit_length(&g_arena, res, a->length), "fit");
    for (u64 i = 0; i < a->length; i++) res->coeffs[i] = a->coeffs[i];
    res->den = BI_ONE; res->length = a->length;
}
slong compat_fmpq_poly_length(const fmpq_poly_t *p) { return (slong)p->length; }
slong compat_fmpq_poly_degree(const fmpq_poly_t *p) { return (slong)p->length - 1; }
int compat_fmpq_poly_is_zero(const fmpq_poly_t *p) { return (int)fmpq_poly_is_zero(p); }
int compat_fmpq_poly_is_one(const fmpq_poly_t *p) { return p->length == 1 && p->coeffs[0] == BI_ONE && p->den == BI_ONE; }
int compat_fmpq_poly_equal(const fmpq_poly_t *a, const fmpq_poly_t *b) { return (int)fmpq_poly_equal(&g_pool, a, b); }
int compat_fmpq_poly_is_canonical(const fmpq_poly_t *p) {
    if (p->length == 0) return p->den == BI_ONE;
    if (p->coeffs[p->length - 1] == BI_ZERO) return 0;
    if (p->den == BI_ZERO || bi_is_neg(&g_pool, p->den)) return 0;
    fmpz_poly_t zp = {p->coeffs, p->length, p->alloc};
    u64 c = fmpz_poly_content(&g_pool, &zp);
    u64 g = bi_gcd(&g_pool, c, p->den);
    return g == BI_ONE;
}
void compat_fmpq_poly_canonicalise(fmpq_poly_t *p) { check_ok(fmpq_poly_canonicalise(&g_pool, p), "fmpq_poly_canonicalise"); }
void compat_fmpq_poly_neg(fmpq_poly_t *res, const fmpq_poly_t *a) { check_ok(fmpq_poly_neg(&g_pctx, res, a), "fmpq_poly_neg"); }
void compat_fmpq_poly_make_monic(fmpq_poly_t *res, const fmpq_poly_t *a) { check_ok(fmpq_poly_make_monic(&g_pctx, res, a), "fmpq_poly_make_monic"); }
void compat_fmpq_poly_add(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_add(&g_pctx, res, a, b), "fmpq_poly_add"); }
void compat_fmpq_poly_sub(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_sub(&g_pctx, res, a, b), "fmpq_poly_sub"); }
void compat_fmpq_poly_mul(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_mul(&g_pctx, res, a, b), "fmpq_poly_mul"); }
void compat_fmpq_poly_divrem(fmpq_poly_t *q, fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_divrem(&g_pctx, q, r, a, b), "fmpq_poly_divrem"); }
void compat_fmpq_poly_div(fmpq_poly_t *q, const fmpq_poly_t *a, const fmpq_poly_t *b) {
    fmpq_poly_t r = {0}; check_ok(fmpq_poly_divrem(&g_pctx, q, &r, a, b), "fmpq_poly_divrem");
}
void compat_fmpq_poly_rem(fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_rem(&g_pctx, r, a, b), "fmpq_poly_rem"); }
void compat_fmpq_poly_gcd(fmpq_poly_t *g, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_gcd(&g_pctx, g, a, b), "fmpq_poly_gcd"); }
void compat_fmpq_poly_xgcd(fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t, const fmpq_poly_t *a, const fmpq_poly_t *b) {
    check_ok(fmpq_poly_xgcd(&g_pctx, g, s, t, a, b), "fmpq_poly_xgcd");
}
void compat_fmpq_poly_invmod(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { check_ok(fmpq_poly_invmod(&g_pctx, res, a, b), "fmpq_poly_invmod"); }
void compat_fmpq_poly_randtest(fmpq_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) { fmpq_poly_zero(f); return; }
    slong l = (slong)compat_n_randint(state, (ulong)len + 1);
    if (l == 0) { fmpq_poly_zero(f); return; }
    check_ok(fmpq_poly_fit_length(&g_arena, f, (u64)l), "fit");
    for (slong i = 0; i < l; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
    compat_fmpz_randtest_unsigned(&f->den, state, bits);
    if (f->den == BI_ZERO) f->den = BI_ONE;
    f->length = (u64)l;
    check_ok(fmpq_poly_canonicalise(&g_pool, f), "fmpq_poly_canonicalise");
}
void compat_fmpq_poly_randtest_not_zero(fmpq_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) len = 1;
    compat_fmpq_poly_randtest(f, state, len, bits);
    if (f->length == 0) {
        check_ok(fmpq_poly_fit_length(&g_arena, f, 1), "fit");
        compat_fmpz_randtest_not_zero(&f->coeffs[0], state, bits > 0 ? bits : 4);
        f->den = BI_ONE; f->length = 1;
    }
}
void compat_fmpq_poly_print(const fmpq_poly_t *p) {
    fprintf(stderr, "(");
    for (u64 i = 0; i < p->length; i++) { if (i) fprintf(stderr, ", "); compat_fmpz_print(&p->coeffs[i]); }
    fprintf(stderr, ")/"); compat_fmpz_print(&p->den);
}
void compat_fmpq_poly_print_pretty(const fmpq_poly_t *p, const char *var) { (void)var; compat_fmpq_poly_print(p); }
void compat_fmpq_poly_debug(const fmpq_poly_t *p) { compat_fmpq_poly_print(p); fprintf(stderr, "\n"); }
int compat_fmpq_poly_is_monic(const fmpq_poly_t *p) {
    if (p->length == 0) return 0;
    return bi_cmp(&g_pool, p->coeffs[p->length - 1], p->den) == 0;
}
void compat_fmpq_poly_shift_left(fmpq_poly_t *res, const fmpq_poly_t *poly, slong n) {
    if (poly->length == 0 || n < 0) { fmpq_poly_zero(res); return; }
    fmpq_poly_t tmp = {0};
    check_ok(fmpq_poly_fit_length(&g_arena, &tmp, poly->length + (u64)n), "fit");
    for (slong i = 0; i < n; i++) tmp.coeffs[i] = BI_ZERO;
    for (u64 i = 0; i < poly->length; i++) tmp.coeffs[(u64)n + i] = poly->coeffs[i];
    tmp.den = poly->den; tmp.length = poly->length + (u64)n;
    check_ok(fmpq_poly_set(&g_arena, res, &tmp), "set");
}
void compat_fmpq_poly_add_si(fmpq_poly_t *res, const fmpq_poly_t *poly, slong c) {
    fmpq_poly_t cp = {0}; compat_fmpq_poly_set_si(&cp, c);
    compat_fmpq_poly_add(res, poly, &cp);
}
void compat_fmpq_poly_sub_si(fmpq_poly_t *res, const fmpq_poly_t *poly, slong c) {
    fmpq_poly_t cp = {0}; compat_fmpq_poly_set_si(&cp, c);
    compat_fmpq_poly_sub(res, poly, &cp);
}

/* ---- fmpq_mat ---- */
void compat_fmpq_mat_init(fmpq_mat_t *mat, slong rows, slong cols) {
    g_live_objs++;
    mat->r = (u64)rows; mat->c = (u64)cols;
    u64 n = mat->r * mat->c;
    if (n > 0) {
        mat->entries = (BigRat *)calloc((size_t)n, sizeof(BigRat));
        if (!mat->entries) abort();
        fmpq_mat_zero(mat);
    } else {
        mat->entries = NULL;
    }
}
void compat_fmpq_mat_clear(fmpq_mat_t *mat) {
    free(mat->entries); mat->entries = NULL; mat->r = 0; mat->c = 0;
    g_live_objs--; compat_maybe_reset();
}
void compat_fmpq_mat_zero(fmpq_mat_t *mat) { fmpq_mat_zero(mat); }
void compat_fmpq_mat_one(fmpq_mat_t *mat) { fmpq_mat_one(mat); }
void compat_fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat) { check_ok(fmpq_mat_set(res, mat), "fmpq_mat_set"); }
int compat_fmpq_mat_equal(const fmpq_mat_t *a, const fmpq_mat_t *b) { return (int)fmpq_mat_equal(&g_pool, a, b); }
int compat_fmpq_mat_is_zero(const fmpq_mat_t *mat) {
    for (u64 i = 0; i < mat->r * mat->c; i++) if (mat->entries[i].num != BI_ZERO) return 0;
    return 1;
}
int compat_fmpq_mat_is_one(const fmpq_mat_t *mat) {
    for (u64 i = 0; i < mat->r; i++)
        for (u64 j = 0; j < mat->c; j++) {
            BigRat e = mat->entries[i * mat->c + j];
            if (i == j) { if (e.num != BI_ONE || e.den != BI_ONE) return 0; }
            else { if (e.num != BI_ZERO) return 0; }
        }
    return 1;
}
void compat_fmpq_mat_hilbert_matrix(fmpq_mat_t *mat) { check_ok(fmpq_mat_hilbert(&g_pool, mat), "fmpq_mat_hilbert"); }
void compat_fmpq_mat_mul(fmpq_mat_t *res, const fmpq_mat_t *a, const fmpq_mat_t *b) {
    if (res == a || res == b) {
        fmpq_mat_t tmp;
        tmp.r = a->r; tmp.c = b->c;
        u64 n = tmp.r * tmp.c;
        tmp.entries = n ? (BigRat *)calloc((size_t)n, sizeof(BigRat)) : NULL;
        check_ok(fmpq_mat_mul(&g_pctx, &tmp, a, b), "fmpq_mat_mul");
        check_ok(fmpq_mat_set(res, &tmp), "fmpq_mat_set");
        free(tmp.entries);
    } else {
        check_ok(fmpq_mat_mul(&g_pctx, res, a, b), "fmpq_mat_mul");
    }
}
void compat_fmpq_mat_add(fmpq_mat_t *res, const fmpq_mat_t *a, const fmpq_mat_t *b) {
    for (u64 i = 0; i < a->r * a->c; i++) compat_fmpq_add(&res->entries[i], &a->entries[i], &b->entries[i]);
}
void compat_fmpq_mat_sub(fmpq_mat_t *res, const fmpq_mat_t *a, const fmpq_mat_t *b) {
    for (u64 i = 0; i < a->r * a->c; i++) compat_fmpq_sub(&res->entries[i], &a->entries[i], &b->entries[i]);
}
void compat_fmpq_mat_neg(fmpq_mat_t *res, const fmpq_mat_t *a) {
    for (u64 i = 0; i < a->r * a->c; i++) compat_fmpq_neg(&res->entries[i], &a->entries[i]);
}
void compat_fmpq_mat_trace(BigRat *res, const fmpq_mat_t *mat) { check_ok(fmpq_mat_trace(&g_pctx, res, mat), "fmpq_mat_trace"); }
void compat_fmpq_mat_det(BigRat *det, const fmpq_mat_t *mat) { check_ok(fmpq_mat_det(&g_pctx, det, mat), "fmpq_mat_det"); }
void compat_fmpq_mat_charpoly(fmpq_poly_t *cp, const fmpq_mat_t *mat) { check_ok(fmpq_mat_charpoly(&g_pctx, cp, mat), "fmpq_mat_charpoly"); }
void compat_fmpq_mat_randtest(fmpq_mat_t *mat, compat_rand_s *state, slong bits) {
    for (u64 i = 0; i < mat->r * mat->c; i++) compat_fmpq_randtest(&mat->entries[i], state, bits);
}
void compat_fmpq_mat_randbits(fmpq_mat_t *mat, compat_rand_s *state, slong bits) {
    compat_fmpq_mat_randtest(mat, state, bits);
}
void compat_fmpq_mat_print(const fmpq_mat_t *mat) {
    fprintf(stderr, "mat(%llu x %llu)\n", (unsigned long long)mat->r, (unsigned long long)mat->c);
}

/* ---- fmpz_mpoly ---- */
typedef struct { slong nvars; int ord; } compat_mpoly_ctx_s;
void compat_fmpz_mpoly_ctx_init(compat_mpoly_ctx_s *ctx, slong nvars, int ord) {
    ctx->nvars = nvars; ctx->ord = ord;
}
void compat_fmpz_mpoly_ctx_init_rand(compat_mpoly_ctx_s *ctx, compat_rand_s *state, slong max_nvars) {
    ctx->nvars = (slong)compat_n_randint(state, (ulong)(max_nvars > 0 ? max_nvars : 1)) + 1;
    if (ctx->nvars > 8) ctx->nvars = 8;
    ctx->ord = 0; /* ORD_LEX matches our verified C0 FmpzMpoly */
}
void compat_fmpz_mpoly_ctx_clear(compat_mpoly_ctx_s *ctx) { (void)ctx; }
void compat_fmpz_mpoly_init(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) {
    g_live_objs++; p->coeffs = NULL; p->exps = NULL; p->length = 0; p->alloc = 0; p->nvars = (u64)ctx->nvars;
}
void compat_fmpz_mpoly_clear(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; p->coeffs = NULL; p->exps = NULL; p->length = 0; p->alloc = 0;
    g_live_objs--; compat_maybe_reset();
}
void compat_fmpz_mpoly_zero(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; fmpz_mpoly_zero(p); }
void compat_fmpz_mpoly_one(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; check_ok(fmpz_mpoly_one(&g_arena, p), "fmpz_mpoly_one"); }
void compat_fmpz_mpoly_set(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_set(&g_arena, res, a), "fmpz_mpoly_set");
}
void compat_fmpz_mpoly_set_si(fmpz_mpoly_t *p, slong v, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_set_si(&g_pctx, p, v), "fmpz_mpoly_set_si");
}
int compat_fmpz_mpoly_is_zero(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; return (int)fmpz_mpoly_is_zero(p); }
int compat_fmpz_mpoly_is_one(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; return (int)fmpz_mpoly_is_one(&g_pool, p); }
int compat_fmpz_mpoly_equal(const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; return (int)fmpz_mpoly_equal(&g_pool, a, b);
}
void compat_fmpz_mpoly_assert_canonical(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)p; (void)ctx; }
void compat_fmpz_mpoly_neg(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_neg(&g_pctx, res, a), "fmpz_mpoly_neg");
}
void compat_fmpz_mpoly_add(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_add(&g_pctx, res, a, b), "fmpz_mpoly_add");
}
void compat_fmpz_mpoly_sub(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_sub(&g_pctx, res, a, b), "fmpz_mpoly_sub");
}
void compat_fmpz_mpoly_mul(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_mul(&g_pctx, res, a, b), "fmpz_mpoly_mul");
}
int compat_fmpz_mpoly_divides(fmpz_mpoly_t *q, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx;
    fmpz_mpoly_t tmp = {0}; tmp.nvars = a->nvars;
    if (!fmpz_mpoly_divexact(&g_pctx, &tmp, a, b)) return 0;
    fmpz_mpoly_t prod = {0}; prod.nvars = a->nvars;
    check_ok(fmpz_mpoly_mul(&g_pctx, &prod, &tmp, b), "fmpz_mpoly_mul");
    if (!fmpz_mpoly_equal(&g_pool, &prod, a)) return 0;
    check_ok(fmpz_mpoly_set(&g_arena, q, &tmp), "fmpz_mpoly_set");
    return 1;
}
void compat_fmpz_mpoly_divexact(fmpz_mpoly_t *q, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; check_ok(fmpz_mpoly_divexact(&g_pctx, q, a, b), "fmpz_mpoly_divexact");
}
void compat_fmpz_mpoly_randtest_bound(fmpz_mpoly_t *p, compat_rand_s *state, slong len,
                                      ulong coeff_bits, ulong exp_bound, const compat_mpoly_ctx_s *ctx) {
    fmpz_mpoly_zero(p);
    p->nvars = (u64)ctx->nvars;
    if (len <= 0 || ctx->nvars <= 0) return;
    slong l = (slong)compat_n_randint(state, (ulong)len + 1);
    ulong eb = exp_bound > 0 ? exp_bound : 1;
    if (eb > 16) eb = 16;
    u32 exp[64];
    for (slong i = 0; i < l; i++) {
        u64 c; compat_fmpz_randtest(&c, state, (slong)coeff_bits);
        if (c == BI_ZERO) continue;
        for (slong v = 0; v < ctx->nvars && v < 64; v++)
            exp[v] = (u32)compat_n_randint(state, eb);
        check_ok(fmpz_mpoly_push_term(&g_arena, p, c, exp), "fmpz_mpoly_push_term");
    }
    check_ok(fmpz_mpoly_sort_combine(&g_pctx, p), "fmpz_mpoly_sort_combine");
}
void compat_fmpz_mpoly_randtest_bits(fmpz_mpoly_t *p, compat_rand_s *state, slong len,
                                     ulong coeff_bits, ulong exp_bits, const compat_mpoly_ctx_s *ctx) {
    ulong eb = (exp_bits >= 4) ? 16 : (1ULL << exp_bits);
    compat_fmpz_mpoly_randtest_bound(p, state, len, coeff_bits, eb, ctx);
}
void compat_fmpz_mpoly_print_pretty(const fmpz_mpoly_t *p, const char **x, const compat_mpoly_ctx_s *ctx) {
    (void)x; (void)ctx;
    fprintf(stderr, "<mpoly len=%llu nvars=%llu>", (unsigned long long)p->length, (unsigned long long)p->nvars);
}

/* ---- qqbar ---- */
void compat_qqbar_init(qqbar_t *x) { g_live_objs++; qqbar_init(x); }
void compat_qqbar_clear(qqbar_t *x) { (void)x; g_live_objs--; compat_maybe_reset(); }
qqbar_t *compat__qqbar_vec_init(slong len) {
    if (len <= 0) return NULL;
    qqbar_t *v = (qqbar_t *)calloc((size_t)len, sizeof(qqbar_t));
    if (!v) abort();
    for (slong i = 0; i < len; i++) compat_qqbar_init(&v[i]);
    return v;
}
void compat__qqbar_vec_clear(qqbar_t *vec, slong len) {
    if (!vec) return;
    for (slong i = 0; i < len; i++) compat_qqbar_clear(&vec[i]);
    free(vec);
}
void compat_qqbar_swap(qqbar_t *x, qqbar_t *y) { qqbar_t t = *x; *x = *y; *y = t; }
void compat_qqbar_zero(qqbar_t *res) { check_ok(qqbar_zero(&g_qctx, res), "qqbar_zero"); }
void compat_qqbar_one(qqbar_t *res) { check_ok(qqbar_one(&g_qctx, res), "qqbar_one"); }
void compat_qqbar_i(qqbar_t *res) { check_ok(qqbar_i(&g_qctx, res), "qqbar_i"); }
void compat_qqbar_set(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_set(&g_qctx, res, x), "qqbar_set"); }
void compat_qqbar_set_si(qqbar_t *res, slong v) { check_ok(qqbar_set_si(&g_qctx, res, v), "qqbar_set_si"); }
void compat_qqbar_set_ui(qqbar_t *res, ulong v) {
    u64 h = bi_from_mag1(&g_pool, 0, v); check_ok(h != BI_OOM, "bi_from_mag1");
    check_ok(qqbar_set_fmpz(&g_qctx, res, h), "qqbar_set_fmpz");
}
void compat_qqbar_set_fmpz(qqbar_t *res, const u64 *z) { check_ok(qqbar_set_fmpz(&g_qctx, res, *z), "qqbar_set_fmpz"); }
void compat_qqbar_set_fmpq(qqbar_t *res, const BigRat *q) { check_ok(qqbar_set_fmpq(&g_qctx, res, q), "qqbar_set_fmpq"); }
void compat_qqbar_set_d(qqbar_t *res, double x) {
    if (x == 0.0) { check_ok(qqbar_zero(&g_qctx, res), "zero"); return; }
    int e = 0;
    double m = frexp(x, &e);
    slong man = (slong)llround(ldexp(m, 53));
    slong exp = (slong)e - 53;
    arf_t a; u64 mh; compat_fmpz_set_si(&mh, man);
    check_ok(arf_set_fmpz_2exp(&g_pool, &a, mh, exp), "arf_set_fmpz_2exp");
    BigRat q; compat_arf_get_fmpq(&q, &a);
    check_ok(qqbar_set_fmpq(&g_qctx, res, &q), "qqbar_set_fmpq");
}
void compat_qqbar_set_re_im(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ii, iy; qqbar_init(&ii); qqbar_init(&iy);
    check_ok(qqbar_i(&g_qctx, &ii), "qqbar_i");
    check_ok(qqbar_mul(&g_qctx, &iy, &ii, y), "qqbar_mul");
    check_ok(qqbar_add(&g_qctx, res, x, &iy), "qqbar_add");
}
slong compat_qqbar_degree(const qqbar_t *x) { return (slong)qqbar_degree(x); }
int compat_qqbar_is_rational(const qqbar_t *x) { return (int)qqbar_is_rational(x); }
int compat_qqbar_is_zero(const qqbar_t *x) { return (int)qqbar_is_zero(x); }
int compat_qqbar_is_one(const qqbar_t *x) { return (int)qqbar_is_one(x); }
int compat_qqbar_is_neg_one(const qqbar_t *x) {
    qqbar_t m1; qqbar_init(&m1); check_ok(qqbar_set_si(&g_qctx, &m1, -1), "set_si");
    return (int)qqbar_equal(&g_qctx, x, &m1);
}
int compat_qqbar_is_i(const qqbar_t *x) {
    qqbar_t ii; qqbar_init(&ii); check_ok(qqbar_i(&g_qctx, &ii), "qqbar_i");
    return (int)qqbar_equal(&g_qctx, x, &ii);
}
int compat_qqbar_is_real(const qqbar_t *x) { return (int)qqbar_is_real(&g_qctx, x); }
void compat_qqbar_get_fmpq(BigRat *res, const qqbar_t *x) { check_ok(qqbar_get_fmpq(&g_qctx, res, x), "qqbar_get_fmpq"); }
void compat_qqbar_get_acb(acb_t *res, const qqbar_t *x, slong prec) {
    check_ok(qqbar_get_acb(&g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_acb");
}
void compat_qqbar_get_arb(arb_t *res, const qqbar_t *x, slong prec) {
    check_ok(qqbar_get_arb_re(&g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_re");
}
void compat_qqbar_get_arb_re(arb_t *res, const qqbar_t *x, slong prec) {
    check_ok(qqbar_get_arb_re(&g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_re");
}
void compat_qqbar_get_arb_im(arb_t *res, const qqbar_t *x, slong prec) {
    check_ok(qqbar_get_arb_im(&g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_im");
}
int compat_qqbar_equal(const qqbar_t *x, const qqbar_t *y) { return (int)qqbar_equal(&g_qctx, x, y); }
int compat_qqbar_cmp_re(const qqbar_t *x, const qqbar_t *y) { i64 c = qqbar_cmp_re(&g_qctx, x, y); return (c > 0) - (c < 0); }
int compat_qqbar_cmp_im(const qqbar_t *x, const qqbar_t *y) { i64 c = qqbar_cmp_im(&g_qctx, x, y); return (c > 0) - (c < 0); }
int compat_qqbar_cmpabs(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ax, ay; qqbar_init(&ax); qqbar_init(&ay);
    check_ok(qqbar_abs2(&g_qctx, &ax, x), "qqbar_abs2");
    check_ok(qqbar_abs2(&g_qctx, &ay, y), "qqbar_abs2");
    return compat_qqbar_cmp_re(&ax, &ay);
}
void compat_qqbar_re(qqbar_t *res, const qqbar_t *x);
void compat_qqbar_im(qqbar_t *res, const qqbar_t *x);

int compat_qqbar_cmpabs_re(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t rx, ry, ax, ay; qqbar_init(&rx); qqbar_init(&ry); qqbar_init(&ax); qqbar_init(&ay);
    compat_qqbar_re(&rx, x); compat_qqbar_re(&ry, y);
    check_ok(qqbar_abs(&g_qctx, &ax, &rx), "qqbar_abs");
    check_ok(qqbar_abs(&g_qctx, &ay, &ry), "qqbar_abs");
    return compat_qqbar_cmp_re(&ax, &ay);
}
int compat_qqbar_cmpabs_im(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ix, iy, ax, ay; qqbar_init(&ix); qqbar_init(&iy); qqbar_init(&ax); qqbar_init(&ay);
    compat_qqbar_im(&ix, x); compat_qqbar_im(&iy, y);
    check_ok(qqbar_abs(&g_qctx, &ax, &ix), "qqbar_abs");
    check_ok(qqbar_abs(&g_qctx, &ay, &iy), "qqbar_abs");
    return compat_qqbar_cmp_re(&ax, &ay);
}
int compat_qqbar_cmp_root_order(const qqbar_t *x, const qqbar_t *y) {
    i64 c = qqbar_cmp_root_order(&g_qctx, x, y); return (c > 0) - (c < 0);
}
int compat_qqbar_sgn_re(const qqbar_t *x) {
    qqbar_t z; qqbar_init(&z); check_ok(qqbar_zero(&g_qctx, &z), "qqbar_zero");
    return compat_qqbar_cmp_re(x, &z);
}
int compat_qqbar_sgn_im(const qqbar_t *x) {
    qqbar_t z; qqbar_init(&z); check_ok(qqbar_zero(&g_qctx, &z), "qqbar_zero");
    return compat_qqbar_cmp_im(x, &z);
}
int compat_qqbar_csgn(const qqbar_t *x) {
    int sr = compat_qqbar_sgn_re(x);
    return sr != 0 ? sr : compat_qqbar_sgn_im(x);
}
void compat_qqbar_re(qqbar_t *res, const qqbar_t *x) {
    if (qqbar_is_real(&g_qctx, x)) { check_ok(qqbar_set(&g_qctx, res, x), "set"); return; }
    qqbar_t cx, s, two; qqbar_init(&cx); qqbar_init(&s); qqbar_init(&two);
    check_ok(qqbar_conj(&g_qctx, &cx, x), "conj");
    check_ok(qqbar_add(&g_qctx, &s, x, &cx), "add");
    check_ok(qqbar_set_si(&g_qctx, &two, 2), "set_si");
    check_ok(qqbar_div(&g_qctx, res, &s, &two), "div");
}
void compat_qqbar_im(qqbar_t *res, const qqbar_t *x) {
    if (qqbar_is_real(&g_qctx, x)) { check_ok(qqbar_zero(&g_qctx, res), "zero"); return; }
    qqbar_t cx, d, ii, two, denom;
    qqbar_init(&cx); qqbar_init(&d); qqbar_init(&ii); qqbar_init(&two); qqbar_init(&denom);
    check_ok(qqbar_conj(&g_qctx, &cx, x), "conj");
    check_ok(qqbar_sub(&g_qctx, &d, x, &cx), "sub");
    check_ok(qqbar_i(&g_qctx, &ii), "i");
    check_ok(qqbar_set_si(&g_qctx, &two, 2), "set_si");
    check_ok(qqbar_mul(&g_qctx, &denom, &two, &ii), "mul");
    check_ok(qqbar_div(&g_qctx, res, &d, &denom), "div");
}
void compat_qqbar_re_im(qqbar_t *res1, qqbar_t *res2, const qqbar_t *x) {
    qqbar_t tx; qqbar_init(&tx); check_ok(qqbar_set(&g_qctx, &tx, x), "set");
    compat_qqbar_re(res1, &tx);
    compat_qqbar_im(res2, &tx);
}
void compat_qqbar_neg(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_neg(&g_qctx, res, x), "qqbar_neg"); }
void compat_qqbar_conj(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_conj(&g_qctx, res, x), "qqbar_conj"); }
void compat_qqbar_inv(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_inv(&g_qctx, res, x), "qqbar_inv"); }
void compat_qqbar_sqrt(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_sqrt(&g_qctx, res, x), "qqbar_sqrt"); }
void compat_qqbar_sqrt_ui(qqbar_t *res, ulong n) { check_ok(qqbar_sqrt_ui(&g_qctx, res, n), "qqbar_sqrt_ui"); }
void compat_qqbar_sqr(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_mul(&g_qctx, res, x, x), "qqbar_sqr"); }
void compat_qqbar_abs(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_abs(&g_qctx, res, x), "qqbar_abs"); }
void compat_qqbar_abs2(qqbar_t *res, const qqbar_t *x) { check_ok(qqbar_abs2(&g_qctx, res, x), "qqbar_abs2"); }
void compat_qqbar_add(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { check_ok(qqbar_add(&g_qctx, res, x, y), "qqbar_add"); }
void compat_qqbar_add_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_si(&g_qctx, &ty, y), "set_si");
    check_ok(qqbar_add(&g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_add_fmpz(qqbar_t *res, const qqbar_t *x, const u64 *y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_fmpz(&g_qctx, &ty, *y), "set_fmpz");
    check_ok(qqbar_add(&g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_add_fmpq(qqbar_t *res, const qqbar_t *x, const BigRat *y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_fmpq(&g_qctx, &ty, y), "set_fmpq");
    check_ok(qqbar_add(&g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_sub(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { check_ok(qqbar_sub(&g_qctx, res, x, y), "qqbar_sub"); }
void compat_qqbar_sub_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_si(&g_qctx, &ty, y), "set_si");
    check_ok(qqbar_sub(&g_qctx, res, x, &ty), "qqbar_sub");
}
void compat_qqbar_mul(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { check_ok(qqbar_mul(&g_qctx, res, x, y), "qqbar_mul"); }
void compat_qqbar_mul_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_si(&g_qctx, &ty, y), "set_si");
    check_ok(qqbar_mul(&g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_fmpz(qqbar_t *res, const qqbar_t *x, const u64 *y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_fmpz(&g_qctx, &ty, *y), "set_fmpz");
    check_ok(qqbar_mul(&g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_fmpq(qqbar_t *res, const qqbar_t *x, const BigRat *y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_fmpq(&g_qctx, &ty, y), "set_fmpq");
    check_ok(qqbar_mul(&g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_2exp_si(qqbar_t *res, const qqbar_t *x, slong e) {
    qqbar_t two, p; qqbar_init(&two); qqbar_init(&p);
    check_ok(qqbar_set_si(&g_qctx, &two, 2), "set_si");
    if (e >= 0) {
        check_ok(qqbar_pow_ui(&g_qctx, &p, &two, (ulong)e), "pow_ui");
        check_ok(qqbar_mul(&g_qctx, res, x, &p), "mul");
    } else {
        check_ok(qqbar_pow_ui(&g_qctx, &p, &two, (ulong)(-e)), "pow_ui");
        check_ok(qqbar_div(&g_qctx, res, x, &p), "div");
    }
}
void compat_qqbar_div(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { check_ok(qqbar_div(&g_qctx, res, x, y), "qqbar_div"); }
void compat_qqbar_div_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); check_ok(qqbar_set_si(&g_qctx, &ty, y), "set_si");
    check_ok(qqbar_div(&g_qctx, res, x, &ty), "qqbar_div");
}
void compat_qqbar_pow_ui(qqbar_t *res, const qqbar_t *x, ulong e) { check_ok(qqbar_pow_ui(&g_qctx, res, x, e), "qqbar_pow_ui"); }
void compat_qqbar_pow_si(qqbar_t *res, const qqbar_t *x, slong e) {
    if (e >= 0) check_ok(qqbar_pow_ui(&g_qctx, res, x, (ulong)e), "qqbar_pow_ui");
    else {
        qqbar_t ix; qqbar_init(&ix);
        check_ok(qqbar_inv(&g_qctx, &ix, x), "qqbar_inv");
        check_ok(qqbar_pow_ui(&g_qctx, res, &ix, (ulong)(-e)), "qqbar_pow_ui");
    }
}
void compat_qqbar_root_of_unity(qqbar_t *res, slong p, ulong q) { check_ok(qqbar_root_of_unity(&g_qctx, res, p, q), "qqbar_root_of_unity"); }
void compat_qqbar_exp_pi_i(qqbar_t *res, slong p, ulong q) { check_ok(qqbar_root_of_unity(&g_qctx, res, p, 2 * q), "qqbar_exp_pi_i"); }

/* Helper: expand squarefree roots with multiplicities for upstream qqbar_roots_fmpz_poly */
static slong compat_roots_fmpz_poly_impl(qqbar_t *res, const fmpz_poly_t *poly, int real_only) {
    if (poly->length <= 1) return 0;
    /* Factor out squarefree parts iteratively: f = sf_1 * sf_2 * ... */
    fmpz_poly_t rem = {0};
    check_ok(fmpz_poly_primitive_part(&g_pctx, &rem, poly), "prim");
    slong total = 0;
    while (rem.length > 1) {
        fmpz_poly_t dp = {0}, g = {0}, sf = {0};
        check_ok(fmpz_poly_derivative(&g_pctx, &dp, &rem), "deriv");
        check_ok(fmpz_poly_gcd(&g_pctx, &g, &rem, &dp), "gcd");
        if (g.length > 1) check_ok(fmpz_poly_divexact(&g_pctx, &sf, &rem, &g), "divexact");
        else check_ok(fmpz_poly_set(&g_arena, &sf, &rem), "set");
        fmpq_poly_t qsf = {0};
        compat_fmpq_poly_set_fmpz_poly(&qsf, &sf);
        ulong cnt = 0;
        if (real_only) {
            QqbarIsoInterval ivs[64];
            cnt = qqbar_roots_fmpq_poly_real_cert(&g_qctx, res + total, ivs, &qsf);
        } else {
            cnt = qqbar_roots_fmpq_poly(&g_qctx, res + total, &qsf);
        }
        if (cnt == QQBAR_ERR_COUNT) {
            fprintf(stderr, "qqbar_roots_fmpq_poly failed on sf poly (deg=%llu): ",
                    (unsigned long long)(sf.length - 1));
            compat_fmpz_poly_print(&sf);
            fprintf(stderr, "\n");
        }
        check_ok(cnt != QQBAR_ERR_COUNT, real_only ? "qqbar_roots_fmpq_poly_real_cert" : "qqbar_roots_fmpq_poly");
        total += (slong)cnt;
        if (g.length <= 1) break;
        check_ok(fmpz_poly_set(&g_arena, &rem, &g), "set");
    }
    /* Sort into upstream root order (real descending, then complex by re desc, |im| asc, im desc) */
    for (slong i = 1; i < total; i++) {
        qqbar_t key = res[i];
        slong j = i - 1;
        while (j >= 0 && qqbar_cmp_root_order(&g_qctx, &res[j], &key) > 0) {
            res[j + 1] = res[j];
            j--;
        }
        res[j + 1] = key;
    }
    return total;
}

void compat_qqbar_roots_fmpz_poly(qqbar_t *res, const fmpz_poly_t *poly, int flags) {
    (void)flags;
    (void)compat_roots_fmpz_poly_impl(res, poly, 0);
}
slong compat_qqbar_real_roots_fmpz_poly(qqbar_t *res, const fmpz_poly_t *poly, int flags) {
    (void)flags;
    return compat_roots_fmpz_poly_impl(res, poly, 1);
}
void compat_qqbar_roots_fmpq_poly(qqbar_t *res, const fmpq_poly_t *poly, int flags) {
    (void)flags;
    fmpz_poly_t zp = {poly->coeffs, poly->length, poly->alloc};
    (void)compat_roots_fmpz_poly_impl(res, &zp, 0);
}

static void compat_qqbar_randtest_impl(qqbar_t *res, compat_rand_s *state, slong deg, slong bits, int mode) {
    /* mode: 0=any, 1=real, 2=nonreal */
    if (deg <= 1 && mode != 2) {
        BigRat q; compat_fmpq_randtest(&q, state, bits > 0 ? bits : 4);
        check_ok(qqbar_set_fmpq(&g_qctx, res, &q), "qqbar_set_fmpq");
        return;
    }
    slong maxd = deg;
    if (maxd > 6) maxd = 6; /* Keep composed-op product degrees tractable for fast randtest */
    if (mode == 2 && maxd < 2) maxd = 2;
    slong d = (mode == 2) ? (2 + (slong)compat_n_randint(state, (ulong)(maxd - 1)))
                          : (1 + (slong)compat_n_randint(state, (ulong)maxd));
    if (d == 1) {
        BigRat q; compat_fmpq_randtest(&q, state, bits > 0 ? bits : 4);
        check_ok(qqbar_set_fmpq(&g_qctx, res, &q), "qqbar_set_fmpq");
        return;
    }
    slong b = bits > 20 ? 20 : (bits < 2 ? 2 : bits);
    for (int tries = 0; tries < 16; tries++) {
        fmpz_poly_t p = {0};
        check_ok(fmpz_poly_fit_length(&g_arena, &p, (u64)d + 1), "fit");
        for (slong i = 0; i < d; i++) compat_fmpz_randtest(&p.coeffs[i], state, b);
        compat_fmpz_randtest_not_zero(&p.coeffs[d], state, b);
        p.length = (u64)d + 1;
        fmpz_poly_normalise(&p);
        if (p.length <= 1) continue;
        fmpq_poly_t qp = {0};
        compat_fmpq_poly_set_fmpz_poly(&qp, &p);
        qqbar_t roots[16];
        for (int k = 0; k < 16; k++) qqbar_init(&roots[k]);
        ulong cnt = qqbar_roots_fmpq_poly(&g_qctx, roots, &qp);
        if (cnt == QQBAR_ERR_COUNT || cnt == 0) continue;
        slong cands[16]; slong nc = 0;
        for (ulong k = 0; k < cnt; k++) {
            int is_r = (int)qqbar_is_real(&g_qctx, &roots[k]);
            if (mode == 0 || (mode == 1 && is_r) || (mode == 2 && !is_r)) cands[nc++] = (slong)k;
        }
        if (nc > 0) {
            slong pick = cands[compat_n_randint(state, (ulong)nc)];
            check_ok(qqbar_set(&g_qctx, res, &roots[pick]), "qqbar_set");
            return;
        }
    }
    if (mode == 2) check_ok(qqbar_i(&g_qctx, res), "qqbar_i");
    else check_ok(qqbar_sqrt_ui(&g_qctx, res, 2), "qqbar_sqrt_ui");
}
void compat_qqbar_randtest(qqbar_t *res, compat_rand_s *state, slong deg, slong bits) {
    compat_qqbar_randtest_impl(res, state, deg, bits, 0);
}
void compat_qqbar_randtest_real(qqbar_t *res, compat_rand_s *state, slong deg, slong bits) {
    compat_qqbar_randtest_impl(res, state, deg, bits, 1);
}
void compat_qqbar_randtest_nonreal(qqbar_t *res, compat_rand_s *state, slong deg, slong bits) {
    compat_qqbar_randtest_impl(res, state, deg, bits, 2);
}
void compat_qqbar_print(const qqbar_t *x) {
    fprintf(stderr, "qqbar(deg=%llu, poly=", (unsigned long long)qqbar_degree(x));
    compat_fmpz_poly_print(&x->poly);
    fprintf(stderr, ", enc="); compat_acb_print(&x->enclosure); fprintf(stderr, ")");
}
void compat_qqbar_printn(const qqbar_t *x, slong n) { (void)n; compat_qqbar_print(x); }
void compat_qqbar_printd(const qqbar_t *x, slong n) { (void)n; compat_qqbar_print(x); }

/* ---- Calcium ---- */
#ifndef FLINT_COMPAT_QQBAR_ONLY
#define COMPAT_CA_EXT_CAP   256ULL
#define COMPAT_CA_FIELD_CAP 256ULL
#define COMPAT_CA_ARG_CAP   256ULL

void compat_ca_ctx_init(ca_ctx_t *ctx) {
    g_live_ca_ctxs++;
    CaCtxBufs bufs;
    bufs.exts = (ca_ext_t *)calloc(COMPAT_CA_EXT_CAP, sizeof(ca_ext_t));
    bufs.ext_cap = COMPAT_CA_EXT_CAP;
    bufs.fields = (ca_field_t *)calloc(COMPAT_CA_FIELD_CAP, sizeof(ca_field_t));
    bufs.field_cap = COMPAT_CA_FIELD_CAP;
    bufs.ext_args = (ca_t *)calloc(COMPAT_CA_ARG_CAP, sizeof(ca_t));
    bufs.arg_cap = COMPAT_CA_ARG_CAP;
    if (!bufs.exts || !bufs.fields || !bufs.ext_args) abort();
    check_ok(ca_ctx_init(ctx, &g_pctx, &g_actx, &g_qctx, &bufs), "ca_ctx_init");
}
void compat_ca_ctx_clear(ca_ctx_t *ctx) {
    free(ctx->exts);     ctx->exts = NULL;
    free(ctx->fields);   ctx->fields = NULL;
    free(ctx->ext_args); ctx->ext_args = NULL;
    g_live_ca_ctxs--;
    compat_maybe_reset();
}
void compat_ca_ctx_set_option(ca_ctx_t *ctx, slong i, slong value) {
    ca_ctx_set_option(ctx, (ulong)i, (ulong)value);
}
void compat_ca_init(ca_t *x, ca_ctx_t *ctx) { (void)ctx; g_live_objs++; ca_init(x); }
void compat_ca_clear(ca_t *x, ca_ctx_t *ctx) { (void)x; (void)ctx; g_live_objs--; compat_maybe_reset(); }
void compat_ca_zero(ca_t *res, ca_ctx_t *ctx) { ca_zero(ctx, res); }
void compat_ca_one(ca_t *res, ca_ctx_t *ctx) { ca_one(ctx, res); }
void compat_ca_i(ca_t *res, ca_ctx_t *ctx) { check_ok(ca_i(ctx, res), "ca_i"); }
void compat_ca_pi(ca_t *res, ca_ctx_t *ctx) { check_ok(ca_pi(ctx, res), "ca_pi"); }
void compat_ca_set(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_set(ctx, res, x), "ca_set"); }
void compat_ca_set_si(ca_t *res, slong v, ca_ctx_t *ctx) { check_ok(ca_set_si(ctx, res, v), "ca_set_si"); }
void compat_ca_set_ui(ca_t *res, ulong v, ca_ctx_t *ctx) {
    u64 h = bi_from_mag1(&g_pool, 0, v); check_ok(h != BI_OOM, "bi_from_mag1");
    check_ok(ca_set_fmpz(ctx, res, h), "ca_set_fmpz");
}
void compat_ca_set_fmpz(ca_t *res, const u64 *z, ca_ctx_t *ctx) { check_ok(ca_set_fmpz(ctx, res, *z), "ca_set_fmpz"); }
void compat_ca_set_fmpq(ca_t *res, const BigRat *q, ca_ctx_t *ctx) { check_ok(ca_set_fmpq(ctx, res, q), "ca_set_fmpq"); }
void compat_ca_set_qqbar(ca_t *res, const qqbar_t *q, ca_ctx_t *ctx) { check_ok(ca_set_qqbar(ctx, res, q), "ca_set_qqbar"); }
int compat_ca_get_fmpq(BigRat *res, const ca_t *x, ca_ctx_t *ctx) { return (int)ca_get_fmpq(ctx, res, x); }
void compat_ca_get_acb(acb_t *res, const ca_t *x, slong prec, ca_ctx_t *ctx) {
    check_ok(ca_get_acb(ctx, res, x, (ulong)(prec > 1 ? prec : 2)), "ca_get_acb");
}
void compat_ca_neg(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_neg(ctx, res, x), "ca_neg"); }
void compat_ca_add(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { check_ok(ca_add(ctx, res, x, y), "ca_add"); }
void compat_ca_sub(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { check_ok(ca_sub(ctx, res, x, y), "ca_sub"); }
void compat_ca_mul(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { check_ok(ca_mul(ctx, res, x, y), "ca_mul"); }
void compat_ca_sqr(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_sqr(ctx, res, x), "ca_sqr"); }
void compat_ca_inv(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_inv(ctx, res, x), "ca_inv"); }
void compat_ca_div(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { check_ok(ca_div(ctx, res, x, y), "ca_div"); }
void compat_ca_add_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { check_ok(ca_add_si(ctx, res, x, v), "ca_add_si"); }
void compat_ca_sub_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { check_ok(ca_sub_si(ctx, res, x, v), "ca_sub_si"); }
void compat_ca_mul_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { check_ok(ca_mul_si(ctx, res, x, v), "ca_mul_si"); }
void compat_ca_div_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { check_ok(ca_div_si(ctx, res, x, v), "ca_div_si"); }
void compat_ca_pow_ui(ca_t *res, const ca_t *x, ulong e, ca_ctx_t *ctx) { check_ok(ca_pow_ui(ctx, res, x, e), "ca_pow_ui"); }
void compat_ca_pow_si(ca_t *res, const ca_t *x, slong e, ca_ctx_t *ctx) { check_ok(ca_pow_si(ctx, res, x, e), "ca_pow_si"); }
void compat_ca_conj(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_conj(ctx, res, x), "ca_conj"); }
void compat_ca_re(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_re(ctx, res, x), "ca_re"); }
void compat_ca_im(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_im(ctx, res, x), "ca_im"); }
void compat_ca_abs(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_abs(ctx, res, x), "ca_abs"); }
void compat_ca_abs2(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_abs2(ctx, res, x), "ca_abs2"); }
void compat_ca_sqrt(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_sqrt(ctx, res, x), "ca_sqrt"); }
void compat_ca_exp(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_exp(ctx, res, x), "ca_exp"); }
void compat_ca_log(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_log(ctx, res, x), "ca_log"); }
void compat_ca_sin(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_sin(ctx, res, x), "ca_sin"); }
void compat_ca_cos(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_cos(ctx, res, x), "ca_cos"); }
void compat_ca_atan(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_atan(ctx, res, x), "ca_atan"); }
void compat_ca_atanh(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { check_ok(ca_atanh(ctx, res, x), "ca_atanh"); }
truth_t compat_ca_check_is_zero(const ca_t *x, ca_ctx_t *ctx) { return ca_check_is_zero(ctx, x); }
truth_t compat_ca_check_is_one(const ca_t *x, ca_ctx_t *ctx) {
    ca_t one; ca_init(&one); ca_one(ctx, &one);
    return ca_check_equal(ctx, x, &one);
}
truth_t compat_ca_check_equal(const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { return ca_check_equal(ctx, x, y); }
void compat_ca_randtest_rational(ca_t *res, compat_rand_s *state, slong bits, ca_ctx_t *ctx) {
    BigRat q; compat_fmpq_randtest(&q, state, bits > 0 ? bits : 4);
    check_ok(ca_set_fmpq(ctx, res, &q), "ca_set_fmpq");
}
void compat_ca_randtest(ca_t *res, compat_rand_s *state, slong depth, slong bits, ca_ctx_t *ctx) {
    if (depth <= 0 || compat_n_randint(state, 3) == 0) {
        compat_ca_randtest_rational(res, state, bits > 10 ? 10 : bits, ctx);
        return;
    }
    ulong c = compat_n_randint(state, 5);
    if (c == 0) {
        check_ok(ca_i(ctx, res), "ca_i");
    } else if (c == 1) {
        slong v = 2 + (slong)compat_n_randint(state, 6);
        ca_t t; ca_init(&t); check_ok(ca_set_si(ctx, &t, v), "set_si");
        check_ok(ca_sqrt(ctx, res, &t), "ca_sqrt");
    } else if (c == 2) {
        check_ok(ca_pi(ctx, res), "ca_pi");
    } else {
        ca_t a, b; ca_init(&a); ca_init(&b);
        compat_ca_randtest(&a, state, depth - 1, bits, ctx);
        compat_ca_randtest(&b, state, depth - 1, bits, ctx);
        if (c == 3) check_ok(ca_add(ctx, res, &a, &b), "ca_add");
        else check_ok(ca_mul(ctx, res, &a, &b), "ca_mul");
    }
}
void compat_ca_print(const ca_t *x, ca_ctx_t *ctx) {
    (void)ctx;
    fprintf(stderr, "<ca field=%llu spec=%llu>", (unsigned long long)x->field_idx, (unsigned long long)x->special);
}

/* ca_poly */
void compat_ca_poly_init(ca_poly_t *p, ca_ctx_t *ctx) { (void)ctx; g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0; }
void compat_ca_poly_clear(ca_poly_t *p, ca_ctx_t *ctx) { (void)ctx; p->coeffs = NULL; p->length = 0; p->alloc = 0; g_live_objs--; compat_maybe_reset(); }
void compat_ca_poly_zero(ca_poly_t *p, ca_ctx_t *ctx) { ca_poly_zero(ctx, p); }
void compat_ca_poly_one(ca_poly_t *p, ca_ctx_t *ctx) { check_ok(ca_poly_one(ctx, p), "ca_poly_one"); }
void compat_ca_poly_set(ca_poly_t *res, const ca_poly_t *a, ca_ctx_t *ctx) { check_ok(ca_poly_set(ctx, res, a), "ca_poly_set"); }
void compat_ca_poly_add(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    ulong n = a->length > b->length ? a->length : b->length;
    ca_poly_t tmp = {0};
    check_ok(ca_poly_fit_length(ctx, &tmp, n), "fit");
    for (ulong i = 0; i < n; i++) {
        ca_t zero; ca_init(&zero); ca_zero(ctx, &zero);
        const ca_t *ai = i < a->length ? &a->coeffs[i] : &zero;
        const ca_t *bi = i < b->length ? &b->coeffs[i] : &zero;
        check_ok(ca_add(ctx, &tmp.coeffs[i], ai, bi), "ca_add");
    }
    tmp.length = n;
    ca_poly_normalise(ctx, &tmp);
    check_ok(ca_poly_set(ctx, res, &tmp), "ca_poly_set");
}
void compat_ca_poly_sub(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    ulong n = a->length > b->length ? a->length : b->length;
    ca_poly_t tmp = {0};
    check_ok(ca_poly_fit_length(ctx, &tmp, n), "fit");
    for (ulong i = 0; i < n; i++) {
        ca_t zero; ca_init(&zero); ca_zero(ctx, &zero);
        const ca_t *ai = i < a->length ? &a->coeffs[i] : &zero;
        const ca_t *bi = i < b->length ? &b->coeffs[i] : &zero;
        check_ok(ca_sub(ctx, &tmp.coeffs[i], ai, bi), "ca_sub");
    }
    tmp.length = n;
    ca_poly_normalise(ctx, &tmp);
    check_ok(ca_poly_set(ctx, res, &tmp), "ca_poly_set");
}
void compat_ca_poly_mul(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    check_ok(ca_poly_mul(ctx, res, a, b), "ca_poly_mul");
}
void compat_ca_poly_evaluate(ca_t *res, const ca_poly_t *p, const ca_t *x, ca_ctx_t *ctx) {
    check_ok(ca_poly_evaluate(ctx, res, p, x), "ca_poly_evaluate");
}
truth_t compat_ca_poly_check_equal(const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    ulong n = a->length > b->length ? a->length : b->length;
    truth_t res = T_TRUE;
    ca_t zero; ca_init(&zero); ca_zero(ctx, &zero);
    for (ulong i = 0; i < n; i++) {
        const ca_t *ai = i < a->length ? &a->coeffs[i] : &zero;
        const ca_t *bi = i < b->length ? &b->coeffs[i] : &zero;
        truth_t eq = ca_check_equal(ctx, ai, bi);
        if (eq == T_FALSE) return T_FALSE;
        if (eq == T_UNKNOWN) res = T_UNKNOWN;
    }
    return res;
}
void compat_ca_poly_randtest(ca_poly_t *p, compat_rand_s *state, slong len, slong depth, slong bits, ca_ctx_t *ctx) {
    if (len <= 0) { ca_poly_zero(ctx, p); return; }
    ulong l = compat_n_randint(state, (ulong)len + 1);
    if (l == 0) { ca_poly_zero(ctx, p); return; }
    check_ok(ca_poly_fit_length(ctx, p, l), "fit");
    for (ulong i = 0; i < l; i++) {
        ca_init(&p->coeffs[i]);
        compat_ca_randtest(&p->coeffs[i], state, depth, bits, ctx);
    }
    p->length = l;
    ca_poly_normalise(ctx, p);
}
void compat_ca_poly_print(const ca_poly_t *p, ca_ctx_t *ctx) {
    (void)ctx; fprintf(stderr, "<ca_poly len=%llu>", (unsigned long long)p->length);
}

/* ca_mat */
void compat_ca_mat_init(ca_mat_t *mat, slong r, slong c, ca_ctx_t *ctx) {
    g_live_objs++;
    mat->r = (ulong)r; mat->c = (ulong)c;
    ulong n = mat->r * mat->c;
    if (n > 0) {
        mat->entries = (ca_t *)calloc((size_t)n, sizeof(ca_t));
        if (!mat->entries) abort();
        for (ulong i = 0; i < n; i++) ca_init(&mat->entries[i]);
        ca_mat_zero(ctx, mat);
    } else {
        mat->entries = NULL;
    }
}
void compat_ca_mat_clear(ca_mat_t *mat, ca_ctx_t *ctx) {
    (void)ctx; free(mat->entries); mat->entries = NULL; mat->r = 0; mat->c = 0;
    g_live_objs--; compat_maybe_reset();
}
void compat_ca_mat_zero(ca_mat_t *mat, ca_ctx_t *ctx) { ca_mat_zero(ctx, mat); }
void compat_ca_mat_one(ca_mat_t *mat, ca_ctx_t *ctx) { ca_mat_one(ctx, mat); }
void compat_ca_mat_set(ca_mat_t *res, const ca_mat_t *mat, ca_ctx_t *ctx) { check_ok(ca_mat_set(ctx, res, mat), "ca_mat_set"); }
void compat_ca_mat_dft(ca_mat_t *res, int type, ca_ctx_t *ctx) {
    /* Verified C0 ca_mat_dft: dir < 0 is unnormalized forward, dir > 0 is (1/N) backward. */
    ulong N = res->r;
    if (N == 0) return;
    slong dir = (type == 0 || type == 2) ? -1 : 1;
    check_ok(ca_mat_dft(ctx, res, N, dir), "ca_mat_dft");
    if (type == 2) {
        ca_t cn, sn; ca_init(&cn); ca_init(&sn);
        check_ok(ca_set_si(ctx, &cn, (slong)N), "set_si");
        check_ok(ca_sqrt(ctx, &sn, &cn), "sqrt");
        for (ulong i = 0; i < N * N; i++) check_ok(ca_div(ctx, &res->entries[i], &res->entries[i], &sn), "div");
    } else if (type == 3) {
        ca_t cn, sn; ca_init(&cn); ca_init(&sn);
        check_ok(ca_set_si(ctx, &cn, (slong)N), "set_si");
        check_ok(ca_sqrt(ctx, &sn, &cn), "sqrt");
        for (ulong i = 0; i < N * N; i++) check_ok(ca_mul(ctx, &res->entries[i], &res->entries[i], &sn), "mul");
    }
}
void compat_ca_mat_mul(ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b, ca_ctx_t *ctx) {
    if (res == a || res == b) {
        ca_mat_t tmp; compat_ca_mat_init(&tmp, (slong)a->r, (slong)b->c, ctx);
        check_ok(ca_mat_mul(ctx, &tmp, a, b), "ca_mat_mul");
        check_ok(ca_mat_set(ctx, res, &tmp), "ca_mat_set");
        compat_ca_mat_clear(&tmp, ctx);
    } else {
        check_ok(ca_mat_mul(ctx, res, a, b), "ca_mat_mul");
    }
}
void compat_ca_mat_sub(ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b, ca_ctx_t *ctx) { check_ok(ca_mat_sub(ctx, res, a, b), "ca_mat_sub"); }
void compat_ca_mat_trace(ca_t *res, const ca_mat_t *mat, ca_ctx_t *ctx) { check_ok(ca_mat_trace(ctx, res, mat), "ca_mat_trace"); }
void compat_ca_mat_det(ca_t *det, const ca_mat_t *mat, ca_ctx_t *ctx) { check_ok(ca_mat_det(ctx, det, mat), "ca_mat_det"); }
void compat_ca_mat_charpoly(ca_poly_t *cp, const ca_mat_t *mat, ca_ctx_t *ctx) { check_ok(ca_mat_charpoly(ctx, cp, mat), "ca_mat_charpoly"); }
truth_t compat_ca_mat_check_equal(const ca_mat_t *a, const ca_mat_t *b, ca_ctx_t *ctx) {
    if (a->r != b->r || a->c != b->c) return T_FALSE;
    truth_t res = T_TRUE;
    for (ulong i = 0; i < a->r * a->c; i++) {
        truth_t eq = ca_check_equal(ctx, &a->entries[i], &b->entries[i]);
        if (eq == T_FALSE) return T_FALSE;
        if (eq == T_UNKNOWN) res = T_UNKNOWN;
    }
    return res;
}
truth_t compat_ca_mat_check_is_zero(const ca_mat_t *mat, ca_ctx_t *ctx) {
    truth_t res = T_TRUE;
    for (ulong i = 0; i < mat->r * mat->c; i++) {
        truth_t z = ca_check_is_zero(ctx, &mat->entries[i]);
        if (z == T_FALSE) return T_FALSE;
        if (z == T_UNKNOWN) res = T_UNKNOWN;
    }
    return res;
}
truth_t compat_ca_mat_check_is_one(const ca_mat_t *mat, ca_ctx_t *ctx) {
    ca_t one; ca_init(&one); ca_one(ctx, &one);
    truth_t res = T_TRUE;
    for (ulong i = 0; i < mat->r; i++) {
        for (ulong j = 0; j < mat->c; j++) {
            truth_t t = (i == j) ? ca_check_equal(ctx, &mat->entries[i * mat->c + j], &one)
                                 : ca_check_is_zero(ctx, &mat->entries[i * mat->c + j]);
            if (t == T_FALSE) return T_FALSE;
            if (t == T_UNKNOWN) res = T_UNKNOWN;
        }
    }
    return res;
}
void compat_ca_mat_randtest(ca_mat_t *mat, compat_rand_s *state, slong depth, slong bits, ca_ctx_t *ctx) {
    for (ulong i = 0; i < mat->r * mat->c; i++)
        compat_ca_randtest(&mat->entries[i], state, depth, bits, ctx);
}
void compat_ca_mat_randtest_rational(ca_mat_t *mat, compat_rand_s *state, slong bits, ca_ctx_t *ctx) {
    for (ulong i = 0; i < mat->r * mat->c; i++)
        compat_ca_randtest_rational(&mat->entries[i], state, bits, ctx);
}
void compat_ca_mat_ca_poly_evaluate(ca_mat_t *res, const ca_poly_t *poly, const ca_mat_t *x, ca_ctx_t *ctx) {
    ulong n = x->r;
    ca_mat_t acc, tmp;
    compat_ca_mat_init(&acc, (slong)n, (slong)n, ctx);
    compat_ca_mat_init(&tmp, (slong)n, (slong)n, ctx);
    ca_mat_zero(ctx, &acc);
    for (slong k = (slong)poly->length - 1; k >= 0; k--) {
        if (k < (slong)poly->length - 1) {
            check_ok(ca_mat_mul(ctx, &tmp, &acc, x), "ca_mat_mul");
            check_ok(ca_mat_set(ctx, &acc, &tmp), "ca_mat_set");
        }
        for (ulong i = 0; i < n; i++) {
            check_ok(ca_add(ctx, &acc.entries[i * n + i], &acc.entries[i * n + i], &poly->coeffs[k]), "ca_add");
        }
    }
    check_ok(ca_mat_set(ctx, res, &acc), "ca_mat_set");
    compat_ca_mat_clear(&acc, ctx);
    compat_ca_mat_clear(&tmp, ctx);
}
void compat_ca_mat_print(const ca_mat_t *mat, ca_ctx_t *ctx) {
    (void)ctx; fprintf(stderr, "<ca_mat %llu x %llu>", (unsigned long long)mat->r, (unsigned long long)mat->c);
}
#endif /* FLINT_COMPAT_QQBAR_ONLY */
