/* Upstream FLINT 3 / QQbar C11 compatibility shim (polynomials, matrices, algebraic numbers):
 * fmpz_poly, fmpq_poly, fmpq_mat, fmpz_mpoly, qqbar.
 */
#include "flint_compat_internal.h"

/* ---- Verified C0 extern declarations ---- */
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

/* ---- fmpz_poly ---- */
void compat_fmpz_poly_init(fmpz_poly_t *p) { compat_g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0; }
void compat_fmpz_poly_init2(fmpz_poly_t *p, slong alloc) {
    compat_g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0;
    if (alloc > 0) compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, p, (u64)alloc), "fmpz_poly_fit_length");
}
void compat_fmpz_poly_clear(fmpz_poly_t *p) { p->coeffs = NULL; p->length = 0; p->alloc = 0; compat_g_live_objs--; compat_maybe_reset(); }
void compat_fmpz_poly_zero(fmpz_poly_t *p) { fmpz_poly_zero(p); }
void compat_fmpz_poly_one(fmpz_poly_t *p) { compat_check_ok(fmpz_poly_one(&compat_g_arena, p), "fmpz_poly_one"); }
void compat_fmpz_poly_set(fmpz_poly_t *res, const fmpz_poly_t *a) { compat_check_ok(fmpz_poly_set(&compat_g_arena, res, a), "fmpz_poly_set"); }
void compat_fmpz_poly_set_si(fmpz_poly_t *p, slong v) { compat_check_ok(fmpz_poly_set_si(&compat_g_pctx, p, v), "fmpz_poly_set_si"); }
void compat_fmpz_poly_set_ui(fmpz_poly_t *p, ulong v) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v); compat_check_ok(h != BI_OOM, "bi_from_mag1");
    if (h == BI_ZERO) { fmpz_poly_zero(p); return; }
    compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, p, 1), "fit");
    p->coeffs[0] = h; p->length = 1;
}
void compat_fmpz_poly_set_coeff_fmpz(fmpz_poly_t *p, slong n, const u64 *x) {
    if (n < 0) return;
    if ((u64)n >= p->length) {
        if (*x == BI_ZERO) return;
        compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, p, (u64)n + 1), "fit");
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
int compat_fmpz_poly_equal(const fmpz_poly_t *a, const fmpz_poly_t *b) { return (int)fmpz_poly_equal(&compat_g_pool, a, b); }
void compat_fmpz_poly_neg(fmpz_poly_t *res, const fmpz_poly_t *a) { compat_check_ok(fmpz_poly_neg(&compat_g_pctx, res, a), "fmpz_poly_neg"); }
void compat_fmpz_poly_add(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { compat_check_ok(fmpz_poly_add(&compat_g_pctx, res, a, b), "fmpz_poly_add"); }
void compat_fmpz_poly_sub(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { compat_check_ok(fmpz_poly_sub(&compat_g_pctx, res, a, b), "fmpz_poly_sub"); }
void compat_fmpz_poly_scalar_mul_fmpz(fmpz_poly_t *res, const fmpz_poly_t *a, const u64 *c) {
    compat_check_ok(fmpz_poly_scalar_mul_fmpz(&compat_g_pctx, res, a, *c), "fmpz_poly_scalar_mul_fmpz");
}
void compat_fmpz_poly_scalar_mul_si(fmpz_poly_t *res, const fmpz_poly_t *a, slong c) {
    u64 ch; compat_fmpz_set_si(&ch, c); compat_fmpz_poly_scalar_mul_fmpz(res, a, &ch);
}
void compat_fmpz_poly_scalar_divexact_fmpz(fmpz_poly_t *res, const fmpz_poly_t *a, const u64 *c) {
    compat_check_ok(fmpz_poly_scalar_divexact_fmpz(&compat_g_pctx, res, a, *c), "fmpz_poly_scalar_divexact_fmpz");
}
void compat_fmpz_poly_mul(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) { compat_check_ok(fmpz_poly_mul(&compat_g_pctx, res, a, b), "fmpz_poly_mul"); }
void compat_fmpz_poly_pow(fmpz_poly_t *res, const fmpz_poly_t *a, ulong e) {
    fmpz_poly_t base = {0}, acc = {0};
    compat_check_ok(fmpz_poly_set(&compat_g_arena, &base, a), "set");
    compat_check_ok(fmpz_poly_one(&compat_g_arena, &acc), "one");
    while (e > 0) {
        if (e & 1ULL) compat_check_ok(fmpz_poly_mul(&compat_g_pctx, &acc, &acc, &base), "mul");
        e >>= 1;
        if (e > 0) compat_check_ok(fmpz_poly_mul(&compat_g_pctx, &base, &base, &base), "sqr");
    }
    compat_check_ok(fmpz_poly_set(&compat_g_arena, res, &acc), "set");
}
void compat_fmpz_poly_fit_length(fmpz_poly_t *p, slong len) {
    if (len > 0) compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, p, (u64)len), "fit");
}
void compat__fmpz_poly_set_length(fmpz_poly_t *p, slong len) { p->length = (u64)len; }
void compat_fmpz_poly_div(fmpz_poly_t *q, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    compat_check_ok(fmpz_poly_divexact(&compat_g_pctx, q, a, b), "fmpz_poly_divexact");
}
void compat_fmpz_poly_print(const fmpz_poly_t *p);
void compat_fmpz_poly_print_pretty(const fmpz_poly_t *p, const char *x) { (void)x; compat_fmpz_poly_print(p); }
void compat_fmpz_poly_sqr(fmpz_poly_t *res, const fmpz_poly_t *a) { compat_check_ok(fmpz_poly_mul(&compat_g_pctx, res, a, a), "fmpz_poly_sqr"); }
void compat_fmpz_poly_content(u64 *res, const fmpz_poly_t *p) {
    u64 h = fmpz_poly_content(&compat_g_pool, p); compat_check_ok(h != BI_OOM, "fmpz_poly_content"); *res = h;
}
void compat_fmpz_poly_primitive_part(fmpz_poly_t *res, const fmpz_poly_t *p) {
    compat_check_ok(fmpz_poly_primitive_part(&compat_g_pctx, res, p), "fmpz_poly_primitive_part");
}
void compat_fmpz_poly_derivative(fmpz_poly_t *res, const fmpz_poly_t *p) {
    compat_check_ok(fmpz_poly_derivative(&compat_g_pctx, res, p), "fmpz_poly_derivative");
}
void compat_fmpz_poly_divexact(fmpz_poly_t *q, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    compat_check_ok(fmpz_poly_divexact(&compat_g_pctx, q, a, b), "fmpz_poly_divexact");
}
void compat_fmpz_poly_gcd(fmpz_poly_t *res, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    compat_check_ok(fmpz_poly_gcd(&compat_g_pctx, res, a, b), "fmpz_poly_gcd");
}
void compat_fmpz_poly_inflate(fmpz_poly_t *res, const fmpz_poly_t *a, ulong n) {
    compat_check_ok(fmpz_poly_inflate(&compat_g_arena, res, a, n), "fmpz_poly_inflate");
}
void compat_fmpz_poly_cyclotomic(fmpz_poly_t *res, ulong n) {
    compat_check_ok(fmpz_poly_cyclotomic(&compat_g_pctx, res, n), "fmpz_poly_cyclotomic");
}
void compat_fmpz_poly_evaluate_fmpq(BigRat *res, const fmpz_poly_t *p, const BigRat *x) {
    compat_check_ok(fmpz_poly_evaluate_fmpq(&compat_g_pool, res, p, x), "fmpz_poly_evaluate_fmpq");
}
void compat_fmpz_poly_resultant(u64 *res, const fmpz_poly_t *a, const fmpz_poly_t *b) {
    u64 h = fmpz_poly_resultant(&compat_g_pctx, a, b); compat_check_ok(h != BI_OOM, "fmpz_poly_resultant"); *res = h;
}
void compat_fmpz_poly_randtest(fmpz_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) { fmpz_poly_zero(f); return; }
    slong l = (slong)compat_n_randint(state, (ulong)len + 1);
    if (l == 0) { fmpz_poly_zero(f); return; }
    compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, f, (u64)l), "fit");
    for (slong i = 0; i < l; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
    f->length = (u64)l;
    fmpz_poly_normalise(f);
}
void compat_fmpz_poly_randtest_not_zero(fmpz_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) len = 1;
    compat_fmpz_poly_randtest(f, state, len, bits);
    if (f->length == 0) {
        u64 c; compat_fmpz_randtest_not_zero(&c, state, bits > 0 ? bits : 4);
        compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, f, 1), "fit");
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
        compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, f, (u64)deg + 1), "fit");
        for (slong i = 0; i < deg; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
        compat_fmpz_randtest_not_zero(&f->coeffs[deg], state, bits > 0 ? bits : 4);
        if (bi_is_neg(&compat_g_pool, f->coeffs[deg])) {
            u64 neg = bi_neg(&compat_g_pool, f->coeffs[deg]); compat_check_ok(neg != BI_OOM, "bi_neg");
            f->coeffs[deg] = neg;
        }
        f->length = (u64)deg + 1;
        fmpz_poly_normalise(f);
        fmpz_poly_t prim = {0}, dp = {0}, g = {0};
        compat_check_ok(fmpz_poly_primitive_part(&compat_g_pctx, &prim, f), "prim");
        compat_check_ok(fmpz_poly_derivative(&compat_g_pctx, &dp, &prim), "deriv");
        compat_check_ok(fmpz_poly_gcd(&compat_g_pctx, &g, &prim, &dp), "gcd");
        if (g.length == 1 && prim.length == (u64)deg + 1) {
            compat_check_ok(fmpz_poly_set(&compat_g_arena, f, &prim), "set");
            return;
        }
    }
    /* Fallback: x^deg - 2 (Eisenstein at p=2, guaranteed irreducible) */
    compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, f, (u64)deg + 1), "fit");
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
    compat_check_ok(qqbar_eval_poly_acb(&compat_g_actx, res, poly, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_eval_poly_acb");
}

/* ---- fmpq_poly ---- */
void compat_fmpq_poly_init(fmpq_poly_t *p) { compat_g_live_objs++; p->coeffs = NULL; p->den = BI_ONE; p->length = 0; p->alloc = 0; }
void compat_fmpq_poly_clear(fmpq_poly_t *p) { p->coeffs = NULL; p->den = BI_ONE; p->length = 0; p->alloc = 0; compat_g_live_objs--; compat_maybe_reset(); }
void compat_fmpq_poly_zero(fmpq_poly_t *p) { fmpq_poly_zero(p); }
void compat_fmpq_poly_one(fmpq_poly_t *p) { compat_check_ok(fmpq_poly_one(&compat_g_arena, p), "fmpq_poly_one"); }
void compat_fmpq_poly_set(fmpq_poly_t *res, const fmpq_poly_t *a) { compat_check_ok(fmpq_poly_set(&compat_g_arena, res, a), "fmpq_poly_set"); }
void compat_fmpq_poly_set_si(fmpq_poly_t *p, slong v) {
    if (v == 0) { fmpq_poly_zero(p); return; }
    compat_check_ok(fmpq_poly_fit_length(&compat_g_arena, p, 1), "fit");
    compat_fmpz_set_si(&p->coeffs[0], v); p->den = BI_ONE; p->length = 1;
}
void compat_fmpq_poly_set_fmpz_poly(fmpq_poly_t *res, const fmpz_poly_t *a) {
    if (a->length == 0) { fmpq_poly_zero(res); return; }
    compat_check_ok(fmpq_poly_fit_length(&compat_g_arena, res, a->length), "fit");
    for (u64 i = 0; i < a->length; i++) res->coeffs[i] = a->coeffs[i];
    res->den = BI_ONE; res->length = a->length;
}
slong compat_fmpq_poly_length(const fmpq_poly_t *p) { return (slong)p->length; }
slong compat_fmpq_poly_degree(const fmpq_poly_t *p) { return (slong)p->length - 1; }
int compat_fmpq_poly_is_zero(const fmpq_poly_t *p) { return (int)fmpq_poly_is_zero(p); }
int compat_fmpq_poly_is_one(const fmpq_poly_t *p) { return p->length == 1 && p->coeffs[0] == BI_ONE && p->den == BI_ONE; }
int compat_fmpq_poly_equal(const fmpq_poly_t *a, const fmpq_poly_t *b) { return (int)fmpq_poly_equal(&compat_g_pool, a, b); }
int compat_fmpq_poly_is_canonical(const fmpq_poly_t *p) {
    if (p->length == 0) return p->den == BI_ONE;
    if (p->coeffs[p->length - 1] == BI_ZERO) return 0;
    if (p->den == BI_ZERO || bi_is_neg(&compat_g_pool, p->den)) return 0;
    fmpz_poly_t zp = {p->coeffs, p->length, p->alloc};
    u64 c = fmpz_poly_content(&compat_g_pool, &zp);
    u64 g = bi_gcd(&compat_g_pool, c, p->den);
    return g == BI_ONE;
}
void compat_fmpq_poly_canonicalise(fmpq_poly_t *p) { compat_check_ok(fmpq_poly_canonicalise(&compat_g_pool, p), "fmpq_poly_canonicalise"); }
void compat_fmpq_poly_neg(fmpq_poly_t *res, const fmpq_poly_t *a) { compat_check_ok(fmpq_poly_neg(&compat_g_pctx, res, a), "fmpq_poly_neg"); }
void compat_fmpq_poly_make_monic(fmpq_poly_t *res, const fmpq_poly_t *a) { compat_check_ok(fmpq_poly_make_monic(&compat_g_pctx, res, a), "fmpq_poly_make_monic"); }
void compat_fmpq_poly_add(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_add(&compat_g_pctx, res, a, b), "fmpq_poly_add"); }
void compat_fmpq_poly_sub(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_sub(&compat_g_pctx, res, a, b), "fmpq_poly_sub"); }
void compat_fmpq_poly_mul(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_mul(&compat_g_pctx, res, a, b), "fmpq_poly_mul"); }
void compat_fmpq_poly_divrem(fmpq_poly_t *q, fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_divrem(&compat_g_pctx, q, r, a, b), "fmpq_poly_divrem"); }
void compat_fmpq_poly_div(fmpq_poly_t *q, const fmpq_poly_t *a, const fmpq_poly_t *b) {
    fmpq_poly_t r = {0}; compat_check_ok(fmpq_poly_divrem(&compat_g_pctx, q, &r, a, b), "fmpq_poly_divrem");
}
void compat_fmpq_poly_rem(fmpq_poly_t *r, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_rem(&compat_g_pctx, r, a, b), "fmpq_poly_rem"); }
void compat_fmpq_poly_gcd(fmpq_poly_t *g, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_gcd(&compat_g_pctx, g, a, b), "fmpq_poly_gcd"); }
void compat_fmpq_poly_xgcd(fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t, const fmpq_poly_t *a, const fmpq_poly_t *b) {
    compat_check_ok(fmpq_poly_xgcd(&compat_g_pctx, g, s, t, a, b), "fmpq_poly_xgcd");
}
void compat_fmpq_poly_invmod(fmpq_poly_t *res, const fmpq_poly_t *a, const fmpq_poly_t *b) { compat_check_ok(fmpq_poly_invmod(&compat_g_pctx, res, a, b), "fmpq_poly_invmod"); }
void compat_fmpq_poly_randtest(fmpq_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) { fmpq_poly_zero(f); return; }
    slong l = (slong)compat_n_randint(state, (ulong)len + 1);
    if (l == 0) { fmpq_poly_zero(f); return; }
    compat_check_ok(fmpq_poly_fit_length(&compat_g_arena, f, (u64)l), "fit");
    for (slong i = 0; i < l; i++) compat_fmpz_randtest(&f->coeffs[i], state, bits);
    compat_fmpz_randtest_unsigned(&f->den, state, bits);
    if (f->den == BI_ZERO) f->den = BI_ONE;
    f->length = (u64)l;
    compat_check_ok(fmpq_poly_canonicalise(&compat_g_pool, f), "fmpq_poly_canonicalise");
}
void compat_fmpq_poly_randtest_not_zero(fmpq_poly_t *f, compat_rand_s *state, slong len, slong bits) {
    if (len <= 0) len = 1;
    compat_fmpq_poly_randtest(f, state, len, bits);
    if (f->length == 0) {
        compat_check_ok(fmpq_poly_fit_length(&compat_g_arena, f, 1), "fit");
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
    return bi_cmp(&compat_g_pool, p->coeffs[p->length - 1], p->den) == 0;
}
void compat_fmpq_poly_shift_left(fmpq_poly_t *res, const fmpq_poly_t *poly, slong n) {
    if (poly->length == 0 || n < 0) { fmpq_poly_zero(res); return; }
    fmpq_poly_t tmp = {0};
    compat_check_ok(fmpq_poly_fit_length(&compat_g_arena, &tmp, poly->length + (u64)n), "fit");
    for (slong i = 0; i < n; i++) tmp.coeffs[i] = BI_ZERO;
    for (u64 i = 0; i < poly->length; i++) tmp.coeffs[(u64)n + i] = poly->coeffs[i];
    tmp.den = poly->den; tmp.length = poly->length + (u64)n;
    compat_check_ok(fmpq_poly_set(&compat_g_arena, res, &tmp), "set");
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
    compat_g_live_objs++;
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
    compat_g_live_objs--; compat_maybe_reset();
}
void compat_fmpq_mat_zero(fmpq_mat_t *mat) { fmpq_mat_zero(mat); }
void compat_fmpq_mat_one(fmpq_mat_t *mat) { fmpq_mat_one(mat); }
void compat_fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat) { compat_check_ok(fmpq_mat_set(res, mat), "fmpq_mat_set"); }
int compat_fmpq_mat_equal(const fmpq_mat_t *a, const fmpq_mat_t *b) { return (int)fmpq_mat_equal(&compat_g_pool, a, b); }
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
void compat_fmpq_mat_hilbert_matrix(fmpq_mat_t *mat) { compat_check_ok(fmpq_mat_hilbert(&compat_g_pool, mat), "fmpq_mat_hilbert"); }
void compat_fmpq_mat_mul(fmpq_mat_t *res, const fmpq_mat_t *a, const fmpq_mat_t *b) {
    if (res == a || res == b) {
        fmpq_mat_t tmp;
        tmp.r = a->r; tmp.c = b->c;
        u64 n = tmp.r * tmp.c;
        tmp.entries = n ? (BigRat *)calloc((size_t)n, sizeof(BigRat)) : NULL;
        compat_check_ok(fmpq_mat_mul(&compat_g_pctx, &tmp, a, b), "fmpq_mat_mul");
        compat_check_ok(fmpq_mat_set(res, &tmp), "fmpq_mat_set");
        free(tmp.entries);
    } else {
        compat_check_ok(fmpq_mat_mul(&compat_g_pctx, res, a, b), "fmpq_mat_mul");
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
void compat_fmpq_mat_trace(BigRat *res, const fmpq_mat_t *mat) { compat_check_ok(fmpq_mat_trace(&compat_g_pctx, res, mat), "fmpq_mat_trace"); }
void compat_fmpq_mat_det(BigRat *det, const fmpq_mat_t *mat) { compat_check_ok(fmpq_mat_det(&compat_g_pctx, det, mat), "fmpq_mat_det"); }
void compat_fmpq_mat_charpoly(fmpq_poly_t *cp, const fmpq_mat_t *mat) { compat_check_ok(fmpq_mat_charpoly(&compat_g_pctx, cp, mat), "fmpq_mat_charpoly"); }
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
    compat_g_live_objs++; p->coeffs = NULL; p->exps = NULL; p->length = 0; p->alloc = 0; p->nvars = (u64)ctx->nvars;
}
void compat_fmpz_mpoly_clear(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; p->coeffs = NULL; p->exps = NULL; p->length = 0; p->alloc = 0;
    compat_g_live_objs--; compat_maybe_reset();
}
void compat_fmpz_mpoly_zero(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; fmpz_mpoly_zero(p); }
void compat_fmpz_mpoly_one(fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; compat_check_ok(fmpz_mpoly_one(&compat_g_arena, p), "fmpz_mpoly_one"); }
void compat_fmpz_mpoly_set(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_set(&compat_g_arena, res, a), "fmpz_mpoly_set");
}
void compat_fmpz_mpoly_set_si(fmpz_mpoly_t *p, slong v, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_set_si(&compat_g_pctx, p, v), "fmpz_mpoly_set_si");
}
int compat_fmpz_mpoly_is_zero(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; return (int)fmpz_mpoly_is_zero(p); }
int compat_fmpz_mpoly_is_one(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) { (void)ctx; return (int)fmpz_mpoly_is_one(&compat_g_pool, p); }
int compat_fmpz_mpoly_equal(const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; return (int)fmpz_mpoly_equal(&compat_g_pool, a, b);
}
void compat_fmpz_mpoly_assert_canonical(const fmpz_mpoly_t *p, const compat_mpoly_ctx_s *ctx) {
    compat_check_ok(p != NULL && ctx != NULL, "fmpz_mpoly_assert_canonical null");
    compat_check_ok(p->nvars == (u64)ctx->nvars, "fmpz_mpoly_assert_canonical nvars");
    compat_check_ok(p->length <= p->alloc, "fmpz_mpoly_assert_canonical length<=alloc");
    u64 nv = p->nvars;
    for (u64 i = 0; i < p->length; i++) {
        compat_check_ok(p->coeffs[i] != BI_OOM && p->coeffs[i] != BI_ZERO,
                        "fmpz_mpoly_assert_canonical nonzero coeff");
        if (i + 1ULL < p->length) {
            int cmp = 0;
            const u32 *ea = p->exps + i * nv;
            const u32 *eb = p->exps + (i + 1ULL) * nv;
            for (u64 v = 0; v < nv; v++) {
                if (ea[v] != eb[v]) { cmp = (ea[v] > eb[v]) ? 1 : -1; break; }
            }
            compat_check_ok(cmp > 0, "fmpz_mpoly_assert_canonical strict lex desc");
        }
    }
}
void compat_fmpz_mpoly_neg(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_neg(&compat_g_pctx, res, a), "fmpz_mpoly_neg");
}
void compat_fmpz_mpoly_add(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_add(&compat_g_pctx, res, a, b), "fmpz_mpoly_add");
}
void compat_fmpz_mpoly_sub(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_sub(&compat_g_pctx, res, a, b), "fmpz_mpoly_sub");
}
void compat_fmpz_mpoly_mul(fmpz_mpoly_t *res, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_mul(&compat_g_pctx, res, a, b), "fmpz_mpoly_mul");
}
int compat_fmpz_mpoly_divides(fmpz_mpoly_t *q, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx;
    fmpz_mpoly_t tmp = {0}; tmp.nvars = a->nvars;
    if (!fmpz_mpoly_divexact(&compat_g_pctx, &tmp, a, b)) return 0;
    fmpz_mpoly_t prod = {0}; prod.nvars = a->nvars;
    compat_check_ok(fmpz_mpoly_mul(&compat_g_pctx, &prod, &tmp, b), "fmpz_mpoly_mul");
    if (!fmpz_mpoly_equal(&compat_g_pool, &prod, a)) return 0;
    compat_check_ok(fmpz_mpoly_set(&compat_g_arena, q, &tmp), "fmpz_mpoly_set");
    return 1;
}
void compat_fmpz_mpoly_divexact(fmpz_mpoly_t *q, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, const compat_mpoly_ctx_s *ctx) {
    (void)ctx; compat_check_ok(fmpz_mpoly_divexact(&compat_g_pctx, q, a, b), "fmpz_mpoly_divexact");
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
        compat_check_ok(fmpz_mpoly_push_term(&compat_g_arena, p, c, exp), "fmpz_mpoly_push_term");
    }
    compat_check_ok(fmpz_mpoly_sort_combine(&compat_g_pctx, p), "fmpz_mpoly_sort_combine");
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
void compat_qqbar_init(qqbar_t *x) { compat_g_live_objs++; qqbar_init(x); }
void compat_qqbar_clear(qqbar_t *x) { (void)x; compat_g_live_objs--; compat_maybe_reset(); }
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
void compat_qqbar_zero(qqbar_t *res) { compat_check_ok(qqbar_zero(&compat_g_qctx, res), "qqbar_zero"); }
void compat_qqbar_one(qqbar_t *res) { compat_check_ok(qqbar_one(&compat_g_qctx, res), "qqbar_one"); }
void compat_qqbar_i(qqbar_t *res) { compat_check_ok(qqbar_i(&compat_g_qctx, res), "qqbar_i"); }
void compat_qqbar_set(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_set(&compat_g_qctx, res, x), "qqbar_set"); }
void compat_qqbar_set_si(qqbar_t *res, slong v) { compat_check_ok(qqbar_set_si(&compat_g_qctx, res, v), "qqbar_set_si"); }
void compat_qqbar_set_ui(qqbar_t *res, ulong v) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v); compat_check_ok(h != BI_OOM, "bi_from_mag1");
    compat_check_ok(qqbar_set_fmpz(&compat_g_qctx, res, h), "qqbar_set_fmpz");
}
void compat_qqbar_set_fmpz(qqbar_t *res, const u64 *z) { compat_check_ok(qqbar_set_fmpz(&compat_g_qctx, res, *z), "qqbar_set_fmpz"); }
void compat_qqbar_set_fmpq(qqbar_t *res, const BigRat *q) { compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, res, q), "qqbar_set_fmpq"); }
void compat_qqbar_set_d(qqbar_t *res, double x) {
    if (x == 0.0) { compat_check_ok(qqbar_zero(&compat_g_qctx, res), "zero"); return; }
    int e = 0;
    double m = frexp(x, &e);
    slong man = (slong)llround(ldexp(m, 53));
    slong exp = (slong)e - 53;
    arf_t a; u64 mh; compat_fmpz_set_si(&mh, man);
    compat_check_ok(arf_set_fmpz_2exp(&compat_g_pool, &a, mh, exp), "arf_set_fmpz_2exp");
    BigRat q; compat_arf_get_fmpq(&q, &a);
    compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, res, &q), "qqbar_set_fmpq");
}
void compat_qqbar_set_re_im(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ii, iy; qqbar_init(&ii); qqbar_init(&iy);
    compat_check_ok(qqbar_i(&compat_g_qctx, &ii), "qqbar_i");
    compat_check_ok(qqbar_mul(&compat_g_qctx, &iy, &ii, y), "qqbar_mul");
    compat_check_ok(qqbar_add(&compat_g_qctx, res, x, &iy), "qqbar_add");
}
slong compat_qqbar_degree(const qqbar_t *x) { return (slong)qqbar_degree(x); }
int compat_qqbar_is_rational(const qqbar_t *x) { return (int)qqbar_is_rational(x); }
int compat_qqbar_is_zero(const qqbar_t *x) { return (int)qqbar_is_zero(x); }
int compat_qqbar_is_one(const qqbar_t *x) { return (int)qqbar_is_one(x); }
int compat_qqbar_is_neg_one(const qqbar_t *x) {
    qqbar_t m1; qqbar_init(&m1); compat_check_ok(qqbar_set_si(&compat_g_qctx, &m1, -1), "set_si");
    return (int)qqbar_equal(&compat_g_qctx, x, &m1);
}
int compat_qqbar_is_i(const qqbar_t *x) {
    qqbar_t ii; qqbar_init(&ii); compat_check_ok(qqbar_i(&compat_g_qctx, &ii), "qqbar_i");
    return (int)qqbar_equal(&compat_g_qctx, x, &ii);
}
int compat_qqbar_is_real(const qqbar_t *x) { return (int)qqbar_is_real(&compat_g_qctx, x); }
void compat_qqbar_get_fmpq(BigRat *res, const qqbar_t *x) { compat_check_ok(qqbar_get_fmpq(&compat_g_qctx, res, x), "qqbar_get_fmpq"); }
void compat_qqbar_get_acb(acb_t *res, const qqbar_t *x, slong prec) {
    compat_check_ok(qqbar_get_acb(&compat_g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_acb");
}
void compat_qqbar_get_arb(arb_t *res, const qqbar_t *x, slong prec) {
    compat_check_ok(qqbar_get_arb_re(&compat_g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_re");
}
void compat_qqbar_get_arb_re(arb_t *res, const qqbar_t *x, slong prec) {
    compat_check_ok(qqbar_get_arb_re(&compat_g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_re");
}
void compat_qqbar_get_arb_im(arb_t *res, const qqbar_t *x, slong prec) {
    compat_check_ok(qqbar_get_arb_im(&compat_g_qctx, res, x, (ulong)(prec > 1 ? prec : 2)), "qqbar_get_arb_im");
}
int compat_qqbar_equal(const qqbar_t *x, const qqbar_t *y) { return (int)qqbar_equal(&compat_g_qctx, x, y); }
int compat_qqbar_cmp_re(const qqbar_t *x, const qqbar_t *y) { i64 c = qqbar_cmp_re(&compat_g_qctx, x, y); return (c > 0) - (c < 0); }
int compat_qqbar_cmp_im(const qqbar_t *x, const qqbar_t *y) { i64 c = qqbar_cmp_im(&compat_g_qctx, x, y); return (c > 0) - (c < 0); }
int compat_qqbar_cmpabs(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ax, ay; qqbar_init(&ax); qqbar_init(&ay);
    compat_check_ok(qqbar_abs2(&compat_g_qctx, &ax, x), "qqbar_abs2");
    compat_check_ok(qqbar_abs2(&compat_g_qctx, &ay, y), "qqbar_abs2");
    return compat_qqbar_cmp_re(&ax, &ay);
}
void compat_qqbar_re(qqbar_t *res, const qqbar_t *x);
void compat_qqbar_im(qqbar_t *res, const qqbar_t *x);

int compat_qqbar_cmpabs_re(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t rx, ry, ax, ay; qqbar_init(&rx); qqbar_init(&ry); qqbar_init(&ax); qqbar_init(&ay);
    compat_qqbar_re(&rx, x); compat_qqbar_re(&ry, y);
    compat_check_ok(qqbar_abs(&compat_g_qctx, &ax, &rx), "qqbar_abs");
    compat_check_ok(qqbar_abs(&compat_g_qctx, &ay, &ry), "qqbar_abs");
    return compat_qqbar_cmp_re(&ax, &ay);
}
int compat_qqbar_cmpabs_im(const qqbar_t *x, const qqbar_t *y) {
    qqbar_t ix, iy, ax, ay; qqbar_init(&ix); qqbar_init(&iy); qqbar_init(&ax); qqbar_init(&ay);
    compat_qqbar_im(&ix, x); compat_qqbar_im(&iy, y);
    compat_check_ok(qqbar_abs(&compat_g_qctx, &ax, &ix), "qqbar_abs");
    compat_check_ok(qqbar_abs(&compat_g_qctx, &ay, &iy), "qqbar_abs");
    return compat_qqbar_cmp_re(&ax, &ay);
}
int compat_qqbar_cmp_root_order(const qqbar_t *x, const qqbar_t *y) {
    i64 c = qqbar_cmp_root_order(&compat_g_qctx, x, y); return (c > 0) - (c < 0);
}
int compat_qqbar_sgn_re(const qqbar_t *x) {
    qqbar_t z; qqbar_init(&z); compat_check_ok(qqbar_zero(&compat_g_qctx, &z), "qqbar_zero");
    return compat_qqbar_cmp_re(x, &z);
}
int compat_qqbar_sgn_im(const qqbar_t *x) {
    qqbar_t z; qqbar_init(&z); compat_check_ok(qqbar_zero(&compat_g_qctx, &z), "qqbar_zero");
    return compat_qqbar_cmp_im(x, &z);
}
int compat_qqbar_csgn(const qqbar_t *x) {
    int sr = compat_qqbar_sgn_re(x);
    return sr != 0 ? sr : compat_qqbar_sgn_im(x);
}
void compat_qqbar_re(qqbar_t *res, const qqbar_t *x) {
    if (qqbar_is_real(&compat_g_qctx, x)) { compat_check_ok(qqbar_set(&compat_g_qctx, res, x), "set"); return; }
    qqbar_t cx, s, two; qqbar_init(&cx); qqbar_init(&s); qqbar_init(&two);
    compat_check_ok(qqbar_conj(&compat_g_qctx, &cx, x), "conj");
    compat_check_ok(qqbar_add(&compat_g_qctx, &s, x, &cx), "add");
    compat_check_ok(qqbar_set_si(&compat_g_qctx, &two, 2), "set_si");
    compat_check_ok(qqbar_div(&compat_g_qctx, res, &s, &two), "div");
}
void compat_qqbar_im(qqbar_t *res, const qqbar_t *x) {
    if (qqbar_is_real(&compat_g_qctx, x)) { compat_check_ok(qqbar_zero(&compat_g_qctx, res), "zero"); return; }
    qqbar_t cx, d, ii, two, denom;
    qqbar_init(&cx); qqbar_init(&d); qqbar_init(&ii); qqbar_init(&two); qqbar_init(&denom);
    compat_check_ok(qqbar_conj(&compat_g_qctx, &cx, x), "conj");
    compat_check_ok(qqbar_sub(&compat_g_qctx, &d, x, &cx), "sub");
    compat_check_ok(qqbar_i(&compat_g_qctx, &ii), "i");
    compat_check_ok(qqbar_set_si(&compat_g_qctx, &two, 2), "set_si");
    compat_check_ok(qqbar_mul(&compat_g_qctx, &denom, &two, &ii), "mul");
    compat_check_ok(qqbar_div(&compat_g_qctx, res, &d, &denom), "div");
}
void compat_qqbar_re_im(qqbar_t *res1, qqbar_t *res2, const qqbar_t *x) {
    qqbar_t tx; qqbar_init(&tx); compat_check_ok(qqbar_set(&compat_g_qctx, &tx, x), "set");
    compat_qqbar_re(res1, &tx);
    compat_qqbar_im(res2, &tx);
}
void compat_qqbar_neg(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_neg(&compat_g_qctx, res, x), "qqbar_neg"); }
void compat_qqbar_conj(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_conj(&compat_g_qctx, res, x), "qqbar_conj"); }
void compat_qqbar_inv(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_inv(&compat_g_qctx, res, x), "qqbar_inv"); }
void compat_qqbar_sqrt(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_sqrt(&compat_g_qctx, res, x), "qqbar_sqrt"); }
void compat_qqbar_sqrt_ui(qqbar_t *res, ulong n) { compat_check_ok(qqbar_sqrt_ui(&compat_g_qctx, res, n), "qqbar_sqrt_ui"); }
void compat_qqbar_sqr(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, x), "qqbar_sqr"); }
void compat_qqbar_abs(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_abs(&compat_g_qctx, res, x), "qqbar_abs"); }
void compat_qqbar_abs2(qqbar_t *res, const qqbar_t *x) { compat_check_ok(qqbar_abs2(&compat_g_qctx, res, x), "qqbar_abs2"); }
void compat_qqbar_add(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { compat_check_ok(qqbar_add(&compat_g_qctx, res, x, y), "qqbar_add"); }
void compat_qqbar_add_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_si(&compat_g_qctx, &ty, y), "set_si");
    compat_check_ok(qqbar_add(&compat_g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_add_fmpz(qqbar_t *res, const qqbar_t *x, const u64 *y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_fmpz(&compat_g_qctx, &ty, *y), "set_fmpz");
    compat_check_ok(qqbar_add(&compat_g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_add_fmpq(qqbar_t *res, const qqbar_t *x, const BigRat *y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, &ty, y), "set_fmpq");
    compat_check_ok(qqbar_add(&compat_g_qctx, res, x, &ty), "qqbar_add");
}
void compat_qqbar_sub(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { compat_check_ok(qqbar_sub(&compat_g_qctx, res, x, y), "qqbar_sub"); }
void compat_qqbar_sub_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_si(&compat_g_qctx, &ty, y), "set_si");
    compat_check_ok(qqbar_sub(&compat_g_qctx, res, x, &ty), "qqbar_sub");
}
void compat_qqbar_mul(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, y), "qqbar_mul"); }
void compat_qqbar_mul_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_si(&compat_g_qctx, &ty, y), "set_si");
    compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_fmpz(qqbar_t *res, const qqbar_t *x, const u64 *y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_fmpz(&compat_g_qctx, &ty, *y), "set_fmpz");
    compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_fmpq(qqbar_t *res, const qqbar_t *x, const BigRat *y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, &ty, y), "set_fmpq");
    compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, &ty), "qqbar_mul");
}
void compat_qqbar_mul_2exp_si(qqbar_t *res, const qqbar_t *x, slong e) {
    qqbar_t two, p; qqbar_init(&two); qqbar_init(&p);
    compat_check_ok(qqbar_set_si(&compat_g_qctx, &two, 2), "set_si");
    if (e >= 0) {
        compat_check_ok(qqbar_pow_ui(&compat_g_qctx, &p, &two, (ulong)e), "pow_ui");
        compat_check_ok(qqbar_mul(&compat_g_qctx, res, x, &p), "mul");
    } else {
        compat_check_ok(qqbar_pow_ui(&compat_g_qctx, &p, &two, 0ULL - (ulong)e), "pow_ui");
        compat_check_ok(qqbar_div(&compat_g_qctx, res, x, &p), "div");
    }
}
void compat_qqbar_div(qqbar_t *res, const qqbar_t *x, const qqbar_t *y) { compat_check_ok(qqbar_div(&compat_g_qctx, res, x, y), "qqbar_div"); }
void compat_qqbar_div_si(qqbar_t *res, const qqbar_t *x, slong y) {
    qqbar_t ty; qqbar_init(&ty); compat_check_ok(qqbar_set_si(&compat_g_qctx, &ty, y), "set_si");
    compat_check_ok(qqbar_div(&compat_g_qctx, res, x, &ty), "qqbar_div");
}
void compat_qqbar_pow_ui(qqbar_t *res, const qqbar_t *x, ulong e) { compat_check_ok(qqbar_pow_ui(&compat_g_qctx, res, x, e), "qqbar_pow_ui"); }
void compat_qqbar_pow_si(qqbar_t *res, const qqbar_t *x, slong e) {
    if (e >= 0) compat_check_ok(qqbar_pow_ui(&compat_g_qctx, res, x, (ulong)e), "qqbar_pow_ui");
    else {
        qqbar_t ix; qqbar_init(&ix);
        compat_check_ok(qqbar_inv(&compat_g_qctx, &ix, x), "qqbar_inv");
        compat_check_ok(qqbar_pow_ui(&compat_g_qctx, res, &ix, 0ULL - (ulong)e), "qqbar_pow_ui");
    }
}
void compat_qqbar_root_of_unity(qqbar_t *res, slong p, ulong q) { compat_check_ok(qqbar_root_of_unity(&compat_g_qctx, res, p, q), "qqbar_root_of_unity"); }
void compat_qqbar_exp_pi_i(qqbar_t *res, slong p, ulong q) { compat_check_ok(qqbar_root_of_unity(&compat_g_qctx, res, p, 2 * q), "qqbar_exp_pi_i"); }

/* Helper: expand squarefree roots with multiplicities for upstream qqbar_roots_fmpz_poly */
static slong compat_roots_fmpz_poly_impl(qqbar_t *res, const fmpz_poly_t *poly, int real_only) {
    if (poly->length <= 1) return 0;
    /* Factor out squarefree parts iteratively: f = sf_1 * sf_2 * ... */
    fmpz_poly_t rem = {0};
    compat_check_ok(fmpz_poly_primitive_part(&compat_g_pctx, &rem, poly), "prim");
    slong total = 0;
    while (rem.length > 1) {
        fmpz_poly_t dp = {0}, g = {0}, sf = {0};
        compat_check_ok(fmpz_poly_derivative(&compat_g_pctx, &dp, &rem), "deriv");
        compat_check_ok(fmpz_poly_gcd(&compat_g_pctx, &g, &rem, &dp), "gcd");
        if (g.length > 1) compat_check_ok(fmpz_poly_divexact(&compat_g_pctx, &sf, &rem, &g), "divexact");
        else compat_check_ok(fmpz_poly_set(&compat_g_arena, &sf, &rem), "set");
        fmpq_poly_t qsf = {0};
        compat_fmpq_poly_set_fmpz_poly(&qsf, &sf);
        ulong cnt = 0;
        if (real_only) {
            u64 deg = (qsf.length > 0ULL) ? (qsf.length - 1ULL) : 1ULL;
            QqbarIsoInterval *ivs = (QqbarIsoInterval *)calloc((size_t)(deg + 1ULL), sizeof(QqbarIsoInterval));
            compat_check_ok(ivs != NULL, "calloc ivs");
            cnt = qqbar_roots_fmpq_poly_real_cert(&compat_g_qctx, res + total, ivs, &qsf);
            free(ivs);
        } else {
            cnt = qqbar_roots_fmpq_poly(&compat_g_qctx, res + total, &qsf);
        }
        if (cnt == QQBAR_ERR_COUNT) {
            fprintf(stderr, "qqbar_roots_fmpq_poly failed on sf poly (deg=%llu): ",
                    (unsigned long long)(sf.length - 1));
            compat_fmpz_poly_print(&sf);
            fprintf(stderr, "\n");
        }
        compat_check_ok(cnt != QQBAR_ERR_COUNT, real_only ? "qqbar_roots_fmpq_poly_real_cert" : "qqbar_roots_fmpq_poly");
        total += (slong)cnt;
        if (g.length <= 1) break;
        compat_check_ok(fmpz_poly_set(&compat_g_arena, &rem, &g), "set");
    }
    /* Sort into upstream root order (real descending, then complex by re desc, |im| asc, im desc) */
    for (slong i = 1; i < total; i++) {
        qqbar_t key = res[i];
        slong j = i - 1;
        while (j >= 0 && qqbar_cmp_root_order(&compat_g_qctx, &res[j], &key) > 0) {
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
        compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, res, &q), "qqbar_set_fmpq");
        return;
    }
    slong maxd = deg;
    if (maxd > 6) maxd = 6; /* Keep composed-op product degrees tractable for fast randtest */
    if (mode == 2 && maxd < 2) maxd = 2;
    slong d = (mode == 2) ? (2 + (slong)compat_n_randint(state, (ulong)(maxd - 1)))
                          : (1 + (slong)compat_n_randint(state, (ulong)maxd));
    if (d == 1) {
        BigRat q; compat_fmpq_randtest(&q, state, bits > 0 ? bits : 4);
        compat_check_ok(qqbar_set_fmpq(&compat_g_qctx, res, &q), "qqbar_set_fmpq");
        return;
    }
    slong b = bits > 20 ? 20 : (bits < 2 ? 2 : bits);
    for (int tries = 0; tries < 16; tries++) {
        fmpz_poly_t p = {0};
        compat_check_ok(fmpz_poly_fit_length(&compat_g_arena, &p, (u64)d + 1), "fit");
        for (slong i = 0; i < d; i++) compat_fmpz_randtest(&p.coeffs[i], state, b);
        compat_fmpz_randtest_not_zero(&p.coeffs[d], state, b);
        p.length = (u64)d + 1;
        fmpz_poly_normalise(&p);
        if (p.length <= 1) continue;
        fmpq_poly_t qp = {0};
        compat_fmpq_poly_set_fmpz_poly(&qp, &p);
        qqbar_t roots[16];
        for (int k = 0; k < 16; k++) qqbar_init(&roots[k]);
        ulong cnt = qqbar_roots_fmpq_poly(&compat_g_qctx, roots, &qp);
        if (cnt == QQBAR_ERR_COUNT || cnt == 0) continue;
        slong cands[16]; slong nc = 0;
        for (ulong k = 0; k < cnt; k++) {
            int is_r = (int)qqbar_is_real(&compat_g_qctx, &roots[k]);
            if (mode == 0 || (mode == 1 && is_r) || (mode == 2 && !is_r)) cands[nc++] = (slong)k;
        }
        if (nc > 0) {
            slong pick = cands[compat_n_randint(state, (ulong)nc)];
            compat_check_ok(qqbar_set(&compat_g_qctx, res, &roots[pick]), "qqbar_set");
            return;
        }
    }
    if (mode == 2) compat_check_ok(qqbar_i(&compat_g_qctx, res), "qqbar_i");
    else compat_check_ok(qqbar_sqrt_ui(&compat_g_qctx, res, 2), "qqbar_sqrt_ui");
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
