/* Upstream Calcium C11 compatibility shim:
 * ca, ca_poly, ca_mat.
 */
#include "flint_compat_internal.h"

/* ---- Verified C0 extern declarations ---- */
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

/* ---- Calcium ---- */
#ifndef FLINT_COMPAT_QQBAR_ONLY
#define COMPAT_CA_EXT_CAP   256ULL
#define COMPAT_CA_FIELD_CAP 256ULL
#define COMPAT_CA_ARG_CAP   256ULL

void compat_ca_ctx_init(ca_ctx_t *ctx) {
    compat_g_live_ca_ctxs++;
    CaCtxBufs bufs;
    bufs.exts = (ca_ext_t *)calloc(COMPAT_CA_EXT_CAP, sizeof(ca_ext_t));
    bufs.ext_cap = COMPAT_CA_EXT_CAP;
    bufs.fields = (ca_field_t *)calloc(COMPAT_CA_FIELD_CAP, sizeof(ca_field_t));
    bufs.field_cap = COMPAT_CA_FIELD_CAP;
    bufs.ext_args = (ca_t *)calloc(COMPAT_CA_ARG_CAP, sizeof(ca_t));
    bufs.arg_cap = COMPAT_CA_ARG_CAP;
    if (!bufs.exts || !bufs.fields || !bufs.ext_args) abort();
    compat_check_ok(ca_ctx_init(ctx, &compat_g_pctx, &compat_g_actx, &compat_g_qctx, &bufs), "ca_ctx_init");
}
void compat_ca_ctx_clear(ca_ctx_t *ctx) {
    free(ctx->exts);     ctx->exts = NULL;
    free(ctx->fields);   ctx->fields = NULL;
    free(ctx->ext_args); ctx->ext_args = NULL;
    compat_g_live_ca_ctxs--;
    compat_maybe_reset();
}
void compat_ca_ctx_set_option(ca_ctx_t *ctx, slong i, slong value) {
    ca_ctx_set_option(ctx, (ulong)i, (ulong)value);
}
void compat_ca_init(ca_t *x, ca_ctx_t *ctx) { (void)ctx; compat_g_live_objs++; ca_init(x); }
void compat_ca_clear(ca_t *x, ca_ctx_t *ctx) { (void)x; (void)ctx; compat_g_live_objs--; compat_maybe_reset(); }
void compat_ca_zero(ca_t *res, ca_ctx_t *ctx) { ca_zero(ctx, res); }
void compat_ca_one(ca_t *res, ca_ctx_t *ctx) { ca_one(ctx, res); }
void compat_ca_i(ca_t *res, ca_ctx_t *ctx) { compat_check_ok(ca_i(ctx, res), "ca_i"); }
void compat_ca_pi(ca_t *res, ca_ctx_t *ctx) { compat_check_ok(ca_pi(ctx, res), "ca_pi"); }
void compat_ca_set(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_set(ctx, res, x), "ca_set"); }
void compat_ca_set_si(ca_t *res, slong v, ca_ctx_t *ctx) { compat_check_ok(ca_set_si(ctx, res, v), "ca_set_si"); }
void compat_ca_set_ui(ca_t *res, ulong v, ca_ctx_t *ctx) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v); compat_check_ok(h != BI_OOM, "bi_from_mag1");
    compat_check_ok(ca_set_fmpz(ctx, res, h), "ca_set_fmpz");
}
void compat_ca_set_fmpz(ca_t *res, const u64 *z, ca_ctx_t *ctx) { compat_check_ok(ca_set_fmpz(ctx, res, *z), "ca_set_fmpz"); }
void compat_ca_set_fmpq(ca_t *res, const BigRat *q, ca_ctx_t *ctx) { compat_check_ok(ca_set_fmpq(ctx, res, q), "ca_set_fmpq"); }
void compat_ca_set_qqbar(ca_t *res, const qqbar_t *q, ca_ctx_t *ctx) { compat_check_ok(ca_set_qqbar(ctx, res, q), "ca_set_qqbar"); }
int compat_ca_get_fmpq(BigRat *res, const ca_t *x, ca_ctx_t *ctx) { return (int)ca_get_fmpq(ctx, res, x); }
void compat_ca_get_acb(acb_t *res, const ca_t *x, slong prec, ca_ctx_t *ctx) {
    compat_check_ok(ca_get_acb(ctx, res, x, (ulong)(prec > 1 ? prec : 2)), "ca_get_acb");
}
void compat_ca_neg(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_neg(ctx, res, x), "ca_neg"); }
void compat_ca_add(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { compat_check_ok(ca_add(ctx, res, x, y), "ca_add"); }
void compat_ca_sub(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { compat_check_ok(ca_sub(ctx, res, x, y), "ca_sub"); }
void compat_ca_mul(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { compat_check_ok(ca_mul(ctx, res, x, y), "ca_mul"); }
void compat_ca_sqr(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_sqr(ctx, res, x), "ca_sqr"); }
void compat_ca_inv(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_inv(ctx, res, x), "ca_inv"); }
void compat_ca_div(ca_t *res, const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { compat_check_ok(ca_div(ctx, res, x, y), "ca_div"); }
void compat_ca_add_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { compat_check_ok(ca_add_si(ctx, res, x, v), "ca_add_si"); }
void compat_ca_sub_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { compat_check_ok(ca_sub_si(ctx, res, x, v), "ca_sub_si"); }
void compat_ca_mul_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { compat_check_ok(ca_mul_si(ctx, res, x, v), "ca_mul_si"); }
void compat_ca_div_si(ca_t *res, const ca_t *x, slong v, ca_ctx_t *ctx) { compat_check_ok(ca_div_si(ctx, res, x, v), "ca_div_si"); }
void compat_ca_pow_ui(ca_t *res, const ca_t *x, ulong e, ca_ctx_t *ctx) { compat_check_ok(ca_pow_ui(ctx, res, x, e), "ca_pow_ui"); }
void compat_ca_pow_si(ca_t *res, const ca_t *x, slong e, ca_ctx_t *ctx) { compat_check_ok(ca_pow_si(ctx, res, x, e), "ca_pow_si"); }
void compat_ca_conj(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_conj(ctx, res, x), "ca_conj"); }
void compat_ca_re(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_re(ctx, res, x), "ca_re"); }
void compat_ca_im(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_im(ctx, res, x), "ca_im"); }
void compat_ca_abs(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_abs(ctx, res, x), "ca_abs"); }
void compat_ca_abs2(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_abs2(ctx, res, x), "ca_abs2"); }
void compat_ca_sqrt(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_sqrt(ctx, res, x), "ca_sqrt"); }
void compat_ca_exp(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_exp(ctx, res, x), "ca_exp"); }
void compat_ca_log(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_log(ctx, res, x), "ca_log"); }
void compat_ca_sin(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_sin(ctx, res, x), "ca_sin"); }
void compat_ca_cos(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_cos(ctx, res, x), "ca_cos"); }
void compat_ca_atan(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_atan(ctx, res, x), "ca_atan"); }
void compat_ca_atanh(ca_t *res, const ca_t *x, ca_ctx_t *ctx) { compat_check_ok(ca_atanh(ctx, res, x), "ca_atanh"); }
truth_t compat_ca_check_is_zero(const ca_t *x, ca_ctx_t *ctx) { return ca_check_is_zero(ctx, x); }
truth_t compat_ca_check_is_one(const ca_t *x, ca_ctx_t *ctx) {
    ca_t one; ca_init(&one); ca_one(ctx, &one);
    return ca_check_equal(ctx, x, &one);
}
truth_t compat_ca_check_equal(const ca_t *x, const ca_t *y, ca_ctx_t *ctx) { return ca_check_equal(ctx, x, y); }
void compat_ca_randtest_rational(ca_t *res, compat_rand_s *state, slong bits, ca_ctx_t *ctx) {
    BigRat q; compat_fmpq_randtest(&q, state, bits > 0 ? bits : 4);
    compat_check_ok(ca_set_fmpq(ctx, res, &q), "ca_set_fmpq");
}
void compat_ca_randtest(ca_t *res, compat_rand_s *state, slong depth, slong bits, ca_ctx_t *ctx) {
    if (depth <= 0 || compat_n_randint(state, 3) == 0) {
        compat_ca_randtest_rational(res, state, bits > 10 ? 10 : bits, ctx);
        return;
    }
    ulong c = compat_n_randint(state, 5);
    if (c == 0) {
        compat_check_ok(ca_i(ctx, res), "ca_i");
    } else if (c == 1) {
        slong v = 2 + (slong)compat_n_randint(state, 6);
        ca_t t; ca_init(&t); compat_check_ok(ca_set_si(ctx, &t, v), "set_si");
        compat_check_ok(ca_sqrt(ctx, res, &t), "ca_sqrt");
    } else if (c == 2) {
        compat_check_ok(ca_pi(ctx, res), "ca_pi");
    } else {
        ca_t a, b; ca_init(&a); ca_init(&b);
        compat_ca_randtest(&a, state, depth - 1, bits, ctx);
        compat_ca_randtest(&b, state, depth - 1, bits, ctx);
        if (c == 3) compat_check_ok(ca_add(ctx, res, &a, &b), "ca_add");
        else compat_check_ok(ca_mul(ctx, res, &a, &b), "ca_mul");
    }
}
void compat_ca_print(const ca_t *x, ca_ctx_t *ctx) {
    (void)ctx;
    fprintf(stderr, "<ca field=%llu spec=%llu>", (unsigned long long)x->field_idx, (unsigned long long)x->special);
}

/* ca_poly */
void compat_ca_poly_init(ca_poly_t *p, ca_ctx_t *ctx) { (void)ctx; compat_g_live_objs++; p->coeffs = NULL; p->length = 0; p->alloc = 0; }
void compat_ca_poly_clear(ca_poly_t *p, ca_ctx_t *ctx) { (void)ctx; p->coeffs = NULL; p->length = 0; p->alloc = 0; compat_g_live_objs--; compat_maybe_reset(); }
void compat_ca_poly_zero(ca_poly_t *p, ca_ctx_t *ctx) { ca_poly_zero(ctx, p); }
void compat_ca_poly_one(ca_poly_t *p, ca_ctx_t *ctx) { compat_check_ok(ca_poly_one(ctx, p), "ca_poly_one"); }
void compat_ca_poly_set(ca_poly_t *res, const ca_poly_t *a, ca_ctx_t *ctx) { compat_check_ok(ca_poly_set(ctx, res, a), "ca_poly_set"); }
void compat_ca_poly_add(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    ulong n = a->length > b->length ? a->length : b->length;
    ca_poly_t tmp = {0};
    compat_check_ok(ca_poly_fit_length(ctx, &tmp, n), "fit");
    for (ulong i = 0; i < n; i++) {
        ca_t zero; ca_init(&zero); ca_zero(ctx, &zero);
        const ca_t *ai = i < a->length ? &a->coeffs[i] : &zero;
        const ca_t *bi = i < b->length ? &b->coeffs[i] : &zero;
        compat_check_ok(ca_add(ctx, &tmp.coeffs[i], ai, bi), "ca_add");
    }
    tmp.length = n;
    ca_poly_normalise(ctx, &tmp);
    compat_check_ok(ca_poly_set(ctx, res, &tmp), "ca_poly_set");
}
void compat_ca_poly_sub(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    ulong n = a->length > b->length ? a->length : b->length;
    ca_poly_t tmp = {0};
    compat_check_ok(ca_poly_fit_length(ctx, &tmp, n), "fit");
    for (ulong i = 0; i < n; i++) {
        ca_t zero; ca_init(&zero); ca_zero(ctx, &zero);
        const ca_t *ai = i < a->length ? &a->coeffs[i] : &zero;
        const ca_t *bi = i < b->length ? &b->coeffs[i] : &zero;
        compat_check_ok(ca_sub(ctx, &tmp.coeffs[i], ai, bi), "ca_sub");
    }
    tmp.length = n;
    ca_poly_normalise(ctx, &tmp);
    compat_check_ok(ca_poly_set(ctx, res, &tmp), "ca_poly_set");
}
void compat_ca_poly_mul(ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b, ca_ctx_t *ctx) {
    compat_check_ok(ca_poly_mul(ctx, res, a, b), "ca_poly_mul");
}
void compat_ca_poly_evaluate(ca_t *res, const ca_poly_t *p, const ca_t *x, ca_ctx_t *ctx) {
    compat_check_ok(ca_poly_evaluate(ctx, res, p, x), "ca_poly_evaluate");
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
    compat_check_ok(ca_poly_fit_length(ctx, p, l), "fit");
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
    compat_g_live_objs++;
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
    compat_g_live_objs--; compat_maybe_reset();
}
void compat_ca_mat_zero(ca_mat_t *mat, ca_ctx_t *ctx) { ca_mat_zero(ctx, mat); }
void compat_ca_mat_one(ca_mat_t *mat, ca_ctx_t *ctx) { ca_mat_one(ctx, mat); }
void compat_ca_mat_set(ca_mat_t *res, const ca_mat_t *mat, ca_ctx_t *ctx) { compat_check_ok(ca_mat_set(ctx, res, mat), "ca_mat_set"); }
void compat_ca_mat_dft(ca_mat_t *res, int type, ca_ctx_t *ctx) {
    /* Verified C0 ca_mat_dft: dir < 0 is unnormalized forward, dir > 0 is (1/N) backward. */
    ulong N = res->r;
    if (N == 0) return;
    slong dir = (type == 0 || type == 2) ? -1 : 1;
    compat_check_ok(ca_mat_dft(ctx, res, N, dir), "ca_mat_dft");
    if (type == 2) {
        ca_t cn, sn; ca_init(&cn); ca_init(&sn);
        compat_check_ok(ca_set_si(ctx, &cn, (slong)N), "set_si");
        compat_check_ok(ca_sqrt(ctx, &sn, &cn), "sqrt");
        for (ulong i = 0; i < N * N; i++) compat_check_ok(ca_div(ctx, &res->entries[i], &res->entries[i], &sn), "div");
    } else if (type == 3) {
        ca_t cn, sn; ca_init(&cn); ca_init(&sn);
        compat_check_ok(ca_set_si(ctx, &cn, (slong)N), "set_si");
        compat_check_ok(ca_sqrt(ctx, &sn, &cn), "sqrt");
        for (ulong i = 0; i < N * N; i++) compat_check_ok(ca_mul(ctx, &res->entries[i], &res->entries[i], &sn), "mul");
    }
}
void compat_ca_mat_mul(ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b, ca_ctx_t *ctx) {
    if (res == a || res == b) {
        ca_mat_t tmp; compat_ca_mat_init(&tmp, (slong)a->r, (slong)b->c, ctx);
        compat_check_ok(ca_mat_mul(ctx, &tmp, a, b), "ca_mat_mul");
        compat_check_ok(ca_mat_set(ctx, res, &tmp), "ca_mat_set");
        compat_ca_mat_clear(&tmp, ctx);
    } else {
        compat_check_ok(ca_mat_mul(ctx, res, a, b), "ca_mat_mul");
    }
}
void compat_ca_mat_sub(ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b, ca_ctx_t *ctx) { compat_check_ok(ca_mat_sub(ctx, res, a, b), "ca_mat_sub"); }
void compat_ca_mat_trace(ca_t *res, const ca_mat_t *mat, ca_ctx_t *ctx) { compat_check_ok(ca_mat_trace(ctx, res, mat), "ca_mat_trace"); }
void compat_ca_mat_det(ca_t *det, const ca_mat_t *mat, ca_ctx_t *ctx) { compat_check_ok(ca_mat_det(ctx, det, mat), "ca_mat_det"); }
void compat_ca_mat_charpoly(ca_poly_t *cp, const ca_mat_t *mat, ca_ctx_t *ctx) { compat_check_ok(ca_mat_charpoly(ctx, cp, mat), "ca_mat_charpoly"); }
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
            compat_check_ok(ca_mat_mul(ctx, &tmp, &acc, x), "ca_mat_mul");
            compat_check_ok(ca_mat_set(ctx, &acc, &tmp), "ca_mat_set");
        }
        for (ulong i = 0; i < n; i++) {
            compat_check_ok(ca_add(ctx, &acc.entries[i * n + i], &acc.entries[i * n + i], &poly->coeffs[k]), "ca_add");
        }
    }
    compat_check_ok(ca_mat_set(ctx, res, &acc), "ca_mat_set");
    compat_ca_mat_clear(&acc, ctx);
    compat_ca_mat_clear(&tmp, ctx);
}
void compat_ca_mat_print(const ca_mat_t *mat, ca_ctx_t *ctx) {
    (void)ctx; fprintf(stderr, "<ca_mat %llu x %llu>", (unsigned long long)mat->r, (unsigned long long)mat->c);
}
#endif /* FLINT_COMPAT_QQBAR_ONLY */
