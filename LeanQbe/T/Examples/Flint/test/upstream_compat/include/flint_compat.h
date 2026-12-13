/* Upstream FLINT 3 / Arb / QQbar / Calcium C11 compatibility shim header.
 * Maps upstream 1-element array typedefs and void-returning APIs onto
 * LeanQbe's verified zero-malloc explicit-context C0 library.
 */
#ifndef LEANQBE_FLINT_COMPAT_H
#define LEANQBE_FLINT_COMPAT_H

#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t ulong;
typedef int64_t slong;
typedef ulong flint_bitcnt_t;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;
typedef uint8_t u8;

#define WORD(x) ((slong)(x))
#define UWORD(x) ((ulong)(x))
#define WORD_MAX INT64_MAX
#define WORD_MIN INT64_MIN
#define UWORD_MAX UINT64_MAX
#define FLINT_BITS 64
#define FLINT_D_BITS 53

#define FLINT_MIN(a, b) ((a) < (b) ? (a) : (b))
#define FLINT_MAX(a, b) ((a) > (b) ? (a) : (b))
#define FLINT_ABS(x) _Generic((x), \
    float: fabsf((float)(x)), \
    double: fabs((double)(x)), \
    default: ((slong)(x) < 0 ? (slong)(0ULL - (ulong)(slong)(x)) : (slong)(x)))
#define FLINT_SGN(x) ((x) > 0 ? 1 : ((x) < 0 ? -1 : 0))
#define FLINT_SWAP(T, x, y) do { T _t = (x); (x) = (y); (y) = _t; } while (0)
#define FLINT_SET_BUT_UNUSED(x) x
#define FLINT_ASSERT(x) do { if (!(x)) { fprintf(stderr, "FLINT_ASSERT failed: %s\n", #x); abort(); } } while (0)
#define flint_set_num_threads(n) do { (void)(n); } while (0)

typedef ulong truth_t;
#define T_TRUE    0ULL
#define T_FALSE   1ULL
#define T_UNKNOWN 2ULL

#define MAG_BITS        30
#define MAG_CHECK_BITS(x) do { (void)(x); } while (0);

#define ARB_STR_MORE      1UL
#define ARB_STR_NO_RADIUS 2UL
#define ARB_STR_CONDENSE  16UL
#define ARF_PREC_ADD(a, b) ((a) == ARF_PREC_EXACT ? ARF_PREC_EXACT : (a) + (b))

#define ARF_RND_DOWN   0
#define ARF_RND_UP     1
#define ARF_RND_FLOOR  2
#define ARF_RND_CEIL   3
#define ARF_RND_NEAR   4
#define ARF_PREC_EXACT WORD_MAX
typedef int arf_rnd_t;

#define QQBAR_DEFAULT_PREC     128
#define QQBAR_ROOTS_IRREDUCIBLE 1
#define QQBAR_ROOTS_UNSORTED    2

#define CA_OPT_VIETA_LIMIT     0
#define CA_OPT_PREC_LIMIT      1
#define CA_OPT_TRIG_FORM       2
#define CA_TRIG_EXPONENTIAL    0
#define CA_TRIG_DIRECT         1

/* Deterministic PRNG state matching upstream flint_rand_t[1] convention. */
typedef struct {
    uint64_t s[2];
} flint_rand_struct;
typedef flint_rand_struct flint_rand_t[1];

/* ---- Layout-identical structs matching LeanQbe verified C0 headers ---- */
typedef uint64_t fmpz;
typedef fmpz fmpz_t[1];

typedef struct {
    uint64_t num;
    uint64_t den;
} fmpq_struct;
typedef fmpq_struct fmpq_t[1];

typedef struct {
    ulong man;
    slong exp;
} mag_struct;
typedef mag_struct mag_t[1];
typedef mag_struct *mag_ptr;
typedef const mag_struct *mag_srcptr;

typedef struct {
    ulong mant;
    slong exp;
    ulong special;
} arf_struct;
typedef arf_struct arf_t[1];
typedef arf_struct *arf_ptr;
typedef const arf_struct *arf_srcptr;

typedef struct {
    arf_struct mid;
    mag_struct rad;
} arb_struct;
typedef arb_struct arb_t[1];
typedef arb_struct *arb_ptr;
typedef const arb_struct *arb_srcptr;

typedef struct {
    arb_struct real;
    arb_struct imag;
} acb_struct;
typedef acb_struct acb_t[1];
typedef acb_struct *acb_ptr;
typedef const acb_struct *acb_srcptr;

typedef struct {
    uint64_t *coeffs;
    uint64_t length;
    uint64_t alloc;
} fmpz_poly_struct;
typedef fmpz_poly_struct fmpz_poly_t[1];

typedef struct {
    uint64_t *coeffs;
    uint64_t den;
    uint64_t length;
    uint64_t alloc;
} fmpq_poly_struct;
typedef fmpq_poly_struct fmpq_poly_t[1];

typedef struct {
    fmpq_struct *entries;
    uint64_t r;
    uint64_t c;
} fmpq_mat_struct;
typedef fmpq_mat_struct fmpq_mat_t[1];

typedef struct {
    uint64_t *coeffs;
    uint32_t *exps;
    uint64_t length;
    uint64_t alloc;
    uint64_t nvars;
} fmpz_mpoly_struct;
typedef fmpz_mpoly_struct fmpz_mpoly_t[1];

typedef struct {
    fmpz_mpoly_struct num;
    fmpz_mpoly_struct den;
} fmpz_mpoly_q_struct;
typedef fmpz_mpoly_q_struct fmpz_mpoly_q_t[1];

typedef enum {
    ORD_LEX = 0,
    ORD_DEGLEX = 1,
    ORD_DEGREVLEX = 2
} ordering_t;

typedef struct {
    slong nvars;
    ordering_t ord;
} fmpz_mpoly_ctx_struct;
typedef fmpz_mpoly_ctx_struct fmpz_mpoly_ctx_t[1];

typedef struct {
    fmpz_poly_struct poly;
    acb_struct enclosure;
} qqbar_struct;
typedef qqbar_struct qqbar_t[1];
typedef qqbar_struct *qqbar_ptr;
typedef const qqbar_struct *qqbar_srcptr;

typedef struct {
    ulong field_idx;
    ulong special;
    fmpq_struct q;
    fmpq_poly_struct nf;
    fmpz_mpoly_q_struct mq;
} ca_struct;
typedef ca_struct ca_t[1];
typedef ca_struct *ca_ptr;
typedef const ca_struct *ca_srcptr;

typedef struct {
    void *poly;
    void *arb;
    void *qctx;
    void *exts;
    ulong ext_len;
    ulong ext_cap;
    void *fields;
    ulong field_len;
    ulong field_cap;
    void *ext_args;
    ulong arg_len;
    ulong arg_cap;
    ulong prec_limit;
    ulong vieta_limit;
    ulong trig_form;
} ca_ctx_struct;
typedef ca_ctx_struct ca_ctx_t[1];

typedef struct {
    ca_struct *coeffs;
    ulong length;
    ulong alloc;
} ca_poly_struct;
typedef ca_poly_struct ca_poly_t[1];

typedef struct {
    ca_struct *entries;
    ulong r;
    ulong c;
} ca_mat_struct;
typedef ca_mat_struct ca_mat_t[1];

/* ---- Field accessor macros ---- */
#define fmpq_numref(q) (&((q)->num))
#define fmpq_denref(q) (&((q)->den))
#define arb_midref(x)  (&((x)->mid))
#define arb_radref(x)  (&((x)->rad))
#define acb_realref(z) (&((z)->real))
#define acb_imagref(z) (&((z)->imag))
#define QQBAR_POLY(x)      (&((x)->poly))
#define QQBAR_ENCLOSURE(x) (&((x)->enclosure))
#define qqbar_poly(x)      (&((x)->poly))
#define qqbar_enclosure(x) (&((x)->enclosure))
#define fmpq_mat_entry(mat, i, j) (&((mat)->entries[(ulong)(i) * (mat)->c + (ulong)(j)]))
#define fmpq_mat_nrows(mat) ((slong)((mat)->r))
#define fmpq_mat_ncols(mat) ((slong)((mat)->c))
#define ca_mat_entry(mat, i, j) (&((mat)->entries[(ulong)(i) * (mat)->c + (ulong)(j)]))
#define ca_mat_nrows(mat) ((slong)((mat)->r))
#define ca_mat_ncols(mat) ((slong)((mat)->c))
#define CA_FMPQ_NUMREF(x) (&((x)->q.num))
#define CA_FMPQ_DENREF(x) (&((x)->q.den))

/* ---- Harness lifecycle & PRNG ---- */
void flint_compat_init(void);
void flint_compat_cleanup(void);
double flint_test_multiplier(void);
int compat_flint_printf(const char *fmt, ...);
void compat_flint_abort(void);
void compat_flint_rand_init(flint_rand_t state);
void compat_flint_rand_clear(flint_rand_t state);
ulong compat_n_randlimb(flint_rand_t state);
ulong compat_n_randint(flint_rand_t state, ulong limit);
ulong compat_n_randbits(flint_rand_t state, unsigned int bits);
ulong compat_n_randtest(flint_rand_t state);
ulong compat_n_randtest_bits(flint_rand_t state, int bits);
ulong compat_n_randtest_not_zero(flint_rand_t state);
ulong compat_n_gcd(ulong x, ulong y);
int compat_n_moebius_mu(ulong n);
slong compat_z_randtest(flint_rand_t state);
void *compat_flint_malloc(size_t size);
void *compat_flint_calloc(size_t num, size_t size);
void compat_flint_free(void *ptr);

#define flint_printf compat_flint_printf
#define flint_abort compat_flint_abort
#define flint_rand_init compat_flint_rand_init
#define flint_rand_clear compat_flint_rand_clear
#define flint_randinit compat_flint_rand_init
#define flint_randclear compat_flint_rand_clear
#define n_randlimb compat_n_randlimb
#define n_randint compat_n_randint
#define n_randbits compat_n_randbits
#define n_randtest compat_n_randtest
#define n_randtest_bits compat_n_randtest_bits
#define n_randtest_not_zero compat_n_randtest_not_zero
#define n_gcd compat_n_gcd
#define n_moebius_mu compat_n_moebius_mu
#define z_randtest compat_z_randtest
#define flint_malloc compat_flint_malloc
#define flint_calloc compat_flint_calloc
#define flint_free compat_flint_free

/* ---- fmpz ---- */
void compat_fmpz_init(fmpz_t x);
void compat_fmpz_clear(fmpz_t x);
void compat_fmpz_zero(fmpz_t x);
void compat_fmpz_one(fmpz_t x);
void compat_fmpz_set(fmpz_t res, const fmpz_t x);
void compat_fmpz_set_si(fmpz_t res, slong v);
void compat_fmpz_set_ui(fmpz_t res, ulong v);
slong compat_fmpz_get_si(const fmpz_t x);
int compat_fmpz_is_zero(const fmpz_t x);
int compat_fmpz_is_one(const fmpz_t x);
int compat_fmpz_equal(const fmpz_t a, const fmpz_t b);
int compat_fmpz_equal_si(const fmpz_t a, slong b);
int compat_fmpz_cmp(const fmpz_t a, const fmpz_t b);
int compat_fmpz_sgn(const fmpz_t a);
void compat_fmpz_neg(fmpz_t res, const fmpz_t a);
void compat_fmpz_abs(fmpz_t res, const fmpz_t a);
void compat_fmpz_add(fmpz_t res, const fmpz_t a, const fmpz_t b);
void compat_fmpz_add_ui(fmpz_t res, const fmpz_t a, ulong b);
void compat_fmpz_sub(fmpz_t res, const fmpz_t a, const fmpz_t b);
void compat_fmpz_sub_ui(fmpz_t res, const fmpz_t a, ulong b);
void compat_fmpz_mul(fmpz_t res, const fmpz_t a, const fmpz_t b);
void compat_fmpz_mul_si(fmpz_t res, const fmpz_t a, slong b);
void compat_fmpz_mul_ui(fmpz_t res, const fmpz_t a, ulong b);
void compat_fmpz_gcd(fmpz_t res, const fmpz_t a, const fmpz_t b);
void compat_fmpz_divexact(fmpz_t res, const fmpz_t a, const fmpz_t b);
void compat_fmpz_randtest(fmpz_t f, flint_rand_t state, slong bits);
void compat_fmpz_randtest_not_zero(fmpz_t f, flint_rand_t state, slong bits);
void compat_fmpz_randtest_unsigned(fmpz_t f, flint_rand_t state, slong bits);
void compat_fmpz_print(const fmpz_t x);

#define fmpz_init compat_fmpz_init
#define fmpz_clear compat_fmpz_clear
#define fmpz_zero compat_fmpz_zero
#define fmpz_one compat_fmpz_one
#define fmpz_set compat_fmpz_set
#define fmpz_set_si compat_fmpz_set_si
#define fmpz_set_ui compat_fmpz_set_ui
#define fmpz_get_si compat_fmpz_get_si
#define fmpz_is_zero compat_fmpz_is_zero
#define fmpz_is_one compat_fmpz_is_one
#define fmpz_equal compat_fmpz_equal
#define fmpz_equal_si compat_fmpz_equal_si
#define fmpz_cmp compat_fmpz_cmp
#define fmpz_sgn compat_fmpz_sgn
#define fmpz_neg compat_fmpz_neg
#define fmpz_abs compat_fmpz_abs
#define fmpz_add compat_fmpz_add
#define fmpz_add_ui compat_fmpz_add_ui
#define fmpz_sub compat_fmpz_sub
#define fmpz_sub_ui compat_fmpz_sub_ui
#define fmpz_mul compat_fmpz_mul
#define fmpz_mul_si compat_fmpz_mul_si
#define fmpz_mul_ui compat_fmpz_mul_ui
#define fmpz_gcd compat_fmpz_gcd
#define fmpz_divexact compat_fmpz_divexact
#define fmpz_randtest compat_fmpz_randtest
#define fmpz_randtest_not_zero compat_fmpz_randtest_not_zero
#define fmpz_randtest_unsigned compat_fmpz_randtest_unsigned
#define fmpz_print compat_fmpz_print

/* ---- fmpq ---- */
void compat_fmpq_init(fmpq_t x);
void compat_fmpq_clear(fmpq_t x);
void compat_fmpq_zero(fmpq_t x);
void compat_fmpq_one(fmpq_t x);
void compat_fmpq_set(fmpq_t res, const fmpq_t x);
void compat_fmpq_set_si(fmpq_t res, slong p, ulong q);
void compat_fmpq_set_fmpz_frac(fmpq_t res, const fmpz_t p, const fmpz_t q);
int compat_fmpq_is_zero(const fmpq_t x);
int compat_fmpq_is_one(const fmpq_t x);
int compat_fmpq_equal(const fmpq_t a, const fmpq_t b);
int compat_fmpq_cmp(const fmpq_t a, const fmpq_t b);
void compat_fmpq_neg(fmpq_t res, const fmpq_t a);
void compat_fmpq_add(fmpq_t res, const fmpq_t a, const fmpq_t b);
void compat_fmpq_add_fmpz(fmpq_t res, const fmpq_t a, const fmpz_t b);
void compat_fmpq_sub(fmpq_t res, const fmpq_t a, const fmpq_t b);
void compat_fmpq_mul(fmpq_t res, const fmpq_t a, const fmpq_t b);
void compat_fmpq_div(fmpq_t res, const fmpq_t a, const fmpq_t b);
void compat_fmpq_inv(fmpq_t res, const fmpq_t a);
void compat_fmpq_canonicalise(fmpq_t res);
void compat_fmpq_randtest(fmpq_t res, flint_rand_t state, slong bits);
void compat_fmpq_randtest_not_zero(fmpq_t res, flint_rand_t state, slong bits);
void compat_fmpq_print(const fmpq_t x);

#define fmpq_init compat_fmpq_init
#define fmpq_clear compat_fmpq_clear
#define fmpq_zero compat_fmpq_zero
#define fmpq_one compat_fmpq_one
#define fmpq_set compat_fmpq_set
#define fmpq_set_si compat_fmpq_set_si
#define fmpq_set_fmpz_frac compat_fmpq_set_fmpz_frac
#define fmpq_is_zero compat_fmpq_is_zero
#define fmpq_is_one compat_fmpq_is_one
#define fmpq_equal compat_fmpq_equal
#define fmpq_cmp compat_fmpq_cmp
#define fmpq_neg compat_fmpq_neg
#define fmpq_add compat_fmpq_add
#define fmpq_add_fmpz compat_fmpq_add_fmpz
#define fmpq_sub compat_fmpq_sub
#define fmpq_mul compat_fmpq_mul
#define fmpq_div compat_fmpq_div
#define fmpq_inv compat_fmpq_inv
#define fmpq_canonicalise compat_fmpq_canonicalise
#define fmpq_randtest compat_fmpq_randtest
#define fmpq_randtest_not_zero compat_fmpq_randtest_not_zero
#define fmpq_print compat_fmpq_print

/* ---- mag ---- */
void compat_mag_init(mag_t x);
void compat_mag_clear(mag_t x);
void compat_mag_zero(mag_t x);
void compat_mag_one(mag_t x);
void compat_mag_inf(mag_t x);
int compat_mag_is_zero(const mag_t x);
int compat_mag_is_inf(const mag_t x);
int compat_mag_is_finite(const mag_t x);
void compat_mag_set(mag_t res, const mag_t x);
void compat_mag_set_ui(mag_t res, ulong x);
void compat_mag_set_ui_2exp_si(mag_t res, ulong x, slong e);
void compat_mag_set_ui_lower(mag_t res, ulong x);
void compat_mag_set_d(mag_t res, double x);
int compat_mag_cmp(const mag_t x, const mag_t y);
int compat_mag_equal(const mag_t x, const mag_t y);
void compat_mag_get_fmpq(fmpq_t res, const mag_t x);
int compat_mag_cmp_2exp_si(const mag_t x, slong e);
void compat_mag_max(mag_t z, const mag_t x, const mag_t y);
void compat_mag_min(mag_t z, const mag_t x, const mag_t y);
void compat_mag_mul_2exp_si(mag_t z, const mag_t x, slong e);
void compat_mag_add(mag_t z, const mag_t x, const mag_t y);
void compat_mag_add_lower(mag_t z, const mag_t x, const mag_t y);
void compat_mag_add_ui_2exp_si(mag_t z, const mag_t x, ulong c, slong e);
void compat_mag_sub_lower(mag_t z, const mag_t x, const mag_t y);
void compat_mag_mul(mag_t z, const mag_t x, const mag_t y);
void compat_mag_mul_lower(mag_t z, const mag_t x, const mag_t y);
void compat_mag_mul_ui(mag_t z, const mag_t x, ulong y);
void compat_mag_div(mag_t z, const mag_t x, const mag_t y);
void compat_mag_div_lower(mag_t z, const mag_t x, const mag_t y);
void compat_mag_sqrt(mag_t z, const mag_t x);
void compat_mag_pow_ui(mag_t z, const mag_t x, ulong e);
void compat_mag_geom_series(mag_t res, const mag_t x, ulong n);
void compat_mag_randtest(mag_t x, flint_rand_t state, slong expbits);
void compat_mag_randtest_special(mag_t x, flint_rand_t state, slong expbits);
void compat_mag_print(const mag_t x);
void compat_mag_printd(const mag_t x, slong d);

#define mag_init compat_mag_init
#define mag_clear compat_mag_clear
#define mag_zero compat_mag_zero
#define mag_one compat_mag_one
#define mag_inf compat_mag_inf
#define mag_is_zero compat_mag_is_zero
#define mag_is_inf compat_mag_is_inf
#define mag_is_finite compat_mag_is_finite
#define mag_set compat_mag_set
#define mag_set_ui compat_mag_set_ui
#define mag_set_ui_2exp_si compat_mag_set_ui_2exp_si
#define mag_set_ui_lower compat_mag_set_ui_lower
#define mag_set_d compat_mag_set_d
#define mag_cmp compat_mag_cmp
#define mag_equal compat_mag_equal
#define mag_get_fmpq compat_mag_get_fmpq
#define mag_cmp_2exp_si compat_mag_cmp_2exp_si
#define mag_max compat_mag_max
#define mag_min compat_mag_min
#define mag_mul_2exp_si compat_mag_mul_2exp_si
#define mag_add compat_mag_add
#define mag_add_lower compat_mag_add_lower
#define mag_add_ui_2exp_si compat_mag_add_ui_2exp_si
#define mag_sub_lower compat_mag_sub_lower
#define mag_mul compat_mag_mul
#define mag_mul_lower compat_mag_mul_lower
#define mag_mul_ui compat_mag_mul_ui
#define mag_div compat_mag_div
#define mag_div_lower compat_mag_div_lower
#define mag_sqrt compat_mag_sqrt
#define mag_pow_ui compat_mag_pow_ui
#define mag_geom_series compat_mag_geom_series
#define mag_randtest compat_mag_randtest
#define mag_randtest_special compat_mag_randtest_special
#define mag_print compat_mag_print
#define mag_printd compat_mag_printd

/* ---- arf ---- */
void compat_arf_init(arf_t x);
void compat_arf_clear(arf_t x);
void compat_arf_zero(arf_t x);
void compat_arf_one(arf_t x);
void compat_arf_pos_inf(arf_t x);
void compat_arf_neg_inf(arf_t x);
void compat_arf_nan(arf_t x);
int compat_arf_is_zero(const arf_t x);
int compat_arf_is_one(const arf_t x);
int compat_arf_is_finite(const arf_t x);
int compat_arf_is_nan(const arf_t x);
int compat_arf_is_pos_inf(const arf_t x);
int compat_arf_is_neg_inf(const arf_t x);
int compat_arf_is_inf(const arf_t x);
int compat_arf_sgn(const arf_t x);
void compat_arf_set(arf_t res, const arf_t x);
void compat_arf_neg(arf_t res, const arf_t x);
void compat_arf_abs(arf_t res, const arf_t x);
void compat_arf_set_si(arf_t res, slong v);
void compat_arf_set_ui(arf_t res, ulong v);
void compat_arf_set_fmpz(arf_t res, const fmpz_t z);
void compat_arf_set_fmpz_2exp(arf_t res, const fmpz_t z, const fmpz_t e);
void compat_arf_set_mag(arf_t res, const mag_t m);
void compat_arf_get_mag(mag_t res, const arf_t x);
void compat_arf_get_mag_lower(mag_t res, const arf_t x);
void compat_arf_get_fmpq(fmpq_t res, const arf_t x);
int compat_arf_cmp(const arf_t x, const arf_t y);
int compat_arf_cmpabs(const arf_t x, const arf_t y);
int compat_arf_cmpabs_mag(const arf_t x, const mag_t m);
int compat_arf_equal(const arf_t x, const arf_t y);
void compat_arf_mul_2exp_si(arf_t y, const arf_t x, slong e);
int compat_arf_add(arf_t res, const arf_t x, const arf_t y, slong prec, arf_rnd_t rnd);
int compat_arf_sub(arf_t res, const arf_t x, const arf_t y, slong prec, arf_rnd_t rnd);
int compat_arf_mul(arf_t res, const arf_t x, const arf_t y, slong prec, arf_rnd_t rnd);
int compat_arf_mul_ui(arf_t res, const arf_t x, ulong y, slong prec, arf_rnd_t rnd);
int compat_arf_div(arf_t res, const arf_t x, const arf_t y, slong prec, arf_rnd_t rnd);
int compat_arf_sqrt(arf_t res, const arf_t x, slong prec, arf_rnd_t rnd);
void compat_arf_randtest(arf_t x, flint_rand_t state, slong bits, slong mag_bits);
void compat_arf_randtest_special(arf_t x, flint_rand_t state, slong bits, slong mag_bits);
void compat_arf_print(const arf_t x);
void compat_arf_printd(const arf_t x, slong d);

#define arf_init compat_arf_init
#define arf_clear compat_arf_clear
#define arf_zero compat_arf_zero
#define arf_one compat_arf_one
#define arf_pos_inf compat_arf_pos_inf
#define arf_neg_inf compat_arf_neg_inf
#define arf_nan compat_arf_nan
#define arf_is_zero compat_arf_is_zero
#define arf_is_one compat_arf_is_one
#define arf_is_finite compat_arf_is_finite
#define arf_is_nan compat_arf_is_nan
#define arf_is_pos_inf compat_arf_is_pos_inf
#define arf_is_neg_inf compat_arf_is_neg_inf
#define arf_is_inf compat_arf_is_inf
#define arf_sgn compat_arf_sgn
#define arf_set compat_arf_set
#define arf_neg compat_arf_neg
#define arf_abs compat_arf_abs
#define arf_set_si compat_arf_set_si
#define arf_set_ui compat_arf_set_ui
#define arf_set_fmpz compat_arf_set_fmpz
#define arf_set_fmpz_2exp compat_arf_set_fmpz_2exp
#define arf_set_mag compat_arf_set_mag
#define arf_get_mag compat_arf_get_mag
#define arf_get_mag_lower compat_arf_get_mag_lower
#define arf_get_fmpq compat_arf_get_fmpq
#define arf_cmp compat_arf_cmp
#define arf_cmpabs compat_arf_cmpabs
#define arf_cmpabs_mag compat_arf_cmpabs_mag
#define arf_equal compat_arf_equal
#define arf_mul_2exp_si compat_arf_mul_2exp_si
#define arf_add compat_arf_add
#define arf_sub compat_arf_sub
#define arf_mul compat_arf_mul
#define arf_mul_ui compat_arf_mul_ui
#define arf_div compat_arf_div
#define arf_sqrt compat_arf_sqrt
#define arf_randtest compat_arf_randtest
#define arf_randtest_special compat_arf_randtest_special
#define arf_print compat_arf_print
#define arf_printd compat_arf_printd

/* ---- arb ---- */
void compat_arb_init(arb_t x);
void compat_arb_clear(arb_t x);
void compat_arb_zero(arb_t x);
void compat_arb_one(arb_t x);
void compat_arb_indeterminate(arb_t x);
int compat_arb_is_finite(const arb_t x);
int compat_arb_is_zero(const arb_t x);
int compat_arb_is_nonzero(const arb_t x);
int compat_arb_is_positive(const arb_t x);
int compat_arb_is_negative(const arb_t x);
int compat_arb_contains_zero(const arb_t x);
void compat_arb_set(arb_t res, const arb_t x);
void compat_arb_set_si(arb_t res, slong v);
void compat_arb_set_ui(arb_t res, ulong v);
void compat_arb_set_fmpz(arb_t res, const fmpz_t z);
void compat_arb_set_fmpq(arb_t res, const fmpq_t q, slong prec);
void compat_arb_set_round(arb_t res, const arb_t x, slong prec);
void compat_arb_neg(arb_t res, const arb_t x);
void compat_arb_abs(arb_t res, const arb_t x);
void compat_arb_add_error_mag(arb_t x, const mag_t err);
void compat_arb_mul_2exp_si(arb_t res, const arb_t x, slong e);
void compat_arb_add(arb_t res, const arb_t x, const arb_t y, slong prec);
void compat_arb_add_si(arb_t res, const arb_t x, slong y, slong prec);
void compat_arb_add_ui(arb_t res, const arb_t x, ulong y, slong prec);
void compat_arb_sub(arb_t res, const arb_t x, const arb_t y, slong prec);
void compat_arb_sub_si(arb_t res, const arb_t x, slong y, slong prec);
void compat_arb_sub_ui(arb_t res, const arb_t x, ulong y, slong prec);
void compat_arb_mul(arb_t res, const arb_t x, const arb_t y, slong prec);
void compat_arb_sqr(arb_t res, const arb_t x, slong prec);
void compat_arb_mul_si(arb_t res, const arb_t x, slong c, slong prec);
void compat_arb_mul_ui(arb_t res, const arb_t x, ulong c, slong prec);
void compat_arb_div(arb_t res, const arb_t x, const arb_t y, slong prec);
void compat_arb_div_si(arb_t res, const arb_t x, slong c, slong prec);
void compat_arb_div_ui(arb_t res, const arb_t x, ulong c, slong prec);
void compat_arb_inv(arb_t res, const arb_t x, slong prec);
void compat_arb_sqrt(arb_t res, const arb_t x, slong prec);
void compat_arb_pow_ui(arb_t res, const arb_t x, ulong e, slong prec);
void compat_arb_hypot(arb_t res, const arb_t x, const arb_t y, slong prec);
void compat_arb_atan(arb_t res, const arb_t x, slong prec);
void compat_arb_atanh(arb_t res, const arb_t x, slong prec);
void compat_arb_const_pi(arb_t res, slong prec);
void compat_arb_const_log2(arb_t res, slong prec);
void compat_arb_exp(arb_t res, const arb_t x, slong prec);
void compat_arb_log(arb_t res, const arb_t x, slong prec);
void compat_arb_sin_cos(arb_t s, arb_t c, const arb_t x, slong prec);
void compat_arb_sin(arb_t s, const arb_t x, slong prec);
void compat_arb_cos(arb_t c, const arb_t x, slong prec);
int compat_arb_overlaps(const arb_t x, const arb_t y);
int compat_arb_equal(const arb_t x, const arb_t y);
int compat_arb_contains(const arb_t x, const arb_t y);
int compat_arb_contains_fmpq(const arb_t x, const fmpq_t y);
void compat_arb_get_rand_fmpq(fmpq_t q, flint_rand_t state, const arb_t x, slong bits);
void compat_arb_addmul(arb_t z, const arb_t x, const arb_t y, slong prec);
void compat_arb_randtest_special(arb_t x, flint_rand_t state, slong prec, slong mag_bits);
int compat_arb_gt(const arb_t x, const arb_t y);
int compat_arb_lt(const arb_t x, const arb_t y);
int compat_arb_get_unique_fmpz(fmpz_t z, const arb_t x);
slong compat_arb_rel_accuracy_bits(const arb_t x);
void compat_arb_randtest(arb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_arb_randtest_exact(arb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_arb_randtest_wide(arb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_arb_randtest_precise(arb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_arb_print(const arb_t x);
void compat_arb_printd(const arb_t x, slong d);
void compat_arb_printn(const arb_t x, slong d, ulong flags);

#define arb_init compat_arb_init
#define arb_clear compat_arb_clear
#define arb_zero compat_arb_zero
#define arb_one compat_arb_one
#define arb_indeterminate compat_arb_indeterminate
#define arb_is_finite compat_arb_is_finite
#define arb_is_zero compat_arb_is_zero
#define arb_is_nonzero compat_arb_is_nonzero
#define arb_is_positive compat_arb_is_positive
#define arb_is_negative compat_arb_is_negative
#define arb_contains_zero compat_arb_contains_zero
#define arb_set compat_arb_set
#define arb_set_si compat_arb_set_si
#define arb_set_ui compat_arb_set_ui
#define arb_set_fmpz compat_arb_set_fmpz
#define arb_set_fmpq compat_arb_set_fmpq
#define arb_set_round compat_arb_set_round
#define arb_neg compat_arb_neg
#define arb_abs compat_arb_abs
#define arb_add_error_mag compat_arb_add_error_mag
#define arb_mul_2exp_si compat_arb_mul_2exp_si
#define arb_add compat_arb_add
#define arb_add_si compat_arb_add_si
#define arb_add_ui compat_arb_add_ui
#define arb_sub compat_arb_sub
#define arb_sub_si compat_arb_sub_si
#define arb_sub_ui compat_arb_sub_ui
#define arb_mul compat_arb_mul
#define arb_sqr compat_arb_sqr
#define arb_mul_si compat_arb_mul_si
#define arb_mul_ui compat_arb_mul_ui
#define arb_div compat_arb_div
#define arb_div_si compat_arb_div_si
#define arb_div_ui compat_arb_div_ui
#define arb_inv compat_arb_inv
#define arb_sqrt compat_arb_sqrt
#define arb_pow_ui compat_arb_pow_ui
#define arb_hypot compat_arb_hypot
#define arb_atan compat_arb_atan
#define arb_atanh compat_arb_atanh
#define arb_const_pi compat_arb_const_pi
#define arb_const_log2 compat_arb_const_log2
#define arb_exp compat_arb_exp
#define arb_log compat_arb_log
#define arb_sin_cos compat_arb_sin_cos
#define arb_sin compat_arb_sin
#define arb_cos compat_arb_cos
#define arb_overlaps compat_arb_overlaps
#define arb_equal compat_arb_equal
#define arb_contains compat_arb_contains
#define arb_contains_fmpq compat_arb_contains_fmpq
#define arb_get_rand_fmpq compat_arb_get_rand_fmpq
#define arb_addmul compat_arb_addmul
#define arb_randtest_special compat_arb_randtest_special
#define arb_gt compat_arb_gt
#define arb_lt compat_arb_lt
#define arb_get_unique_fmpz compat_arb_get_unique_fmpz
#define arb_rel_accuracy_bits compat_arb_rel_accuracy_bits
#define arb_randtest compat_arb_randtest
#define arb_randtest_exact compat_arb_randtest_exact
#define arb_randtest_wide compat_arb_randtest_wide
#define arb_randtest_precise compat_arb_randtest_precise
#define arb_print compat_arb_print
#define arb_printd compat_arb_printd
#define arb_printn compat_arb_printn

/* ---- acb ---- */
void compat_acb_init(acb_t z);
void compat_acb_clear(acb_t z);
void compat_acb_zero(acb_t z);
void compat_acb_one(acb_t z);
void compat_acb_onei(acb_t z);
void compat_acb_indeterminate(acb_t z);
int compat_acb_is_finite(const acb_t z);
int compat_acb_is_zero(const acb_t z);
int compat_acb_is_real(const acb_t z);
int compat_acb_contains_zero(const acb_t z);
int compat_acb_overlaps(const acb_t x, const acb_t y);
int compat_acb_equal(const acb_t x, const acb_t y);
int compat_acb_contains(const acb_t x, const acb_t y);
void compat_acb_randtest_special(acb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_acb_set(acb_t res, const acb_t z);
void compat_acb_set_arb(acb_t res, const arb_t x);
void compat_acb_set_si(acb_t res, slong v);
void compat_acb_set_fmpq(acb_t res, const fmpq_t q, slong prec);
void compat_acb_set_round(acb_t res, const acb_t z, slong prec);
void compat_acb_neg(acb_t res, const acb_t z);
void compat_acb_conj(acb_t res, const acb_t z);
void compat_acb_add(acb_t res, const acb_t x, const acb_t y, slong prec);
void compat_acb_sub(acb_t res, const acb_t x, const acb_t y, slong prec);
void compat_acb_mul(acb_t res, const acb_t x, const acb_t y, slong prec);
void compat_acb_mul_arb(acb_t res, const acb_t x, const arb_t c, slong prec);
void compat_acb_inv(acb_t res, const acb_t z, slong prec);
void compat_acb_div(acb_t res, const acb_t x, const acb_t y, slong prec);
void compat_acb_pow_ui(acb_t res, const acb_t z, ulong e, slong prec);
void compat_acb_abs(arb_t res, const acb_t z, slong prec);
void compat_acb_arg(arb_t res, const acb_t z, slong prec);
void compat_acb_sqrt(acb_t res, const acb_t z, slong prec);
void compat_acb_exp(acb_t res, const acb_t z, slong prec);
void compat_acb_log(acb_t res, const acb_t z, slong prec);
void compat_acb_sin(acb_t res, const acb_t z, slong prec);
void compat_acb_cos(acb_t res, const acb_t z, slong prec);
void compat_acb_sin_cos(acb_t s, acb_t c, const acb_t z, slong prec);
void compat_acb_atan(acb_t res, const acb_t z, slong prec);
void compat_acb_atanh(acb_t res, const acb_t z, slong prec);
void compat_acb_randtest(acb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_acb_randtest_precise(acb_t x, flint_rand_t state, slong prec, slong mag_bits);
void compat_acb_print(const acb_t x);
void compat_acb_printd(const acb_t x, slong d);
void compat_acb_printn(const acb_t x, slong d, ulong flags);

#define acb_init compat_acb_init
#define acb_clear compat_acb_clear
#define acb_zero compat_acb_zero
#define acb_one compat_acb_one
#define acb_onei compat_acb_onei
#define acb_indeterminate compat_acb_indeterminate
#define acb_is_finite compat_acb_is_finite
#define acb_is_zero compat_acb_is_zero
#define acb_is_real compat_acb_is_real
#define acb_contains_zero compat_acb_contains_zero
#define acb_overlaps compat_acb_overlaps
#define acb_equal compat_acb_equal
#define acb_contains compat_acb_contains
#define acb_randtest_special compat_acb_randtest_special
#define acb_set compat_acb_set
#define acb_set_arb compat_acb_set_arb
#define acb_set_si compat_acb_set_si
#define acb_set_fmpq compat_acb_set_fmpq
#define acb_set_round compat_acb_set_round
#define acb_neg compat_acb_neg
#define acb_conj compat_acb_conj
#define acb_add compat_acb_add
#define acb_sub compat_acb_sub
#define acb_mul compat_acb_mul
#define acb_mul_naive compat_acb_mul
#define acb_mul_arb compat_acb_mul_arb
#define acb_inv compat_acb_inv
#define acb_div compat_acb_div
#define acb_pow_ui compat_acb_pow_ui
#define acb_abs compat_acb_abs
#define acb_arg compat_acb_arg
#define acb_sqrt compat_acb_sqrt
#define acb_exp compat_acb_exp
#define acb_log compat_acb_log
#define acb_sin compat_acb_sin
#define acb_cos compat_acb_cos
#define acb_sin_cos compat_acb_sin_cos
#define acb_atan compat_acb_atan
#define acb_atanh compat_acb_atanh
#define acb_randtest compat_acb_randtest
#define acb_randtest_precise compat_acb_randtest_precise
#define acb_print compat_acb_print
#define acb_printd compat_acb_printd
#define acb_printn compat_acb_printn

/* ---- fmpz_poly ---- */
void compat_fmpz_poly_init(fmpz_poly_t p);
void compat_fmpz_poly_init2(fmpz_poly_t p, slong alloc);
void compat_fmpz_poly_clear(fmpz_poly_t p);
void compat_fmpz_poly_zero(fmpz_poly_t p);
void compat_fmpz_poly_one(fmpz_poly_t p);
void compat_fmpz_poly_set(fmpz_poly_t res, const fmpz_poly_t a);
void compat_fmpz_poly_set_si(fmpz_poly_t p, slong v);
void compat_fmpz_poly_set_ui(fmpz_poly_t p, ulong v);
void compat_fmpz_poly_set_coeff_fmpz(fmpz_poly_t p, slong n, const fmpz_t x);
void compat_fmpz_poly_set_coeff_si(fmpz_poly_t p, slong n, slong x);
void compat_fmpz_poly_get_coeff_fmpz(fmpz_t x, const fmpz_poly_t p, slong n);
slong compat_fmpz_poly_length(const fmpz_poly_t p);
slong compat_fmpz_poly_degree(const fmpz_poly_t p);
int compat_fmpz_poly_is_zero(const fmpz_poly_t p);
int compat_fmpz_poly_is_one(const fmpz_poly_t p);
int compat_fmpz_poly_equal(const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_neg(fmpz_poly_t res, const fmpz_poly_t a);
void compat_fmpz_poly_add(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_sub(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_scalar_mul_fmpz(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_t c);
void compat_fmpz_poly_scalar_mul_si(fmpz_poly_t res, const fmpz_poly_t a, slong c);
void compat_fmpz_poly_scalar_divexact_fmpz(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_t c);
void compat_fmpz_poly_mul(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_pow(fmpz_poly_t res, const fmpz_poly_t a, ulong e);
void compat_fmpz_poly_fit_length(fmpz_poly_t p, slong len);
void compat__fmpz_poly_set_length(fmpz_poly_t p, slong len);
void compat_fmpz_poly_div(fmpz_poly_t q, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_print_pretty(const fmpz_poly_t p, const char *x);
void compat_fmpz_poly_sqr(fmpz_poly_t res, const fmpz_poly_t a);
void compat_fmpz_poly_content(fmpz_t res, const fmpz_poly_t p);
void compat_fmpz_poly_primitive_part(fmpz_poly_t res, const fmpz_poly_t p);
void compat_fmpz_poly_derivative(fmpz_poly_t res, const fmpz_poly_t p);
void compat_fmpz_poly_divexact(fmpz_poly_t q, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_gcd(fmpz_poly_t res, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_inflate(fmpz_poly_t res, const fmpz_poly_t a, ulong n);
void compat_fmpz_poly_cyclotomic(fmpz_poly_t res, ulong n);
void compat_fmpz_poly_evaluate_fmpq(fmpq_t res, const fmpz_poly_t p, const fmpq_t x);
void compat_fmpz_poly_resultant(fmpz_t res, const fmpz_poly_t a, const fmpz_poly_t b);
void compat_fmpz_poly_randtest(fmpz_poly_t f, flint_rand_t state, slong len, slong bits);
void compat_fmpz_poly_randtest_not_zero(fmpz_poly_t f, flint_rand_t state, slong len, slong bits);
void compat_fmpz_poly_randtest_irreducible(fmpz_poly_t f, flint_rand_t state, slong len, slong bits);
void compat_fmpz_poly_print(const fmpz_poly_t p);
void compat_arb_fmpz_poly_evaluate_acb(acb_t res, const fmpz_poly_t poly, const acb_t x, slong prec);

#define fmpz_poly_init compat_fmpz_poly_init
#define fmpz_poly_init2 compat_fmpz_poly_init2
#define fmpz_poly_clear compat_fmpz_poly_clear
#define fmpz_poly_zero compat_fmpz_poly_zero
#define fmpz_poly_one compat_fmpz_poly_one
#define fmpz_poly_set compat_fmpz_poly_set
#define fmpz_poly_set_si compat_fmpz_poly_set_si
#define fmpz_poly_set_ui compat_fmpz_poly_set_ui
#define fmpz_poly_set_coeff_fmpz compat_fmpz_poly_set_coeff_fmpz
#define fmpz_poly_set_coeff_si compat_fmpz_poly_set_coeff_si
#define fmpz_poly_get_coeff_fmpz compat_fmpz_poly_get_coeff_fmpz
#define fmpz_poly_length compat_fmpz_poly_length
#define fmpz_poly_degree compat_fmpz_poly_degree
#define fmpz_poly_is_zero compat_fmpz_poly_is_zero
#define fmpz_poly_is_one compat_fmpz_poly_is_one
#define fmpz_poly_equal compat_fmpz_poly_equal
#define fmpz_poly_neg compat_fmpz_poly_neg
#define fmpz_poly_add compat_fmpz_poly_add
#define fmpz_poly_sub compat_fmpz_poly_sub
#define fmpz_poly_scalar_mul_fmpz compat_fmpz_poly_scalar_mul_fmpz
#define fmpz_poly_scalar_mul_si compat_fmpz_poly_scalar_mul_si
#define fmpz_poly_scalar_divexact_fmpz compat_fmpz_poly_scalar_divexact_fmpz
#define fmpz_poly_mul compat_fmpz_poly_mul
#define fmpz_poly_pow compat_fmpz_poly_pow
#define fmpz_poly_fit_length compat_fmpz_poly_fit_length
#define _fmpz_poly_set_length compat__fmpz_poly_set_length
#define fmpz_poly_div compat_fmpz_poly_div
#define fmpz_poly_print_pretty compat_fmpz_poly_print_pretty
#define fmpz_poly_sqr compat_fmpz_poly_sqr
#define fmpz_poly_content compat_fmpz_poly_content
#define fmpz_poly_primitive_part compat_fmpz_poly_primitive_part
#define fmpz_poly_derivative compat_fmpz_poly_derivative
#define fmpz_poly_divexact compat_fmpz_poly_divexact
#define fmpz_poly_gcd compat_fmpz_poly_gcd
#define fmpz_poly_inflate compat_fmpz_poly_inflate
#define fmpz_poly_cyclotomic compat_fmpz_poly_cyclotomic
#define fmpz_poly_evaluate_fmpq compat_fmpz_poly_evaluate_fmpq
#define fmpz_poly_resultant compat_fmpz_poly_resultant
#define fmpz_poly_randtest compat_fmpz_poly_randtest
#define fmpz_poly_randtest_not_zero compat_fmpz_poly_randtest_not_zero
#define fmpz_poly_randtest_irreducible compat_fmpz_poly_randtest_irreducible
#define fmpz_poly_print compat_fmpz_poly_print
#define arb_fmpz_poly_evaluate_acb compat_arb_fmpz_poly_evaluate_acb

/* ---- fmpq_poly ---- */
void compat_fmpq_poly_init(fmpq_poly_t p);
void compat_fmpq_poly_clear(fmpq_poly_t p);
void compat_fmpq_poly_zero(fmpq_poly_t p);
void compat_fmpq_poly_one(fmpq_poly_t p);
void compat_fmpq_poly_set(fmpq_poly_t res, const fmpq_poly_t a);
void compat_fmpq_poly_set_si(fmpq_poly_t p, slong v);
void compat_fmpq_poly_set_fmpz_poly(fmpq_poly_t res, const fmpz_poly_t a);
slong compat_fmpq_poly_length(const fmpq_poly_t p);
slong compat_fmpq_poly_degree(const fmpq_poly_t p);
int compat_fmpq_poly_is_zero(const fmpq_poly_t p);
int compat_fmpq_poly_is_one(const fmpq_poly_t p);
int compat_fmpq_poly_equal(const fmpq_poly_t a, const fmpq_poly_t b);
int compat_fmpq_poly_is_canonical(const fmpq_poly_t p);
void compat_fmpq_poly_canonicalise(fmpq_poly_t p);
void compat_fmpq_poly_neg(fmpq_poly_t res, const fmpq_poly_t a);
void compat_fmpq_poly_make_monic(fmpq_poly_t res, const fmpq_poly_t a);
void compat_fmpq_poly_add(fmpq_poly_t res, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_sub(fmpq_poly_t res, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_mul(fmpq_poly_t res, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_divrem(fmpq_poly_t q, fmpq_poly_t r, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_div(fmpq_poly_t q, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_rem(fmpq_poly_t r, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_gcd(fmpq_poly_t g, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_xgcd(fmpq_poly_t g, fmpq_poly_t s, fmpq_poly_t t, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_invmod(fmpq_poly_t res, const fmpq_poly_t a, const fmpq_poly_t b);
void compat_fmpq_poly_randtest(fmpq_poly_t f, flint_rand_t state, slong len, slong bits);
void compat_fmpq_poly_randtest_not_zero(fmpq_poly_t f, flint_rand_t state, slong len, slong bits);
void compat_fmpq_poly_print(const fmpq_poly_t p);
void compat_fmpq_poly_print_pretty(const fmpq_poly_t p, const char *var);
void compat_fmpq_poly_debug(const fmpq_poly_t p);
int compat_fmpq_poly_is_monic(const fmpq_poly_t p);
void compat_fmpq_poly_shift_left(fmpq_poly_t res, const fmpq_poly_t poly, slong n);
void compat_fmpq_poly_add_si(fmpq_poly_t res, const fmpq_poly_t poly, slong c);
void compat_fmpq_poly_sub_si(fmpq_poly_t res, const fmpq_poly_t poly, slong c);

#define fmpq_poly_init compat_fmpq_poly_init
#define fmpq_poly_clear compat_fmpq_poly_clear
#define fmpq_poly_zero compat_fmpq_poly_zero
#define fmpq_poly_one compat_fmpq_poly_one
#define fmpq_poly_set compat_fmpq_poly_set
#define fmpq_poly_set_si compat_fmpq_poly_set_si
#define fmpq_poly_set_fmpz_poly compat_fmpq_poly_set_fmpz_poly
#define fmpq_poly_length compat_fmpq_poly_length
#define fmpq_poly_degree compat_fmpq_poly_degree
#define fmpq_poly_is_zero compat_fmpq_poly_is_zero
#define fmpq_poly_is_one compat_fmpq_poly_is_one
#define fmpq_poly_equal compat_fmpq_poly_equal
#define fmpq_poly_is_canonical compat_fmpq_poly_is_canonical
#define fmpq_poly_canonicalise compat_fmpq_poly_canonicalise
#define fmpq_poly_neg compat_fmpq_poly_neg
#define fmpq_poly_make_monic compat_fmpq_poly_make_monic
#define fmpq_poly_add compat_fmpq_poly_add
#define fmpq_poly_sub compat_fmpq_poly_sub
#define fmpq_poly_mul compat_fmpq_poly_mul
#define fmpq_poly_divrem compat_fmpq_poly_divrem
#define fmpq_poly_div compat_fmpq_poly_div
#define fmpq_poly_rem compat_fmpq_poly_rem
#define fmpq_poly_gcd compat_fmpq_poly_gcd
#define fmpq_poly_xgcd compat_fmpq_poly_xgcd
#define fmpq_poly_invmod compat_fmpq_poly_invmod
#define fmpq_poly_randtest compat_fmpq_poly_randtest
#define fmpq_poly_randtest_not_zero compat_fmpq_poly_randtest_not_zero
#define fmpq_poly_print compat_fmpq_poly_print
#define fmpq_poly_print_pretty compat_fmpq_poly_print_pretty
#define fmpq_poly_debug compat_fmpq_poly_debug
#define fmpq_poly_is_monic compat_fmpq_poly_is_monic
#define fmpq_poly_shift_left compat_fmpq_poly_shift_left
#define fmpq_poly_add_si compat_fmpq_poly_add_si
#define fmpq_poly_sub_si compat_fmpq_poly_sub_si

/* ---- fmpq_mat ---- */
void compat_fmpq_mat_init(fmpq_mat_t mat, slong rows, slong cols);
void compat_fmpq_mat_clear(fmpq_mat_t mat);
void compat_fmpq_mat_zero(fmpq_mat_t mat);
void compat_fmpq_mat_one(fmpq_mat_t mat);
void compat_fmpq_mat_set(fmpq_mat_t res, const fmpq_mat_t mat);
int compat_fmpq_mat_equal(const fmpq_mat_t a, const fmpq_mat_t b);
int compat_fmpq_mat_is_zero(const fmpq_mat_t mat);
int compat_fmpq_mat_is_one(const fmpq_mat_t mat);
void compat_fmpq_mat_hilbert_matrix(fmpq_mat_t mat);
void compat_fmpq_mat_mul(fmpq_mat_t res, const fmpq_mat_t a, const fmpq_mat_t b);
void compat_fmpq_mat_add(fmpq_mat_t res, const fmpq_mat_t a, const fmpq_mat_t b);
void compat_fmpq_mat_sub(fmpq_mat_t res, const fmpq_mat_t a, const fmpq_mat_t b);
void compat_fmpq_mat_neg(fmpq_mat_t res, const fmpq_mat_t a);
void compat_fmpq_mat_trace(fmpq_t res, const fmpq_mat_t mat);
void compat_fmpq_mat_det(fmpq_t det, const fmpq_mat_t mat);
void compat_fmpq_mat_charpoly(fmpq_poly_t cp, const fmpq_mat_t mat);
void compat_fmpq_mat_randtest(fmpq_mat_t mat, flint_rand_t state, slong bits);
void compat_fmpq_mat_randbits(fmpq_mat_t mat, flint_rand_t state, slong bits);
void compat_fmpq_mat_print(const fmpq_mat_t mat);

#define fmpq_mat_init compat_fmpq_mat_init
#define fmpq_mat_clear compat_fmpq_mat_clear
#define fmpq_mat_zero compat_fmpq_mat_zero
#define fmpq_mat_one compat_fmpq_mat_one
#define fmpq_mat_set compat_fmpq_mat_set
#define fmpq_mat_equal compat_fmpq_mat_equal
#define fmpq_mat_is_zero compat_fmpq_mat_is_zero
#define fmpq_mat_is_one compat_fmpq_mat_is_one
#define fmpq_mat_hilbert_matrix compat_fmpq_mat_hilbert_matrix
#define fmpq_mat_mul compat_fmpq_mat_mul
#define fmpq_mat_add compat_fmpq_mat_add
#define fmpq_mat_sub compat_fmpq_mat_sub
#define fmpq_mat_neg compat_fmpq_mat_neg
#define fmpq_mat_trace compat_fmpq_mat_trace
#define fmpq_mat_det compat_fmpq_mat_det
#define fmpq_mat_charpoly compat_fmpq_mat_charpoly
#define fmpq_mat_randtest compat_fmpq_mat_randtest
#define fmpq_mat_randbits compat_fmpq_mat_randbits
#define fmpq_mat_print compat_fmpq_mat_print

/* ---- fmpz_mpoly ---- */
void compat_fmpz_mpoly_ctx_init(fmpz_mpoly_ctx_t ctx, slong nvars, ordering_t ord);
void compat_fmpz_mpoly_ctx_init_rand(fmpz_mpoly_ctx_t ctx, flint_rand_t state, slong max_nvars);
void compat_fmpz_mpoly_ctx_clear(fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_init(fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_clear(fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_zero(fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_one(fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_set(fmpz_mpoly_t res, const fmpz_mpoly_t a, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_set_si(fmpz_mpoly_t p, slong v, const fmpz_mpoly_ctx_t ctx);
int compat_fmpz_mpoly_is_zero(const fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
int compat_fmpz_mpoly_is_one(const fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
int compat_fmpz_mpoly_equal(const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_assert_canonical(const fmpz_mpoly_t p, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_neg(fmpz_mpoly_t res, const fmpz_mpoly_t a, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_add(fmpz_mpoly_t res, const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_sub(fmpz_mpoly_t res, const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_mul(fmpz_mpoly_t res, const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
int compat_fmpz_mpoly_divides(fmpz_mpoly_t q, const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_divexact(fmpz_mpoly_t q, const fmpz_mpoly_t a, const fmpz_mpoly_t b, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_randtest_bound(fmpz_mpoly_t p, flint_rand_t state, slong len, ulong coeff_bits, ulong exp_bound, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_randtest_bits(fmpz_mpoly_t p, flint_rand_t state, slong len, ulong coeff_bits, ulong exp_bits, const fmpz_mpoly_ctx_t ctx);
void compat_fmpz_mpoly_print_pretty(const fmpz_mpoly_t p, const char **x, const fmpz_mpoly_ctx_t ctx);

#define fmpz_mpoly_ctx_init compat_fmpz_mpoly_ctx_init
#define fmpz_mpoly_ctx_init_rand compat_fmpz_mpoly_ctx_init_rand
#define fmpz_mpoly_ctx_clear compat_fmpz_mpoly_ctx_clear
#define fmpz_mpoly_init compat_fmpz_mpoly_init
#define fmpz_mpoly_clear compat_fmpz_mpoly_clear
#define fmpz_mpoly_zero compat_fmpz_mpoly_zero
#define fmpz_mpoly_one compat_fmpz_mpoly_one
#define fmpz_mpoly_set compat_fmpz_mpoly_set
#define fmpz_mpoly_set_si compat_fmpz_mpoly_set_si
#define fmpz_mpoly_is_zero compat_fmpz_mpoly_is_zero
#define fmpz_mpoly_is_one compat_fmpz_mpoly_is_one
#define fmpz_mpoly_equal compat_fmpz_mpoly_equal
#define fmpz_mpoly_assert_canonical compat_fmpz_mpoly_assert_canonical
#define fmpz_mpoly_neg compat_fmpz_mpoly_neg
#define fmpz_mpoly_add compat_fmpz_mpoly_add
#define fmpz_mpoly_sub compat_fmpz_mpoly_sub
#define fmpz_mpoly_mul compat_fmpz_mpoly_mul
#define fmpz_mpoly_divides compat_fmpz_mpoly_divides
#define fmpz_mpoly_divexact compat_fmpz_mpoly_divexact
#define fmpz_mpoly_randtest_bound compat_fmpz_mpoly_randtest_bound
#define fmpz_mpoly_randtest_bits compat_fmpz_mpoly_randtest_bits
#define fmpz_mpoly_print_pretty compat_fmpz_mpoly_print_pretty

/* ---- qqbar ---- */
void compat_qqbar_init(qqbar_t x);
void compat_qqbar_clear(qqbar_t x);
qqbar_ptr compat__qqbar_vec_init(slong len);
void compat__qqbar_vec_clear(qqbar_ptr vec, slong len);
void compat_qqbar_swap(qqbar_t x, qqbar_t y);
void compat_qqbar_zero(qqbar_t res);
void compat_qqbar_one(qqbar_t res);
void compat_qqbar_i(qqbar_t res);
void compat_qqbar_set(qqbar_t res, const qqbar_t x);
void compat_qqbar_set_si(qqbar_t res, slong v);
void compat_qqbar_set_ui(qqbar_t res, ulong v);
void compat_qqbar_set_fmpz(qqbar_t res, const fmpz_t z);
void compat_qqbar_set_fmpq(qqbar_t res, const fmpq_t q);
void compat_qqbar_set_d(qqbar_t res, double x);
void compat_qqbar_set_re_im(qqbar_t res, const qqbar_t x, const qqbar_t y);
slong compat_qqbar_degree(const qqbar_t x);
int compat_qqbar_is_rational(const qqbar_t x);
int compat_qqbar_is_zero(const qqbar_t x);
int compat_qqbar_is_one(const qqbar_t x);
int compat_qqbar_is_neg_one(const qqbar_t x);
int compat_qqbar_is_i(const qqbar_t x);
int compat_qqbar_is_real(const qqbar_t x);
void compat_qqbar_get_fmpq(fmpq_t res, const qqbar_t x);
void compat_qqbar_get_acb(acb_t res, const qqbar_t x, slong prec);
void compat_qqbar_get_arb(arb_t res, const qqbar_t x, slong prec);
void compat_qqbar_get_arb_re(arb_t res, const qqbar_t x, slong prec);
void compat_qqbar_get_arb_im(arb_t res, const qqbar_t x, slong prec);
int compat_qqbar_equal(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmp_re(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmp_im(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmpabs(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmpabs_re(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmpabs_im(const qqbar_t x, const qqbar_t y);
int compat_qqbar_cmp_root_order(const qqbar_t x, const qqbar_t y);
int compat_qqbar_sgn_re(const qqbar_t x);
int compat_qqbar_sgn_im(const qqbar_t x);
int compat_qqbar_csgn(const qqbar_t x);
void compat_qqbar_re(qqbar_t res, const qqbar_t x);
void compat_qqbar_im(qqbar_t res, const qqbar_t x);
void compat_qqbar_re_im(qqbar_t res1, qqbar_t res2, const qqbar_t x);
void compat_qqbar_neg(qqbar_t res, const qqbar_t x);
void compat_qqbar_conj(qqbar_t res, const qqbar_t x);
void compat_qqbar_inv(qqbar_t res, const qqbar_t x);
void compat_qqbar_sqrt(qqbar_t res, const qqbar_t x);
void compat_qqbar_sqrt_ui(qqbar_t res, ulong n);
void compat_qqbar_sqr(qqbar_t res, const qqbar_t x);
void compat_qqbar_abs(qqbar_t res, const qqbar_t x);
void compat_qqbar_abs2(qqbar_t res, const qqbar_t x);
void compat_qqbar_add(qqbar_t res, const qqbar_t x, const qqbar_t y);
void compat_qqbar_add_si(qqbar_t res, const qqbar_t x, slong y);
void compat_qqbar_add_fmpz(qqbar_t res, const qqbar_t x, const fmpz_t y);
void compat_qqbar_add_fmpq(qqbar_t res, const qqbar_t x, const fmpq_t y);
void compat_qqbar_sub(qqbar_t res, const qqbar_t x, const qqbar_t y);
void compat_qqbar_sub_si(qqbar_t res, const qqbar_t x, slong y);
void compat_qqbar_mul(qqbar_t res, const qqbar_t x, const qqbar_t y);
void compat_qqbar_mul_si(qqbar_t res, const qqbar_t x, slong y);
void compat_qqbar_mul_fmpz(qqbar_t res, const qqbar_t x, const fmpz_t y);
void compat_qqbar_mul_fmpq(qqbar_t res, const qqbar_t x, const fmpq_t y);
void compat_qqbar_mul_2exp_si(qqbar_t res, const qqbar_t x, slong e);
void compat_qqbar_div(qqbar_t res, const qqbar_t x, const qqbar_t y);
void compat_qqbar_div_si(qqbar_t res, const qqbar_t x, slong y);
void compat_qqbar_pow_ui(qqbar_t res, const qqbar_t x, ulong e);
void compat_qqbar_pow_si(qqbar_t res, const qqbar_t x, slong e);
void compat_qqbar_root_of_unity(qqbar_t res, slong p, ulong q);
void compat_qqbar_exp_pi_i(qqbar_t res, slong p, ulong q);
void compat_qqbar_roots_fmpz_poly(qqbar_ptr res, const fmpz_poly_t poly, int flags);
slong compat_qqbar_real_roots_fmpz_poly(qqbar_ptr res, const fmpz_poly_t poly, int flags);
void compat_qqbar_roots_fmpq_poly(qqbar_ptr res, const fmpq_poly_t poly, int flags);
void compat_qqbar_randtest(qqbar_t res, flint_rand_t state, slong deg, slong bits);
void compat_qqbar_randtest_real(qqbar_t res, flint_rand_t state, slong deg, slong bits);
void compat_qqbar_randtest_nonreal(qqbar_t res, flint_rand_t state, slong deg, slong bits);
void compat_qqbar_print(const qqbar_t x);
void compat_qqbar_printn(const qqbar_t x, slong n);
void compat_qqbar_printd(const qqbar_t x, slong n);

#define qqbar_init compat_qqbar_init
#define qqbar_clear compat_qqbar_clear
#define _qqbar_vec_init compat__qqbar_vec_init
#define _qqbar_vec_clear compat__qqbar_vec_clear
#define qqbar_swap compat_qqbar_swap
#define qqbar_zero compat_qqbar_zero
#define qqbar_one compat_qqbar_one
#define qqbar_i compat_qqbar_i
#define qqbar_set compat_qqbar_set
#define qqbar_set_si compat_qqbar_set_si
#define qqbar_set_ui compat_qqbar_set_ui
#define qqbar_set_fmpz compat_qqbar_set_fmpz
#define qqbar_set_fmpq compat_qqbar_set_fmpq
#define qqbar_set_d compat_qqbar_set_d
#define qqbar_set_re_im compat_qqbar_set_re_im
#define qqbar_degree compat_qqbar_degree
#define qqbar_is_rational compat_qqbar_is_rational
#define qqbar_is_zero compat_qqbar_is_zero
#define qqbar_is_one compat_qqbar_is_one
#define qqbar_is_neg_one compat_qqbar_is_neg_one
#define qqbar_is_i compat_qqbar_is_i
#define qqbar_is_real compat_qqbar_is_real
#define qqbar_get_fmpq compat_qqbar_get_fmpq
#define qqbar_get_acb compat_qqbar_get_acb
#define qqbar_get_arb compat_qqbar_get_arb
#define qqbar_get_arb_re compat_qqbar_get_arb_re
#define qqbar_get_arb_im compat_qqbar_get_arb_im
#define qqbar_equal compat_qqbar_equal
#define qqbar_cmp_re compat_qqbar_cmp_re
#define qqbar_cmp_im compat_qqbar_cmp_im
#define qqbar_cmpabs compat_qqbar_cmpabs
#define qqbar_cmpabs_re compat_qqbar_cmpabs_re
#define qqbar_cmpabs_im compat_qqbar_cmpabs_im
#define qqbar_cmp_root_order compat_qqbar_cmp_root_order
#define qqbar_sgn_re compat_qqbar_sgn_re
#define qqbar_sgn_im compat_qqbar_sgn_im
#define qqbar_csgn compat_qqbar_csgn
#define qqbar_re compat_qqbar_re
#define qqbar_im compat_qqbar_im
#define qqbar_re_im compat_qqbar_re_im
#define qqbar_neg compat_qqbar_neg
#define qqbar_conj compat_qqbar_conj
#define qqbar_inv compat_qqbar_inv
#define qqbar_sqrt compat_qqbar_sqrt
#define qqbar_sqrt_ui compat_qqbar_sqrt_ui
#define qqbar_sqr compat_qqbar_sqr
#define qqbar_abs compat_qqbar_abs
#define qqbar_abs2 compat_qqbar_abs2
#define qqbar_add compat_qqbar_add
#define qqbar_add_si compat_qqbar_add_si
#define qqbar_add_fmpz compat_qqbar_add_fmpz
#define qqbar_add_fmpq compat_qqbar_add_fmpq
#define qqbar_sub compat_qqbar_sub
#define qqbar_sub_si compat_qqbar_sub_si
#define qqbar_mul compat_qqbar_mul
#define qqbar_mul_si compat_qqbar_mul_si
#define qqbar_mul_fmpz compat_qqbar_mul_fmpz
#define qqbar_mul_fmpq compat_qqbar_mul_fmpq
#define qqbar_mul_2exp_si compat_qqbar_mul_2exp_si
#define qqbar_div compat_qqbar_div
#define qqbar_div_si compat_qqbar_div_si
#define qqbar_pow_ui compat_qqbar_pow_ui
#define qqbar_pow_si compat_qqbar_pow_si
#define qqbar_root_of_unity compat_qqbar_root_of_unity
#define qqbar_exp_pi_i compat_qqbar_exp_pi_i
#define qqbar_roots_fmpz_poly compat_qqbar_roots_fmpz_poly
#define qqbar_real_roots_fmpz_poly compat_qqbar_real_roots_fmpz_poly
#define qqbar_roots_fmpq_poly compat_qqbar_roots_fmpq_poly
#define qqbar_randtest compat_qqbar_randtest
#define qqbar_randtest_real compat_qqbar_randtest_real
#define qqbar_randtest_nonreal compat_qqbar_randtest_nonreal
#define qqbar_print compat_qqbar_print
#define qqbar_printn compat_qqbar_printn
#define qqbar_printd compat_qqbar_printd

/* ---- ca / ca_poly / ca_mat ---- */
void compat_ca_ctx_init(ca_ctx_t ctx);
void compat_ca_ctx_clear(ca_ctx_t ctx);
void compat_ca_ctx_set_option(ca_ctx_t ctx, slong i, slong value);
void compat_ca_init(ca_t x, ca_ctx_t ctx);
void compat_ca_clear(ca_t x, ca_ctx_t ctx);
void compat_ca_zero(ca_t res, ca_ctx_t ctx);
void compat_ca_one(ca_t res, ca_ctx_t ctx);
void compat_ca_i(ca_t res, ca_ctx_t ctx);
void compat_ca_pi(ca_t res, ca_ctx_t ctx);
void compat_ca_set(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_set_si(ca_t res, slong v, ca_ctx_t ctx);
void compat_ca_set_ui(ca_t res, ulong v, ca_ctx_t ctx);
void compat_ca_set_fmpz(ca_t res, const fmpz_t z, ca_ctx_t ctx);
void compat_ca_set_fmpq(ca_t res, const fmpq_t q, ca_ctx_t ctx);
void compat_ca_set_qqbar(ca_t res, const qqbar_t q, ca_ctx_t ctx);
int compat_ca_get_fmpq(fmpq_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_get_acb(acb_t res, const ca_t x, slong prec, ca_ctx_t ctx);
void compat_ca_neg(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_add(ca_t res, const ca_t x, const ca_t y, ca_ctx_t ctx);
void compat_ca_sub(ca_t res, const ca_t x, const ca_t y, ca_ctx_t ctx);
void compat_ca_mul(ca_t res, const ca_t x, const ca_t y, ca_ctx_t ctx);
void compat_ca_sqr(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_inv(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_div(ca_t res, const ca_t x, const ca_t y, ca_ctx_t ctx);
void compat_ca_add_si(ca_t res, const ca_t x, slong v, ca_ctx_t ctx);
void compat_ca_sub_si(ca_t res, const ca_t x, slong v, ca_ctx_t ctx);
void compat_ca_mul_si(ca_t res, const ca_t x, slong v, ca_ctx_t ctx);
void compat_ca_div_si(ca_t res, const ca_t x, slong v, ca_ctx_t ctx);
void compat_ca_pow_ui(ca_t res, const ca_t x, ulong e, ca_ctx_t ctx);
void compat_ca_pow_si(ca_t res, const ca_t x, slong e, ca_ctx_t ctx);
void compat_ca_conj(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_re(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_im(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_abs(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_abs2(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_sqrt(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_exp(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_log(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_sin(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_cos(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_atan(ca_t res, const ca_t x, ca_ctx_t ctx);
void compat_ca_atanh(ca_t res, const ca_t x, ca_ctx_t ctx);
truth_t compat_ca_check_is_zero(const ca_t x, ca_ctx_t ctx);
truth_t compat_ca_check_is_one(const ca_t x, ca_ctx_t ctx);
truth_t compat_ca_check_equal(const ca_t x, const ca_t y, ca_ctx_t ctx);
void compat_ca_randtest(ca_t res, flint_rand_t state, slong depth, slong bits, ca_ctx_t ctx);
void compat_ca_randtest_rational(ca_t res, flint_rand_t state, slong bits, ca_ctx_t ctx);
void compat_ca_print(const ca_t x, ca_ctx_t ctx);

void compat_ca_poly_init(ca_poly_t p, ca_ctx_t ctx);
void compat_ca_poly_clear(ca_poly_t p, ca_ctx_t ctx);
void compat_ca_poly_zero(ca_poly_t p, ca_ctx_t ctx);
void compat_ca_poly_one(ca_poly_t p, ca_ctx_t ctx);
void compat_ca_poly_set(ca_poly_t res, const ca_poly_t a, ca_ctx_t ctx);
void compat_ca_poly_add(ca_poly_t res, const ca_poly_t a, const ca_poly_t b, ca_ctx_t ctx);
void compat_ca_poly_sub(ca_poly_t res, const ca_poly_t a, const ca_poly_t b, ca_ctx_t ctx);
void compat_ca_poly_mul(ca_poly_t res, const ca_poly_t a, const ca_poly_t b, ca_ctx_t ctx);
void compat_ca_poly_evaluate(ca_t res, const ca_poly_t p, const ca_t x, ca_ctx_t ctx);
truth_t compat_ca_poly_check_equal(const ca_poly_t a, const ca_poly_t b, ca_ctx_t ctx);
void compat_ca_poly_randtest(ca_poly_t p, flint_rand_t state, slong len, slong depth, slong bits, ca_ctx_t ctx);
void compat_ca_poly_print(const ca_poly_t p, ca_ctx_t ctx);

void compat_ca_mat_init(ca_mat_t mat, slong r, slong c, ca_ctx_t ctx);
void compat_ca_mat_clear(ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_zero(ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_one(ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_set(ca_mat_t res, const ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_dft(ca_mat_t res, int type, ca_ctx_t ctx);
void compat_ca_mat_mul(ca_mat_t res, const ca_mat_t a, const ca_mat_t b, ca_ctx_t ctx);
void compat_ca_mat_sub(ca_mat_t res, const ca_mat_t a, const ca_mat_t b, ca_ctx_t ctx);
void compat_ca_mat_trace(ca_t res, const ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_det(ca_t det, const ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_charpoly(ca_poly_t cp, const ca_mat_t mat, ca_ctx_t ctx);
truth_t compat_ca_mat_check_equal(const ca_mat_t a, const ca_mat_t b, ca_ctx_t ctx);
truth_t compat_ca_mat_check_is_zero(const ca_mat_t mat, ca_ctx_t ctx);
truth_t compat_ca_mat_check_is_one(const ca_mat_t mat, ca_ctx_t ctx);
void compat_ca_mat_randtest(ca_mat_t mat, flint_rand_t state, slong depth, slong bits, ca_ctx_t ctx);
void compat_ca_mat_randtest_rational(ca_mat_t mat, flint_rand_t state, slong bits, ca_ctx_t ctx);
void compat_ca_mat_ca_poly_evaluate(ca_mat_t res, const ca_poly_t poly, const ca_mat_t x, ca_ctx_t ctx);
void compat_ca_mat_print(const ca_mat_t mat, ca_ctx_t ctx);

#define ca_ctx_init compat_ca_ctx_init
#define ca_ctx_clear compat_ca_ctx_clear
#define ca_ctx_set_option compat_ca_ctx_set_option
#define ca_init compat_ca_init
#define ca_clear compat_ca_clear
#define ca_zero compat_ca_zero
#define ca_one compat_ca_one
#define ca_i compat_ca_i
#define ca_pi compat_ca_pi
#define ca_set compat_ca_set
#define ca_set_si compat_ca_set_si
#define ca_set_ui compat_ca_set_ui
#define ca_set_fmpz compat_ca_set_fmpz
#define ca_set_fmpq compat_ca_set_fmpq
#define ca_set_qqbar compat_ca_set_qqbar
#define ca_get_fmpq compat_ca_get_fmpq
#define ca_get_acb compat_ca_get_acb
#define ca_neg compat_ca_neg
#define ca_add compat_ca_add
#define ca_sub compat_ca_sub
#define ca_mul compat_ca_mul
#define ca_sqr compat_ca_sqr
#define ca_inv compat_ca_inv
#define ca_div compat_ca_div
#define ca_add_si compat_ca_add_si
#define ca_sub_si compat_ca_sub_si
#define ca_mul_si compat_ca_mul_si
#define ca_div_si compat_ca_div_si
#define ca_pow_ui compat_ca_pow_ui
#define ca_pow_si compat_ca_pow_si
#define ca_conj compat_ca_conj
#define ca_conj_deep compat_ca_conj
#define ca_conj_shallow compat_ca_conj
#define ca_re compat_ca_re
#define ca_im compat_ca_im
#define ca_abs compat_ca_abs
#define ca_abs2 compat_ca_abs2
#define ca_sqrt compat_ca_sqrt
#define ca_exp compat_ca_exp
#define ca_log compat_ca_log
#define ca_sin compat_ca_sin
#define ca_cos compat_ca_cos
#define ca_atan compat_ca_atan
#define ca_atanh compat_ca_atanh
#define ca_check_is_zero compat_ca_check_is_zero
#define ca_check_is_one compat_ca_check_is_one
#define ca_check_equal compat_ca_check_equal
#define ca_randtest compat_ca_randtest
#define ca_randtest_special compat_ca_randtest
#define ca_randtest_rational compat_ca_randtest_rational
#define ca_print compat_ca_print

#define ca_poly_init compat_ca_poly_init
#define ca_poly_clear compat_ca_poly_clear
#define ca_poly_zero compat_ca_poly_zero
#define ca_poly_one compat_ca_poly_one
#define ca_poly_set compat_ca_poly_set
#define ca_poly_add compat_ca_poly_add
#define ca_poly_sub compat_ca_poly_sub
#define ca_poly_mul compat_ca_poly_mul
#define ca_poly_evaluate compat_ca_poly_evaluate
#define ca_poly_check_equal compat_ca_poly_check_equal
#define ca_poly_randtest compat_ca_poly_randtest
#define ca_poly_print compat_ca_poly_print

#define ca_mat_init compat_ca_mat_init
#define ca_mat_clear compat_ca_mat_clear
#define ca_mat_zero compat_ca_mat_zero
#define ca_mat_one compat_ca_mat_one
#define ca_mat_set compat_ca_mat_set
#define ca_mat_dft compat_ca_mat_dft
#define ca_mat_mul compat_ca_mat_mul
#define ca_mat_sub compat_ca_mat_sub
#define ca_mat_trace compat_ca_mat_trace
#define ca_mat_det compat_ca_mat_det
#define ca_mat_charpoly compat_ca_mat_charpoly
#define ca_mat_check_equal compat_ca_mat_check_equal
#define ca_mat_check_is_zero compat_ca_mat_check_is_zero
#define ca_mat_check_is_one compat_ca_mat_check_is_one
#define ca_mat_randtest compat_ca_mat_randtest
#define ca_mat_randtest_rational compat_ca_mat_randtest_rational
#define ca_mat_ca_poly_evaluate compat_ca_mat_ca_poly_evaluate
#define ca_mat_print compat_ca_mat_print

#endif /* LEANQBE_FLINT_COMPAT_H */
