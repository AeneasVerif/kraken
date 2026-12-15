/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Internal header shared across flint_solve*.c translation units.
 * All fs_* symbols are hidden via `ld -r` + `objcopy --keep-global-symbols`.
 */
#ifndef LEANQBE_BREP_QUERY_FLINT_SOLVE_INTERNAL_H
#define LEANQBE_BREP_QUERY_FLINT_SOLVE_INTERNAL_H

#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "flint_solve.h"
#include "c0.h"
#include "flint_qqbar_types.h"

/* ============================================================================
 * Verified FLINT / Std.BigNum C0 Extern Declarations
 * ============================================================================ */

/* Std.BigNum: BigInt + BigRat */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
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
extern u64 br_add(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *out, const BigRat *a, const BigRat *b);
extern i64 br_cmp(BiPool *pool, const BigRat *a, const BigRat *b);

/* Arf / Arb / Acb */
extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift);
extern void arb_zero(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern ulong arb_is_finite(const arb_t *x);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern void acb_zero(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec);

/* FmpzPoly */
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len);
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern void fmpz_poly_zero(fmpz_poly_t *p);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_scalar_divexact_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                          const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                              const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);

/* FmpqPoly */
extern u64 fmpq_poly_fit_length(FlintArena *arena, fmpq_poly_t *p, u64 len);
extern void fmpq_poly_normalise(fmpq_poly_t *p);
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);
extern void fmpq_poly_zero(fmpq_poly_t *p);
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_make_monic(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_gcd(FlintPolyCtx *ctx, fmpq_poly_t *g,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g,
                          fmpq_poly_t *s, fmpq_poly_t *t,
                          const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);

/* FmpqMat */
extern void fmpq_mat_zero(fmpq_mat_t *mat);
extern void fmpq_mat_one(fmpq_mat_t *mat);
extern u64 fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_mul(FlintPolyCtx *ctx, fmpq_mat_t *res,
                        const fmpq_mat_t *a, const fmpq_mat_t *b);
extern u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);

/* Qqbar / QqbarRoots / QqbarCert */
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_set(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern u64 qqbar_get_fmpq(QqbarCtx *ctx, BigRat *res, const qqbar_t *x);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul_rat(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *alg, const BigRat *r);
extern u64 qqbar_simplify_poly(QqbarCtx *ctx, qqbar_t *x);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_eval_poly_deriv_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                                     const acb_t *z, ulong prec);
extern u64 qqbar_arb_hull(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 qqbar_verify_factor_div(QqbarCtx *ctx, const fmpz_poly_t *p,
                                   const fmpz_poly_t *fac, const acb_t *z, ulong wp);
extern u64 qqbar_fmpq_poly_to_sqfree_z(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpq_poly_t *p);
extern u64 qqbar_sturm_build(FlintPolyCtx *ctx, fmpz_poly_t *sturm, const fmpz_poly_t *p_sf);
extern u64 qqbar_sturm_var(BiPool *pool, BigRat *tmp, const fmpz_poly_t *sturm,
                           u64 cnt, const BigRat *x);
extern i64 qqbar_eval_zpoly_sgn(BiPool *pool, BigRat *tmp, const fmpz_poly_t *p, const BigRat *x);
extern i64 qqbar_equal_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_re_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpz_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out, const fmpz_poly_t *p);

/* ============================================================================
 * Shared Internal Types
 * ============================================================================ */

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx poly;
  ArbCtx arb;
  QqbarCtx qctx;
  u8 *pool_mem;
  u8 *arena_mem;
  u8 *arb_mem;
} FsEnv;

/* Sparse multivariate polynomial over primitive Z[x] in strictly descending ORD_DEGREVLEX. */
typedef struct {
  u64 *coeffs;          /* BiPool BigInt handles, len entries (all nonzero) */
  u32 *exps;            /* flat [len * nvars] */
  size_t len;
  size_t cap;
  uint32_t nvars;
  uint64_t sugar;
} FsMpoly;

/* Internal real number field Q(theta) = Q[t]/(M(t)) with certified IVT bracket [lo, hi]. */
typedef struct {
  fmpz_poly_t minpoly;  /* primitive squarefree Z[t], lc > 0, deg >= 1 */
  BigRat lo;
  BigRat hi;
  acb_t enc;            /* certified real acb enclosure (imag == 0) */
  int has_enc;
} FsNf;

/* ============================================================================
 * Environment & Exact BigInt/BigRat Codec (`flint_solve_nf.c`)
 * ============================================================================ */

int fs_env_init(FsEnv *e, size_t pool_words, size_t arena_bytes, size_t arb_bytes);
void fs_env_free(FsEnv *e);

void fs_bigrat_clear(FlintBigRat *r);
void fs_nf_field_clear(FlintNfField *f);

int fs_bi_from_dec_str(BiPool *pool, const char *s, u64 *out);
char *fs_bi_to_dec_str(BiPool *pool, u64 h);
int fs_bi_to_i64_exact(BiPool *pool, u64 h, int64_t *out);
double fs_bi_to_double(BiPool *pool, u64 h);
double fs_br_to_double(BiPool *pool, const BigRat *r);
double fs_arf_to_double(BiPool *pool, const arf_t *x);

int fs_br_from_flint(BiPool *pool, const FlintBigRat *in, BigRat *out);
int fs_br_from_term(BiPool *pool, const FlintSolveTerm *t, BigRat *out);
int fs_br_to_flint(BiPool *pool, const BigRat *in, FlintBigRat *out);

/* Convert fmpz_poly_t <-> fmpq_poly_t */
int fs_fmpz_poly_to_fmpq(FsEnv *e, const fmpz_poly_t *src, fmpq_poly_t *dst);
int fs_fmpq_poly_from_flint_arr(FsEnv *e, const FlintBigRat *arr, size_t len, fmpq_poly_t *dst);
int fs_fmpq_poly_coeff_br(BiPool *pool, const fmpq_poly_t *p, size_t k, BigRat *out);

/* ============================================================================
 * Number Field D5 Splitting, Minpoly Factoring, Sign & Join (`flint_solve_nf.c`)
 * ============================================================================ */

int fs_nf_parse_field(FsEnv *e, const FlintNfField *in, int strict_primitive, FsNf *out);
int fs_nf_export_field(FsEnv *e, const FsNf *src, FlintNfField *out);
int fs_nf_ensure_enc(FsEnv *e, FsNf *nf, ulong prec);
int fs_nf_bisect_once(BiPool *pool, const fmpz_poly_t *p, BigRat *lo, BigRat *hi);
int fs_nf_eval_sign_poly(FsEnv *e, FsNf *nf, const fmpq_poly_t *g, int *sgn_out);
int fs_nf_eval_double_poly(FsEnv *e, FsNf *nf, const fmpq_poly_t *g, double *val_out);
int fs_nf_shrink_minpoly(FsEnv *e, FsNf *nf, size_t max_search_deg);

/* ============================================================================
 * ORD_DEGREVLEX Buchberger GB Engine (`flint_solve_gb.c`)
 * ============================================================================ */

void fs_mpoly_init(FsMpoly *p, uint32_t nvars);
void fs_mpoly_free(FsMpoly *p);
int fs_mpoly_copy(FsMpoly *dst, const FsMpoly *src);
int fs_mpoly_from_solve_poly(FsEnv *e, uint32_t nvars, const FlintSolvePoly *src, FsMpoly *dst);

int fs_exp_cmp_degrevlex(const u32 *a, const u32 *b, uint32_t nvars);
int fs_exp_divides(const u32 *a, const u32 *b, uint32_t nvars);

/* Compute reduced ORD_DEGREVLEX Groebner basis.
 * Returns FLINT_SOLVE_OK on success (with *is_unit_out = 1 iff 1 in I). */
int fs_gb_compute(FsEnv *e, uint32_t nvars, const FsMpoly *in_gens, size_t n_in,
                  FsMpoly **gb_out, size_t *n_gb_out, int *is_unit_out);

/* Check 0-D pure-power LM criterion and enumerate staircase basis B (len * nvars u32s). */
int fs_gb_check_0d_and_basis(const FsMpoly *gb, size_t n_gb, uint32_t nvars,
                             int *is_0d_out, u32 **basis_out, size_t *qdim_out);

/* Exact rational normal form of f modulo reduced GB: f == (1 / den_out) * rem_out (mod I). */
int fs_gb_normal_form_q(FsEnv *e, const FsMpoly *f, const FsMpoly *gb, size_t n_gb,
                        FsMpoly *rem_out, u64 *den_out);

/* ============================================================================
 * Rouillier Trace RUR & System Solver (`flint_solve_rur.c`)
 * ============================================================================ */

int fs_eval_solve_poly_mod(FsEnv *e, const FlintSolvePoly *poly, uint32_t nvars,
                           const fmpq_poly_t *h_coords, const fmpq_poly_t *mod_q,
                           fmpq_poly_t *out);

int fs_solve_system_impl(FsEnv *e, const FlintPolySystem *sys, FlintSolveResult *out);

#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
/* ============================================================================
 * Kernel-Verified SysV x86-64 NativeBRepRurNfp ABI (`Realization byteSem`)
 * Matches `BRep/Query/Src/RurCheck.lean` & `BRep/Src/NumFieldPrim.lean`.
 * ============================================================================ */

#define BREP_RUR_REJECT        0ULL
#define BREP_RUR_OK            1ULL
#define BREP_RUR_ERR_OOM       2ULL
#define BREP_RUR_ERR_BUDGET    3ULL

#define BREP_RUR_INEQ_GT       0ULL
#define BREP_RUR_INEQ_GE       1ULL
#define BREP_RUR_INEQ_NE       2ULL

#define BREP_NFP_ERR_OOM       0ULL
#define BREP_NFP_OK            1ULL
#define BREP_NFP_ERR_BUDGET    2ULL
#define BREP_NFP_ERR_ZERO_DIV  3ULL

typedef struct {
  fmpq_poly_t min_poly;  /* offset 0,   32 B */
  qqbar_t     theta;     /* offset 32, 104 B */
  BigRat      lo;        /* offset 136, 16 B */
  BigRat      hi;        /* offset 152, 16 B */
  u64         deg;       /* offset 168,  8 B */
} BrepRurField;

_Static_assert(sizeof(BrepRurField) == 176, "BrepRurField ABI");
_Static_assert(offsetof(BrepRurField, min_poly) == 0, "BrepRurField.min_poly");
_Static_assert(offsetof(BrepRurField, theta) == 32, "BrepRurField.theta");
_Static_assert(offsetof(BrepRurField, lo) == 136, "BrepRurField.lo");
_Static_assert(offsetof(BrepRurField, hi) == 152, "BrepRurField.hi");
_Static_assert(offsetof(BrepRurField, deg) == 168, "BrepRurField.deg");

typedef struct {
  u64 var_idx;
  u64 exp;
} BrepRurVarPow;

typedef struct {
  BigRat               coeff;
  const BrepRurVarPow *exps;
  u64                  n_exps;
} BrepRurTerm;

typedef struct {
  const BrepRurTerm *terms;
  u64                n_terms;
} BrepRurPoly;

typedef struct {
  BrepRurPoly poly;
  u64         kind;
} BrepRurIneq;

typedef struct {
  const BrepRurPoly *eqs;
  u64                n_eqs;
  const BrepRurIneq *ineqs;
  u64                n_ineqs;
  const fmpq_poly_t *coords;
  u64                nvars;
} BrepRurCert;

typedef struct {
  fmpq_poly_t min_poly;  /* offset 0,   32 B */
  qqbar_t     theta;     /* offset 32, 104 B */
  u64         deg;       /* offset 136,  8 B */
} BrepNumFieldPrim;

_Static_assert(sizeof(BrepRurVarPow) == 16, "BrepRurVarPow ABI");
_Static_assert(sizeof(BrepRurTerm) == 32, "BrepRurTerm ABI");
_Static_assert(sizeof(BrepRurPoly) == 16, "BrepRurPoly ABI");
_Static_assert(sizeof(BrepRurIneq) == 24, "BrepRurIneq ABI");
_Static_assert(sizeof(BrepRurCert) == 48, "BrepRurCert ABI");
_Static_assert(sizeof(BrepNumFieldPrim) == 144, "BrepNumFieldPrim ABI");

extern u64 leanqbe_brep_rur_check_root(QqbarCtx *qctx, const BrepRurField *nf,
                                       const BrepRurCert *cert, u64 max_prec);
extern u64 leanqbe_brep_nf_prim_sgn(QqbarCtx *qctx, const BrepRurField *nf,
                                    i64 *sgn_out, const fmpq_poly_t *g, u64 max_prec);
extern u64 leanqbe_brep_nfp_reduce(FlintPolyCtx *ctx, fmpq_poly_t *res,
                                   const fmpq_poly_t *a, const BrepNumFieldPrim *nf);
extern u64 leanqbe_brep_nfp_d5_inv(QqbarCtx *qctx, const BrepNumFieldPrim *nf,
                                   fmpq_poly_t *res, const fmpq_poly_t *a, u64 max_prec);
extern u64 leanqbe_brep_nfp_d5_sgn(QqbarCtx *qctx, const BrepNumFieldPrim *nf,
                                   i64 *sgn_out, const fmpq_poly_t *a, u64 max_prec);
#endif /* FLINT_SOLVE_LINK_VERIFIED_RUR_X64 */

#endif /* LEANQBE_BREP_QUERY_FLINT_SOLVE_INTERNAL_H */
