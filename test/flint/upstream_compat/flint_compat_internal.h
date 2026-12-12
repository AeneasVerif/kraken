/* Internal shared declarations for the split upstream FLINT 3 / Arb / QQbar /
 * Calcium C11 compatibility shim.
 */
#ifndef LEANQBE_FLINT_COMPAT_INTERNAL_H
#define LEANQBE_FLINT_COMPAT_INTERNAL_H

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

typedef struct { uint64_t s[2]; } compat_rand_s;

/* Global default arena + pool context (defined in flint_compat_core.c). */
extern BiPool       compat_g_pool;
extern FlintArena   compat_g_arena;
extern FlintPolyCtx compat_g_pctx;
extern ArbCtx       compat_g_actx;
extern QqbarCtx     compat_g_qctx;

extern slong compat_g_live_objs;
extern slong compat_g_live_ca_ctxs;

void compat_maybe_reset(void);
void compat_check_ok(u64 ok, const char *fn);

/* Shared verified C0 extern declarations used across compat modules. */
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);
extern u64 arf_set_fmpz_2exp(BiPool *pool, arf_t *res, u64 z, slong e);
extern u64 qqbar_arf_set_mag(BiPool *pool, arf_t *res, const mag_t *m);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p, const acb_t *z, ulong prec);

/* Shared core compat helpers used by poly and ca modules. */
ulong compat_n_randint(compat_rand_s *state, ulong limit);
void compat_fmpz_set_si(u64 *res, slong v);
void compat_fmpz_randtest_unsigned(u64 *f, compat_rand_s *state, slong bits);
void compat_fmpz_randtest(u64 *f, compat_rand_s *state, slong bits);
void compat_fmpz_randtest_not_zero(u64 *f, compat_rand_s *state, slong bits);
void compat_fmpz_print(const u64 *x);
void compat_fmpq_neg(BigRat *res, const BigRat *a);
void compat_fmpq_add(BigRat *res, const BigRat *a, const BigRat *b);
void compat_fmpq_sub(BigRat *res, const BigRat *a, const BigRat *b);
void compat_fmpq_randtest(BigRat *res, compat_rand_s *state, slong bits);
void compat_arf_get_fmpq(BigRat *res, const arf_t *x);
void compat_acb_print(const acb_t *x);

#endif /* LEANQBE_FLINT_COMPAT_INTERNAL_H */
