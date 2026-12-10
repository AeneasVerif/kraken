#!/usr/bin/env python3
"""Differential fidelity & strict UBSan/ASan test harness for LeanQbe FLINT poly/mat/mpoly C0.

Extracts verbatim C0 sources from:
  - `LeanQbe/T/Examples/Flint/Src/{Header,PolyHeader,FmpzPoly,FmpqPoly,FmpqMat,FmpzMpoly}.lean`
  - `LeanQbe/T/Std/BigNum/Src/{BigInt,BigRat}.lean`
  - `LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean` (8 unsigned limb primitives)

Compiles every FLINT C0 unit independently with strict C11 GCC + UBSan + ASan
(`-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wno-unused-but-set-variable
-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all`),
links against `Std.BigNum`, and verifies mathematical identities across all 4 modules
(including `Phi_12`/`Phi_105`, resultants, Binet `F_50`/`F_100` in `Q(sqrt(5))`, `Q(zeta_12)`
`xgcd`/`invmod`, Hilbert `H_4..H_7` `det`/`trace`/`charpoly`/Cayley-Hamilton, Swinnerton-Dyer
`S_2`/`S_3`, Vieta ideal reduction, and `fmpz_mpoly_q` canonicalization).
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FLINT_SRC = ROOT / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
BIGNUM_SRC = ROOT / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
LCNF_BN = ROOT / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
C0_H = ROOT / "LeanQbe" / "T" / "Frontend" / "C0"


def extract_c0_str(path: Path, marker: str) -> str:
    txt = path.read_text(encoding="utf-8")
    idx = txt.find(marker)
    if idx < 0:
        raise RuntimeError(f"Marker {marker!r} not found in {path}")
    q = txt.find('"', idx + len(marker))
    if q < 0:
        raise RuntimeError(f"Opening quote not found after {marker!r} in {path}")
    i = q + 1
    out: list[str] = []
    while i < len(txt):
        c = txt[i]
        if c == "\\" and i + 1 < len(txt):
            nxt = txt[i + 1]
            if nxt == '"':
                out.append('"')
                i += 2
                continue
            if nxt == "\\":
                out.append("\\")
                i += 2
                continue
            if nxt == "n":
                out.append("\n")
                i += 2
                continue
        if c == '"':
            return "".join(out)
        out.append(c)
        i += 1
    raise RuntimeError(f"Unterminated string after {marker!r} in {path}")


def extract_bn_prims(path: Path) -> str:
    src = extract_c0_str(path, "rt_r1_c0! rtR1 ")
    names = [
        "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed",
        "bn_cmp", "bn_add", "bn_add_one", "bn_sub",
    ]
    out: list[str] = []
    for nm in names:
        m = re.search(rf"^(?:u64|i64|void)\s+{nm}\s*\([^)]*\)\s*\{{", src, re.M)
        if not m:
            raise RuntimeError(f"Function {nm} not found in {path}")
        start = m.start()
        depth = 0
        j = m.end() - 1
        while j < len(src):
            if src[j] == "{":
                depth += 1
            elif src[j] == "}":
                depth -= 1
                if depth == 0:
                    out.append(src[start : j + 1])
                    break
            j += 1
    return "\n\n".join(out)


HARNESS_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "c0.h"
#include "flint_poly_types.h"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);

/* FmpzPoly */
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern void fmpz_poly_zero(fmpz_poly_t *p);
extern u64 fmpz_poly_one(FlintArena *arena, fmpz_poly_t *p);
extern u64 fmpz_poly_set_si(FlintPolyCtx *ctx, fmpz_poly_t *p, slong v);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_is_zero(const fmpz_poly_t *p);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a,
                         const fmpz_poly_t *b);
extern u64 fmpz_poly_sub(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a,
                         const fmpz_poly_t *b);
extern u64 fmpz_poly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                     const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a,
                         const fmpz_poly_t *b);
extern u64 fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_pseudo_rem(FlintPolyCtx *ctx, fmpz_poly_t *r, const fmpz_poly_t *a,
                                const fmpz_poly_t *b);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a,
                         const fmpz_poly_t *b);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q, const fmpz_poly_t *a,
                              const fmpz_poly_t *b);
extern u64 fmpz_poly_cyclotomic(FlintPolyCtx *ctx, fmpz_poly_t *res, ulong n);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res, const fmpz_poly_t *p,
                                   const BigRat *x);
extern u64 fmpz_poly_resultant(FlintPolyCtx *ctx, const fmpz_poly_t *a, const fmpz_poly_t *b);

/* FmpqPoly */
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);
extern void fmpq_poly_zero(fmpq_poly_t *p);
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a,
                         const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a,
                         const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a,
                         const fmpq_poly_t *b);
extern u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r, const fmpq_poly_t *a,
                         const fmpq_poly_t *b);
extern u64 fmpq_poly_gcd(FlintPolyCtx *ctx, fmpq_poly_t *g, const fmpq_poly_t *a,
                         const fmpq_poly_t *b);
extern u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t,
                          const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a,
                            const fmpq_poly_t *b);

/* FmpqMat */
extern void fmpq_mat_zero(fmpq_mat_t *mat);
extern void fmpq_mat_one(fmpq_mat_t *mat);
extern u64 fmpq_mat_set(fmpq_mat_t *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_equal(BiPool *pool, const fmpq_mat_t *a, const fmpq_mat_t *b);
extern u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat);
extern u64 fmpq_mat_mul(FlintPolyCtx *ctx, fmpq_mat_t *res, const fmpq_mat_t *a,
                        const fmpq_mat_t *b);
extern u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);

/* FmpzMpoly */
extern i64 mpoly_exp_cmp(const u32 *a, const u32 *b, ulong nvars);
extern u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_is_zero(const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_neg(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a,
                          const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a,
                          const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a,
                          const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_divrem_ideal_monic(FlintPolyCtx *ctx, fmpz_mpoly_t *q, fmpz_mpoly_t *r,
                                         const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens,
                                         ulong ngens);
extern u64 fmpz_mpoly_q_is_zero(const fmpz_mpoly_q_t *x);
extern u64 fmpz_mpoly_q_zero(FlintArena *arena, fmpz_mpoly_q_t *x);
extern u64 fmpz_mpoly_q_one(FlintArena *arena, fmpz_mpoly_q_t *x);
extern u64 fmpz_mpoly_q_canonicalise(FlintPolyCtx *ctx, fmpz_mpoly_q_t *x);
extern u64 fmpz_mpoly_q_add(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a,
                            const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_sub(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a,
                            const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_mul(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a,
                            const fmpz_mpoly_q_t *b);
extern u64 fmpz_mpoly_q_inv(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a);
extern u64 fmpz_mpoly_q_div(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a,
                            const fmpz_mpoly_q_t *b);

#define ASSERT_TRUE(cond)                                                          \
  do {                                                                             \
    if (!(cond)) {                                                                 \
      fprintf(stderr, "FIDELITY FAIL at line %d: %s\n", __LINE__, #cond);          \
      return 1;                                                                    \
    }                                                                              \
  } while (0)

static u8 *drv_alloc(FlintArena *arena, u64 bytes) {
  if (bytes == 0ULL) bytes = 8ULL;
  u64 aligned = (bytes + 7ULL) & ~7ULL;
  u8 *p = arena->buf + arena->top;
  arena->top += aligned;
  return p;
}

static u64 bi_from_hi_lo12(BiPool *pool, i64 hi, i64 lo) {
  u64 e12 = bi_from_i64(pool, 1000000000000LL);
  return bi_add(pool, bi_mul(pool, bi_from_i64(pool, hi), e12), bi_from_i64(pool, lo));
}

static fmpz_poly_t make_zp(FlintPolyCtx *ctx, const i64 *cs, u64 len) {
  fmpz_poly_t p = { NULL, 0, 0 };
  u64 cap = len ? len : 1ULL;
  p.coeffs = (u64 *)drv_alloc(ctx->arena, cap * sizeof(u64));
  p.alloc = cap;
  p.length = len;
  for (u64 i = 0ULL; i < len; i++) p.coeffs[i] = bi_from_i64(ctx->pool, cs[i]);
  fmpz_poly_normalise(&p);
  return p;
}

static fmpq_poly_t make_qp(FlintPolyCtx *ctx, const i64 *cs, u64 len, i64 den) {
  fmpq_poly_t p = { NULL, BI_ONE, 0, 0 };
  u64 cap = len ? len : 1ULL;
  p.coeffs = (u64 *)drv_alloc(ctx->arena, cap * sizeof(u64));
  p.alloc = cap;
  p.length = len;
  p.den = bi_from_i64(ctx->pool, den);
  for (u64 i = 0ULL; i < len; i++) p.coeffs[i] = bi_from_i64(ctx->pool, cs[i]);
  fmpq_poly_canonicalise(ctx->pool, &p);
  return p;
}

static fmpz_mpoly_t make_mp(FlintPolyCtx *ctx, u64 nvars, u64 nterms, const i64 *cs,
                            const u32 *exps) {
  fmpz_mpoly_t p = { NULL, NULL, nterms, nterms ? nterms : 1ULL, nvars };
  p.coeffs = (u64 *)drv_alloc(ctx->arena, p.alloc * sizeof(u64));
  p.exps = nvars ? (u32 *)drv_alloc(ctx->arena, (p.alloc * nvars) * sizeof(u32)) : NULL;
  for (u64 i = 0ULL; i < nterms; i++) {
    p.coeffs[i] = bi_from_i64(ctx->pool, cs[i]);
    for (u64 v = 0ULL; v < nvars; v++) p.exps[i * nvars + v] = exps[i * nvars + v];
  }
  fmpz_mpoly_sort_combine(ctx, &p);
  return p;
}

int main(void) {
  static u64 pool_buf[2 << 20];
  static u8 arena_buf[16 << 20];
  BiPool pool;
  ASSERT_TRUE(bi_pool_init(&pool, pool_buf, 2ULL << 20, 8192ULL) == 1ULL);
  FlintArena arena = { arena_buf, 0ULL, sizeof(arena_buf) };
  FlintPolyCtx ctx = { &pool, &arena };

  /* ===== 1. FmpzPoly: arithmetic, GCD, divexact, Phi_12/Phi_105, Horner, resultants ===== */
  {
    i64 ca[] = { -6, 0, 6 };       /* 6x^2 - 6 */
    i64 cb[] = { -4, 4 };          /* 4x - 4 */
    fmpz_poly_t a = make_zp(&ctx, ca, 3);
    fmpz_poly_t b = make_zp(&ctx, cb, 2);

    /* content & primitive_part (including negative leading coeff) */
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_content(&pool, &a), bi_from_i64(&pool, 6)) == 0);
    fmpz_poly_t na = { NULL, 0, 0 }, pp = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_neg(&ctx, &na, &a) == 1ULL);
    ASSERT_TRUE(fmpz_poly_primitive_part(&ctx, &pp, &na) == 1ULL);
    i64 cpp[] = { -1, 0, 1 };
    fmpz_poly_t pp_exp = make_zp(&ctx, cpp, 3);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &pp, &pp_exp) == 1ULL);

    /* GCD over Z[x] preserves content */
    fmpz_poly_t g = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_gcd(&ctx, &g, &a, &b) == 1ULL);
    i64 cg_exp[] = { -2, 2 };
    fmpz_poly_t g_exp = make_zp(&ctx, cg_exp, 2);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &g, &g_exp) == 1ULL);

    /* mul, aliasing mul, exact and non-exact divexact */
    fmpz_poly_t ab = { NULL, 0, 0 }, ab_alias = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_mul(&ctx, &ab, &a, &b) == 1ULL);
    ASSERT_TRUE(fmpz_poly_set(&arena, &ab_alias, &a) == 1ULL);
    ASSERT_TRUE(fmpz_poly_mul(&ctx, &ab_alias, &ab_alias, &b) == 1ULL);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &ab, &ab_alias) == 1ULL);

    fmpz_poly_t q = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_divexact(&ctx, &q, &ab, &b) == 1ULL);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &q, &a) == 1ULL);
    i64 c1[] = { 1, 1 };
    fmpz_poly_t p1 = make_zp(&ctx, c1, 2);
    ASSERT_TRUE(fmpz_poly_divexact(&ctx, &q, &b, &p1) == 0ULL);

    /* derivative */
    fmpz_poly_t da = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_derivative(&ctx, &da, &a) == 1ULL);
    i64 cda[] = { 0, 12 };
    fmpz_poly_t da_exp = make_zp(&ctx, cda, 2);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &da, &da_exp) == 1ULL);

    /* pseudo_rem exact identity: lc(b)^2 * (2x^2 + 3x + 1) = (3x + 2)(6x + 5) - 1 */
    i64 cpa[] = { 1, 3, 2 }, cpb[] = { 2, 3 };
    fmpz_poly_t pa = make_zp(&ctx, cpa, 3), pb = make_zp(&ctx, cpb, 2);
    fmpz_poly_t pr = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_pseudo_rem(&ctx, &pr, &pa, &pb) == 1ULL);
    ASSERT_TRUE(pr.length == 1ULL && bi_cmp(&pool, pr.coeffs[0], BI_NEG_ONE) == 0);

    /* Cyclotomic Phi_12, Phi_105, and prod_{d|30} Phi_d(x) == x^30 - 1 */
    fmpz_poly_t phi = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_cyclotomic(&ctx, &phi, 12ULL) == 1ULL);
    i64 cphi12[] = { 1, 0, -1, 0, 1 };
    fmpz_poly_t phi12_exp = make_zp(&ctx, cphi12, 5);
    ASSERT_TRUE(fmpz_poly_equal(&pool, &phi, &phi12_exp) == 1ULL);

    ASSERT_TRUE(fmpz_poly_cyclotomic(&ctx, &phi, 105ULL) == 1ULL);
    ASSERT_TRUE(phi.length == 49ULL);
    ASSERT_TRUE(bi_cmp(&pool, phi.coeffs[7], bi_from_i64(&pool, -2)) == 0);
    ASSERT_TRUE(bi_cmp(&pool, phi.coeffs[41], bi_from_i64(&pool, -2)) == 0);

    fmpz_poly_t prod = { NULL, 0, 0 };
    ASSERT_TRUE(fmpz_poly_one(&arena, &prod) == 1ULL);
    ulong divs30[] = { 1, 2, 3, 5, 6, 10, 15, 30 };
    for (int k = 0; k < 8; k++) {
      fmpz_poly_t pd = { NULL, 0, 0 };
      ASSERT_TRUE(fmpz_poly_cyclotomic(&ctx, &pd, divs30[k]) == 1ULL);
      ASSERT_TRUE(fmpz_poly_mul(&ctx, &prod, &prod, &pd) == 1ULL);
    }
    ASSERT_TRUE(prod.length == 31ULL);
    ASSERT_TRUE(bi_cmp(&pool, prod.coeffs[0], BI_NEG_ONE) == 0);
    ASSERT_TRUE(bi_cmp(&pool, prod.coeffs[30], BI_ONE) == 0);
    for (int k = 1; k < 30; k++) ASSERT_TRUE(prod.coeffs[k] == BI_ZERO);

    /* Evaluate fmpz_poly at fmpq: 2x^3 - 3x + 5 at x = 3/2 => 29/4 */
    i64 cp[] = { 5, -3, 0, 2 };
    fmpz_poly_t pe = make_zp(&ctx, cp, 4);
    BigRat xr, yr, yexp;
    ASSERT_TRUE(br_from_i64_pair(&pool, &xr, 3, 2) == 1ULL);
    ASSERT_TRUE(br_from_i64_pair(&pool, &yexp, 29, 4) == 1ULL);
    ASSERT_TRUE(fmpz_poly_evaluate_fmpq(&pool, &yr, &pe, &xr) == 1ULL);
    ASSERT_TRUE(br_cmp(&pool, &yr, &yexp) == 0);

    /* Resultants: signs, degree drops, negative leading coeff, common factor */
    i64 r1a[] = { -2, 0, 1 }, r1b[] = { 0, 2 };
    fmpz_poly_t p_r1a = make_zp(&ctx, r1a, 3), p_r1b = make_zp(&ctx, r1b, 2);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r1a, &p_r1b),
                       bi_from_i64(&pool, -8)) == 0);

    i64 r2a[] = { -1, 1 }, r2b[] = { -3, 1 };
    fmpz_poly_t p_r2a = make_zp(&ctx, r2a, 2), p_r2b = make_zp(&ctx, r2b, 2);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r2a, &p_r2b),
                       bi_from_i64(&pool, -2)) == 0);

    i64 r3a[] = { -2, 0, 0, 1 }, r3b[] = { -3, 0, 1 }, r4b[] = { -1, 2 };
    fmpz_poly_t p_r3a = make_zp(&ctx, r3a, 4), p_r3b = make_zp(&ctx, r3b, 3),
                p_r4b = make_zp(&ctx, r4b, 2);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r3a, &p_r3b),
                       bi_from_i64(&pool, -23)) == 0);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r3b, &p_r3a),
                       bi_from_i64(&pool, -23)) == 0);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r3a, &p_r4b),
                       bi_from_i64(&pool, 15)) == 0);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r4b, &p_r3a),
                       bi_from_i64(&pool, -15)) == 0);

    i64 r5a[] = { -1, 0, 0, 0, 3 }, r5b[] = { -1, 0, 2 };
    fmpz_poly_t p_r5a = make_zp(&ctx, r5a, 5), p_r5b = make_zp(&ctx, r5b, 3);
    ASSERT_TRUE(bi_cmp(&pool, fmpz_poly_resultant(&ctx, &p_r5a, &p_r5b), BI_ONE) == 0);
    ASSERT_TRUE(fmpz_poly_resultant(&ctx, &a, &b) == BI_ZERO);
  }

  /* ===== 2. FmpqPoly: divrem, gcd, Q(zeta_12) xgcd/invmod, Binet F_50 & F_100 ===== */
  {
    i64 ca[] = { 1, 0, 1 }, cb[] = { -1, 3 };
    fmpq_poly_t a = make_qp(&ctx, ca, 3, 2), b = make_qp(&ctx, cb, 2, 5);
    fmpq_poly_t q = { NULL, BI_ONE, 0, 0 }, r = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_divrem(&ctx, &q, &r, &a, &b) == 1ULL);
    fmpq_poly_t qb = { NULL, BI_ONE, 0, 0 }, recon = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_mul(&ctx, &qb, &q, &b) == 1ULL);
    ASSERT_TRUE(fmpq_poly_add(&ctx, &recon, &qb, &r) == 1ULL);
    ASSERT_TRUE(fmpq_poly_equal(&pool, &recon, &a) == 1ULL);
    ASSERT_TRUE(r.length < b.length);

    /* Q(zeta_12) = Q[x]/(x^4 - x^2 + 1) */
    i64 cmod[] = { 1, 0, -1, 0, 1 }, celt[] = { 3, -2, 5, 1 };
    fmpq_poly_t modp = make_qp(&ctx, cmod, 5, 1), eltp = make_qp(&ctx, celt, 4, 2);
    fmpq_poly_t g = { NULL, BI_ONE, 0, 0 }, s = { NULL, BI_ONE, 0, 0 },
                t = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_xgcd(&ctx, &g, &s, &t, &eltp, &modp) == 1ULL);
    ASSERT_TRUE(g.length == 1ULL && g.coeffs[0] == BI_ONE && g.den == BI_ONE);
    fmpq_poly_t sa = { NULL, BI_ONE, 0, 0 }, tb = { NULL, BI_ONE, 0, 0 },
                sum = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_mul(&ctx, &sa, &s, &eltp) == 1ULL);
    ASSERT_TRUE(fmpq_poly_mul(&ctx, &tb, &t, &modp) == 1ULL);
    ASSERT_TRUE(fmpq_poly_add(&ctx, &sum, &sa, &tb) == 1ULL);
    ASSERT_TRUE(fmpq_poly_equal(&pool, &sum, &g) == 1ULL);

    fmpq_poly_t inv = { NULL, BI_ONE, 0, 0 }, prod = { NULL, BI_ONE, 0, 0 },
                rem = { NULL, BI_ONE, 0, 0 }, one_p = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_one(&arena, &one_p) == 1ULL);
    ASSERT_TRUE(fmpq_poly_invmod(&ctx, &inv, &eltp, &modp) == 1ULL);
    ASSERT_TRUE(fmpq_poly_mul(&ctx, &prod, &eltp, &inv) == 1ULL);
    ASSERT_TRUE(fmpq_poly_rem(&ctx, &rem, &prod, &modp) == 1ULL);
    ASSERT_TRUE(fmpq_poly_equal(&pool, &rem, &one_p) == 1ULL);

    /* zeta_12^12 == 1 mod Phi_12(x) */
    i64 cz[] = { 0, 1 };
    fmpq_poly_t z = make_qp(&ctx, cz, 2, 1), zp = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_one(&arena, &zp) == 1ULL);
    for (int k = 0; k < 12; k++) {
      ASSERT_TRUE(fmpq_poly_mul(&ctx, &zp, &zp, &z) == 1ULL);
      ASSERT_TRUE(fmpq_poly_rem(&ctx, &zp, &zp, &modp) == 1ULL);
    }
    ASSERT_TRUE(fmpq_poly_equal(&pool, &zp, &one_p) == 1ULL);

    /* Non-trivial gcd and non-invertible invmod */
    i64 cf1[] = { -1, 0, 1 }, cf2[] = { 1, 2, 1 }, cg[] = { 1, 1 };
    fmpq_poly_t pf1 = make_qp(&ctx, cf1, 3, 7), pf2 = make_qp(&ctx, cf2, 3, 3);
    fmpq_poly_t g_exp = make_qp(&ctx, cg, 2, 1);
    ASSERT_TRUE(fmpq_poly_gcd(&ctx, &g, &pf1, &pf2) == 1ULL);
    ASSERT_TRUE(fmpq_poly_equal(&pool, &g, &g_exp) == 1ULL);
    ASSERT_TRUE(fmpq_poly_invmod(&ctx, &inv, &pf2, &pf1) == 0ULL);

    /* Binet F_50 and F_100 (>64-bit promoted BigInt!) in Q(sqrt(5)) = Q[x]/(x^2 - 5) */
    i64 c_min5[] = { -5, 0, 1 }, c_phi[] = { 1, 1 }, c_psi[] = { 1, -1 }, c_sq5[] = { 0, 1 };
    fmpq_poly_t min5 = make_qp(&ctx, c_min5, 3, 1);
    fmpq_poly_t phi = make_qp(&ctx, c_phi, 2, 2);
    fmpq_poly_t psi = make_qp(&ctx, c_psi, 2, 2);
    fmpq_poly_t sq5 = make_qp(&ctx, c_sq5, 2, 1);
    fmpq_poly_t inv_sq5 = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_invmod(&ctx, &inv_sq5, &sq5, &min5) == 1ULL);
    fmpq_poly_t p_phi = { NULL, BI_ONE, 0, 0 }, p_psi = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_poly_one(&arena, &p_phi) == 1ULL);
    ASSERT_TRUE(fmpq_poly_one(&arena, &p_psi) == 1ULL);
    for (int i = 1; i <= 100; i++) {
      ASSERT_TRUE(fmpq_poly_mul(&ctx, &p_phi, &p_phi, &phi) == 1ULL);
      ASSERT_TRUE(fmpq_poly_rem(&ctx, &p_phi, &p_phi, &min5) == 1ULL);
      ASSERT_TRUE(fmpq_poly_mul(&ctx, &p_psi, &p_psi, &psi) == 1ULL);
      ASSERT_TRUE(fmpq_poly_rem(&ctx, &p_psi, &p_psi, &min5) == 1ULL);
      if (i == 50 || i == 100) {
        fmpq_poly_t diff = { NULL, BI_ONE, 0, 0 }, fib = { NULL, BI_ONE, 0, 0 };
        ASSERT_TRUE(fmpq_poly_sub(&ctx, &diff, &p_phi, &p_psi) == 1ULL);
        ASSERT_TRUE(fmpq_poly_mul(&ctx, &fib, &diff, &inv_sq5) == 1ULL);
        ASSERT_TRUE(fmpq_poly_rem(&ctx, &fib, &fib, &min5) == 1ULL);
        ASSERT_TRUE(fib.length == 1ULL && fib.den == BI_ONE);
        if (i == 50) {
          ASSERT_TRUE(bi_cmp(&pool, fib.coeffs[0], bi_from_i64(&pool, 12586269025LL)) == 0);
        } else {
          u64 f100_exp = bi_from_hi_lo12(&pool, 354224848LL, 179261915075LL);
          ASSERT_TRUE((fib.coeffs[0] & 1ULL) == 0ULL); /* Promoted multi-limb BigInt! */
          ASSERT_TRUE(bi_cmp(&pool, fib.coeffs[0], f100_exp) == 0);
        }
      }
    }
  }

  /* ===== 3. FmpqMat: Hilbert H_4..H_7 det, trace, charpoly, Cayley-Hamilton(H_4) ===== */
  {
    BigRat h4_e[16], h5_e[25], h6_e[36], h7_e[49];
    fmpq_mat_t H4 = { h4_e, 4, 4 }, H5 = { h5_e, 5, 5 },
               H6 = { h6_e, 6, 6 }, H7 = { h7_e, 7, 7 };
    ASSERT_TRUE(fmpq_mat_hilbert(&pool, &H4) == 1ULL);
    ASSERT_TRUE(fmpq_mat_hilbert(&pool, &H5) == 1ULL);
    ASSERT_TRUE(fmpq_mat_hilbert(&pool, &H6) == 1ULL);
    ASSERT_TRUE(fmpq_mat_hilbert(&pool, &H7) == 1ULL);

    BigRat tr, tr_exp, det, det_exp;
    ASSERT_TRUE(fmpq_mat_trace(&ctx, &tr, &H4) == 1ULL);
    ASSERT_TRUE(br_from_i64_pair(&pool, &tr_exp, 176, 105) == 1ULL);
    ASSERT_TRUE(br_cmp(&pool, &tr, &tr_exp) == 0);
    ASSERT_TRUE(fmpq_mat_trace(&ctx, &tr, &H5) == 1ULL);
    ASSERT_TRUE(br_from_i64_pair(&pool, &tr_exp, 563, 315) == 1ULL);
    ASSERT_TRUE(br_cmp(&pool, &tr, &tr_exp) == 0);

    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &H4) == 1ULL);
    ASSERT_TRUE(br_from_i64_pair(&pool, &det_exp, 1, 6048000) == 1ULL);
    ASSERT_TRUE(br_cmp(&pool, &det, &det_exp) == 0);

    /* Cayley-Hamilton check: chi_{H4}(H4) == 0! */
    fmpq_poly_t cp4 = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_mat_charpoly(&ctx, &cp4, &H4) == 1ULL);
    ASSERT_TRUE(cp4.length == 5ULL);
    BigRat acc_e[16], pow_e[16], zero_e[16];
    fmpq_mat_t Acc = { acc_e, 4, 4 }, Pow = { pow_e, 4, 4 }, Zero = { zero_e, 4, 4 };
    fmpq_mat_zero(&Acc);
    fmpq_mat_zero(&Zero);
    fmpq_mat_one(&Pow);
    for (u64 k = 0ULL; k < 5ULL; k++) {
      BigRat ck;
      ASSERT_TRUE(br_normalize(&pool, &ck, cp4.coeffs[k], cp4.den) == 1ULL);
      for (u64 idx = 0ULL; idx < 16ULL; idx++) {
        BigRat term;
        ASSERT_TRUE(br_mul(&pool, &term, &ck, &Pow.entries[idx]) == 1ULL);
        ASSERT_TRUE(br_add(&pool, &Acc.entries[idx], &Acc.entries[idx], &term) == 1ULL);
      }
      ASSERT_TRUE(fmpq_mat_mul(&ctx, &Pow, &Pow, &H4) == 1ULL);
    }
    ASSERT_TRUE(fmpq_mat_equal(&pool, &Acc, &Zero) == 1ULL);

    /* H_5, H_6, H_7 determinants + Faddeev-LeVerrier charpoly constant terms */
    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &H5) == 1ULL);
    ASSERT_TRUE(br_from_i64_pair(&pool, &det_exp, 1, 266716800000LL) == 1ULL);
    ASSERT_TRUE(br_cmp(&pool, &det, &det_exp) == 0);
    fmpq_poly_t cp5 = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_mat_charpoly(&ctx, &cp5, &H5) == 1ULL);
    ASSERT_TRUE(cp5.length == 6ULL);
    ASSERT_TRUE(bi_cmp(&pool, bi_mul(&pool, cp5.coeffs[0], det.den),
                       bi_mul(&pool, BI_NEG_ONE, cp5.den)) == 0);

    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &H6) == 1ULL);
    ASSERT_TRUE(det.num == BI_ONE);
    ASSERT_TRUE(bi_cmp(&pool, det.den, bi_from_i64(&pool, 186313420339200000LL)) == 0);
    fmpq_poly_t cp6 = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_mat_charpoly(&ctx, &cp6, &H6) == 1ULL);
    ASSERT_TRUE(cp6.length == 7ULL);
    ASSERT_TRUE(bi_cmp(&pool, bi_mul(&pool, cp6.coeffs[0], det.den),
                       bi_mul(&pool, BI_ONE, cp6.den)) == 0);

    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &H7) == 1ULL);
    ASSERT_TRUE(det.num == BI_ONE);
    ASSERT_TRUE((det.den & 1ULL) == 0ULL); /* 81-bit promoted multi-limb BigInt! */
    u64 d7_exp = bi_from_hi_lo12(&pool, 2067909047925LL, 770649600000LL);
    ASSERT_TRUE(bi_cmp(&pool, det.den, d7_exp) == 0);
    fmpq_poly_t cp7 = { NULL, BI_ONE, 0, 0 };
    ASSERT_TRUE(fmpq_mat_charpoly(&ctx, &cp7, &H7) == 1ULL);
    ASSERT_TRUE(cp7.length == 8ULL);
    ASSERT_TRUE(bi_cmp(&pool, bi_mul(&pool, cp7.coeffs[0], det.den),
                       bi_mul(&pool, BI_NEG_ONE, cp7.den)) == 0);

    /* Edge cases: singular 2x2 and 0x0 */
    BigRat s_e[4];
    fmpq_mat_t Sing = { s_e, 2, 2 }, E0 = { NULL, 0, 0 };
    fmpq_mat_zero(&Sing);
    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &Sing) == 1ULL);
    ASSERT_TRUE(det.num == BI_ZERO && det.den == BI_ONE);
    ASSERT_TRUE(fmpq_mat_det(&ctx, &det, &E0) == 1ULL);
    ASSERT_TRUE(det.num == BI_ONE && det.den == BI_ONE);
  }

  /* ===== 4. FmpzMpoly & FmpzMpolyQ: Swinnerton-Dyer S_2/S_3, Vieta, canonical Q ===== */
  {
    /* S_2 & exact quotient-remainder check */
    i64 cg0[] = { 1, -2 }, cg1[] = { 1, -3 };
    u32 eg0[] = { 2, 0,  0, 0 }, eg1[] = { 0, 2,  0, 0 };
    fmpz_mpoly_t g2[2] = { make_mp(&ctx, 2, 2, cg0, eg0), make_mp(&ctx, 2, 2, cg1, eg1) };
    i64 cs[] = { 1, 1 }; u32 es[] = { 1, 0,  0, 1 };
    fmpz_mpoly_t s1 = make_mp(&ctx, 2, 2, cs, es);
    fmpz_mpoly_t s2 = { NULL, NULL, 0, 0, 2 }, s4 = { NULL, NULL, 0, 0, 2 };
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &s2, &s1, &s1) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &s4, &s2, &s2) == 1ULL);
    fmpz_mpoly_t qs[2] = { { NULL, NULL, 0, 0, 2 }, { NULL, NULL, 0, 0, 2 } };
    fmpz_mpoly_t rem = { NULL, NULL, 0, 0, 2 };
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, qs, &rem, &s4, g2, 2ULL) == 1ULL);
    i64 crexp[] = { 20, 49 }; u32 erexp[] = { 1, 1,  0, 0 };
    fmpz_mpoly_t rem_exp = make_mp(&ctx, 2, 2, crexp, erexp);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &rem, &rem_exp) == 1ULL);
    fmpz_mpoly_t p0 = { NULL, NULL, 0, 0, 2 }, p1 = { NULL, NULL, 0, 0, 2 },
                 recon = { NULL, NULL, 0, 0, 2 };
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &p0, &qs[0], &g2[0]) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &p1, &qs[1], &g2[1]) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &recon, &p0, &p1) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &recon, &recon, &rem) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &recon, &s4) == 1ULL);

    /* Swinnerton-Dyer S_3(x) = x^8 - 40x^6 + 352x^4 - 960x^2 + 576 */
    i64 g3_0c[] = { 1, -2 }, g3_1c[] = { 1, -3 }, g3_2c[] = { 1, -5 };
    u32 g3_0e[] = { 2, 0, 0,  0, 0, 0 };
    u32 g3_1e[] = { 0, 2, 0,  0, 0, 0 };
    u32 g3_2e[] = { 0, 0, 2,  0, 0, 0 };
    fmpz_mpoly_t g3[3] = {
      make_mp(&ctx, 3, 2, g3_0c, g3_0e),
      make_mp(&ctx, 3, 2, g3_1c, g3_1e),
      make_mp(&ctx, 3, 2, g3_2c, g3_2e)
    };
    i64 s3c[] = { 1, 1, 1 }; u32 s3e[] = { 1, 0, 0,  0, 1, 0,  0, 0, 1 };
    fmpz_mpoly_t x = make_mp(&ctx, 3, 3, s3c, s3e);
    fmpz_mpoly_t x2 = { NULL, NULL, 0, 0, 3 }, x4 = { NULL, NULL, 0, 0, 3 },
                 x6 = { NULL, NULL, 0, 0, 3 }, x8 = { NULL, NULL, 0, 0, 3 };
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &x2, &x, &x) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, NULL, &x2, &x2, g3, 3ULL) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &x4, &x2, &x2) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, NULL, &x4, &x4, g3, 3ULL) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &x6, &x4, &x2) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, NULL, &x6, &x6, g3, 3ULL) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &x8, &x4, &x4) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, NULL, &x8, &x8, g3, 3ULL) == 1ULL);

    i64 cm40[] = { -40 }, c352[] = { 352 }, cm960[] = { -960 }, c576[] = { 576 };
    u32 e000[] = { 0, 0, 0 };
    fmpz_mpoly_t acc = { NULL, NULL, 0, 0, 3 }, tmp = { NULL, NULL, 0, 0, 3 };
    fmpz_mpoly_t p_m40 = make_mp(&ctx, 3, 1, cm40, e000);
    fmpz_mpoly_t p_352 = make_mp(&ctx, 3, 1, c352, e000);
    fmpz_mpoly_t p_m960 = make_mp(&ctx, 3, 1, cm960, e000);
    fmpz_mpoly_t p_576 = make_mp(&ctx, 3, 1, c576, e000);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &tmp, &p_m40, &x6) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &acc, &x8, &tmp) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &tmp, &p_352, &x4) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &acc, &acc, &tmp) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_mul(&ctx, &tmp, &p_m960, &x2) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &acc, &acc, &tmp) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_add(&ctx, &acc, &acc, &p_576) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_is_zero(&acc) == 1ULL);

    /* Vieta triangular reduction for roots of (t-1)(t-2)(t-3) = t^3 - 6t^2 + 11t - 6:
       e1 = 6, e2 = 11, e3 = 6 => r1^3 + r2^3 + r3^3 = 1 + 8 + 27 = 36! */
    i64 v0c[] = { 1, 1, 1, -6 };
    u32 v0e[] = { 1, 0, 0,  0, 1, 0,  0, 0, 1,  0, 0, 0 };
    i64 v1c[] = { 1, 1, -6, 1, -6, 11 };
    u32 v1e[] = { 0, 2, 0,  0, 1, 1,  0, 1, 0,  0, 0, 2,  0, 0, 1,  0, 0, 0 };
    i64 v2c[] = { 1, -6, 11, -6 };
    u32 v2e[] = { 0, 0, 3,  0, 0, 2,  0, 0, 1,  0, 0, 0 };
    fmpz_mpoly_t vieta[3] = {
      make_mp(&ctx, 3, 4, v0c, v0e),
      make_mp(&ctx, 3, 6, v1c, v1e),
      make_mp(&ctx, 3, 4, v2c, v2e)
    };
    i64 psum3c[] = { 1, 1, 1 };
    u32 psum3e[] = { 3, 0, 0,  0, 3, 0,  0, 0, 3 };
    fmpz_mpoly_t psum3 = make_mp(&ctx, 3, 3, psum3c, psum3e);
    fmpz_mpoly_t vrem = { NULL, NULL, 0, 0, 3 };
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_monic(&ctx, NULL, &vrem, &psum3, vieta, 3ULL) == 1ULL);
    ASSERT_TRUE(vrem.length == 1ULL);
    ASSERT_TRUE(bi_cmp(&pool, vrem.coeffs[0], bi_from_i64(&pool, 36)) == 0);

    /* fmpz_mpoly_q: rational identities + univariate GCD + multivariate factor cancel */
    i64 c_1[] = { 1 }, c_xm1[] = { 1, -1 }, c_xp1[] = { 1, 1 };
    i64 c_x2m1[] = { 1, -1 }, c_2x[] = { 2 }, c_x2p2xp1[] = { 1, 2, 1 };
    u32 e_0[] = { 0 }, e_1[] = { 1 }, e_10[] = { 1, 0 }, e_20[] = { 2, 0 }, e_210[] = { 2, 1, 0 };
    fmpz_mpoly_q_t qa = { make_mp(&ctx, 1, 1, c_1, e_0), make_mp(&ctx, 1, 2, c_xm1, e_10) };
    fmpz_mpoly_q_t qb = { make_mp(&ctx, 1, 1, c_1, e_0), make_mp(&ctx, 1, 2, c_xp1, e_10) };
    fmpz_mpoly_q_t qc = { make_mp(&ctx, 1, 2, c_x2m1, e_20), make_mp(&ctx, 1, 1, c_2x, e_1) };
    fmpz_mpoly_q_t qsum = { { NULL, NULL, 0, 0, 1 }, { NULL, NULL, 0, 0, 1 } };
    fmpz_mpoly_q_t qres = { { NULL, NULL, 0, 0, 1 }, { NULL, NULL, 0, 0, 1 } };
    ASSERT_TRUE(fmpz_mpoly_q_add(&ctx, &qsum, &qa, &qb) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_q_mul(&ctx, &qres, &qsum, &qc) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_is_one(&pool, &qres.num) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_is_one(&pool, &qres.den) == 1ULL);

    fmpz_mpoly_q_t qcan = { make_mp(&ctx, 1, 2, c_x2m1, e_20),
                            make_mp(&ctx, 1, 3, c_x2p2xp1, e_210) };
    ASSERT_TRUE(fmpz_mpoly_q_canonicalise(&ctx, &qcan) == 1ULL);
    fmpz_mpoly_t xm1_exp = make_mp(&ctx, 1, 2, c_xm1, e_10);
    fmpz_mpoly_t xp1_exp = make_mp(&ctx, 1, 2, c_xp1, e_10);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &qcan.num, &xm1_exp) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &qcan.den, &xp1_exp) == 1ULL);

    /* Multivariate monomial + content + sign + exact factor cancellation:
       (-6 x^2 y^2 (x + y)) / (9 x y (x + y)) => (-2 x y) / 3 */
    i64 mn_c[] = { -6, -6 }, md_c[] = { 9, 9 }, exp_mn_c[] = { -2 }, exp_md_c[] = { 3 };
    u32 mn_e[] = { 3, 2,  2, 3 }, md_e[] = { 2, 1,  1, 2 };
    u32 exp_mn_e[] = { 1, 1 }, exp_md_e[] = { 0, 0 };
    fmpz_mpoly_q_t mq = { make_mp(&ctx, 2, 2, mn_c, mn_e), make_mp(&ctx, 2, 2, md_c, md_e) };
    ASSERT_TRUE(fmpz_mpoly_q_canonicalise(&ctx, &mq) == 1ULL);
    fmpz_mpoly_t mq_ne = make_mp(&ctx, 2, 1, exp_mn_c, exp_mn_e);
    fmpz_mpoly_t mq_de = make_mp(&ctx, 2, 1, exp_md_c, exp_md_e);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &mq.num, &mq_ne) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &mq.den, &mq_de) == 1ULL);

    /* inv/div/sub-to-zero and nvars==0 NULL-exps UBSan check */
    fmpz_mpoly_q_t qinv = { { NULL, NULL, 0, 0, 1 }, { NULL, NULL, 0, 0, 1 } };
    ASSERT_TRUE(fmpz_mpoly_q_inv(&ctx, &qinv, &qcan) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_q_inv(&ctx, &qinv, &qinv) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_equal(&pool, &qinv.num, &qcan.num) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_q_div(&ctx, &qres, &qcan, &qcan) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_is_one(&pool, &qres.num) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_q_sub(&ctx, &qres, &qcan, &qcan) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_q_is_zero(&qres) == 1ULL);

    i64 c6[] = { 6 }, c9[] = { 9 };
    fmpz_mpoly_q_t q0 = { make_mp(&ctx, 0, 1, c6, NULL), make_mp(&ctx, 0, 1, c9, NULL) };
    ASSERT_TRUE(fmpz_mpoly_q_canonicalise(&ctx, &q0) == 1ULL);
    ASSERT_TRUE(bi_cmp(&pool, q0.num.coeffs[0], bi_from_i64(&pool, 2)) == 0);
    ASSERT_TRUE(bi_cmp(&pool, q0.den.coeffs[0], bi_from_i64(&pool, 3)) == 0);
  }

  printf("FLINT poly/mat/mpoly differential fidelity suite: PASS "
         "(Phi_12/105, resultants, Binet F_50/F_100, Q(zeta_12), "
         "Hilbert H_4..H_7 + Cayley-Hamilton, Swinnerton-Dyer S_2/S_3, "
         "Vieta, fmpz_mpoly_q; UBSan+ASan+LSan clean)\n");
  return 0;
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="flint_poly_fid_") as tmp:
        td = Path(tmp)
        (td / "c0_std_bignum.h").write_text(
            extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
            encoding="utf-8",
        )
        (td / "flint_types.h").write_text(
            extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
            encoding="utf-8",
        )
        (td / "flint_poly_types.h").write_text(
            extract_c0_str(FLINT_SRC / "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
            encoding="utf-8",
        )

        bn_prims = extract_bn_prims(LCNF_BN)
        bi_limb = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biLimbOps ")
        bi_core = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ")
        br_core = extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ")
        bn_c = td / "bignum.c"
        bn_c.write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + bn_prims + "\n"
            + bi_limb + "\n"
            + bi_core.replace('#include "c0_std_bignum.h"', "") + "\n"
            + br_core.replace('#include "c0_std_bignum.h"', "") + "\n",
            encoding="utf-8",
        )

        flint_units = [
            ("FmpzPoly", "flint_c0! flintFmpzPoly "),
            ("FmpqPoly", "flint_c0! flintFmpqPoly "),
            ("FmpqMat", "flint_c0! flintFmpqMat "),
            ("FmpzMpoly", "flint_c0! flintFmpzMpoly "),
        ]
        strict_flags = [
            "-std=c11", "-O2",
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
            f"-I{C0_H}", f"-I{td}",
        ]
        objs: list[str] = []
        for unit, marker in flint_units:
            cf = td / f"{unit}.c"
            obj = td / f"{unit}.o"
            cf.write_text(
                '#include "c0.h"\n' + extract_c0_str(FLINT_SRC / f"{unit}.lean", marker) + "\n",
                encoding="utf-8",
            )
            subprocess.run(["gcc", *strict_flags, "-c", str(cf), "-o", str(obj)], check=True)
            objs.append(str(obj))

        bn_obj = td / "bignum.o"
        subprocess.run(
            [
                "gcc", "-std=c11", "-O2",
                "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                f"-I{C0_H}", f"-I{td}", "-c", str(bn_c), "-o", str(bn_obj),
            ],
            check=True,
        )
        objs.append(str(bn_obj))

        hf = td / "harness.c"
        h_obj = td / "harness.o"
        hf.write_text(HARNESS_C, encoding="utf-8")
        subprocess.run(["gcc", *strict_flags, "-c", str(hf), "-o", str(h_obj)], check=True)
        objs.append(str(h_obj))

        exe = td / "test_poly_mat_mpoly_fidelity"
        subprocess.run(
            [
                "gcc",
                "-fsanitize=undefined,address,signed-integer-overflow,shift",
                "-fno-sanitize-recover=all",
                *objs, "-o", str(exe),
            ],
            check=True,
        )
        subprocess.run([str(exe)], check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
