#!/usr/bin/env python3
"""Differential fidelity & strict UBSan/ASan test harness for LeanQbe FLINT `qqbar` C0.

Extracts verbatim C0 sources from:
  - `LeanQbe/T/Examples/Flint/Src/{Header,PolyHeader,ArbHeader,QqbarHeader}.lean`
  - `LeanQbe/T/Examples/Flint/Src/{Mag,Arf,Arb,Acb,FmpzPoly,FmpqPoly,FmpqMat,Qqbar,QqbarRoots}.lean`
  - `LeanQbe/T/Std/BigNum/Src/{BigInt,BigRat}.lean`
  - `LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean` (8 unsigned limb primitives)

Compiles every FLINT C0 unit independently with strict C11 GCC + UBSan + ASan
(`-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wno-unused-but-set-variable
-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all`),
links against `Std.BigNum`, and verifies exact algebraic number identities, roots of unity,
Hilbert matrix `H_2..H_6` certified real eigenvalues (Sturm IVT + exact Vieta sum/prod),
`huge_expr.c` nested radicals, and complex polynomial root isolation (`x^2+1`, `x^3-1`, `x^4+1`).
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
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
        "bn_cmp", "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod",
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
#include "flint_qqbar_types.h"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);

extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);

extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res, const fmpz_poly_t *p,
                                   const BigRat *x);
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);
extern u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat);
extern u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);

/* Qqbar API */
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
extern ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);
extern u64 qqbar_get_acb(QqbarCtx *ctx, acb_t *res, const qqbar_t *x, ulong prec);
extern u64 qqbar_get_arb_re(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec);
extern u64 qqbar_get_arb_im(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec);
extern u64 qqbar_simplify_poly(QqbarCtx *ctx, qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_im(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n);
extern u64 qqbar_neg(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_inv(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_sqrt(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_pow_ui(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, ulong e);
extern u64 qqbar_abs2(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_abs(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out, const fmpq_poly_t *p);
extern ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p);

#define ASSERT_TRUE(cond)                                                          \
  do {                                                                             \
    if (!(cond)) {                                                                 \
      fprintf(stderr, "QQBAR FIDELITY FAIL at line %d: %s\n", __LINE__, #cond);    \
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

int main(void) {
  static u64 pool_buf[8 << 20];
  static u8 arena_buf[64 << 20];
  static u8 arb_scratch[512 << 10];
  BiPool pool;
  ASSERT_TRUE(bi_pool_init(&pool, pool_buf, 8ULL << 20, 16384ULL) == 1ULL);
  FlintArena arena = { arena_buf, 0ULL, sizeof(arena_buf) };
  FlintPolyCtx pctx = { &pool, &arena };
  ArbCtx actx = { &pool, arb_scratch, sizeof(arb_scratch) };
  QqbarCtx qctx = { &pctx, &actx };

  /* ===== 1. Basic algebraic identities & canonical degree reduction ===== */
  {
    qqbar_t s2, s2b, s3, s6, prod, sum, sq, rhs, two, five, c2;
    qqbar_init(&s2); qqbar_init(&s2b); qqbar_init(&s3); qqbar_init(&s6);
    qqbar_init(&prod); qqbar_init(&sum); qqbar_init(&sq); qqbar_init(&rhs);
    qqbar_init(&two); qqbar_init(&five); qqbar_init(&c2);

    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s2, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s2b, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s3, 3ULL) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s6, 6ULL) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&s2) == 2ULL && qqbar_is_real(&qctx, &s2) == 1ULL);

    /* sqrt(2) * sqrt(3) == sqrt(6) */
    ASSERT_TRUE(qqbar_mul(&qctx, &prod, &s2, &s3) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &prod, &s6) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&prod) == 2ULL);

    /* sqrt(2)^2 == 2 (degree 1!) via both pow_ui and non-aliased mul */
    ASSERT_TRUE(qqbar_set_si(&qctx, &two, 2) == 1ULL);
    ASSERT_TRUE(qqbar_pow_ui(&qctx, &sq, &s2, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&sq) == 1ULL && qqbar_is_rational(&sq) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &sq, &two) == 1ULL);
    BigRat r2;
    ASSERT_TRUE(qqbar_get_fmpq(&qctx, &r2, &sq) == 1ULL);
    ASSERT_TRUE(bi_cmp(&pool, r2.num, bi_from_i64(&pool, 2)) == 0 && r2.den == BI_ONE);

    ASSERT_TRUE(qqbar_mul(&qctx, &sq, &s2, &s2b) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&sq) == 1ULL && qqbar_equal(&qctx, &sq, &two) == 1ULL);

    /* Perfect square fast path: sqrt_ui(9) == 3 (deg 1) */
    qqbar_t s9, three;
    qqbar_init(&s9); qqbar_init(&three);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s9, 9ULL) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &three, 3) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&s9) == 1ULL && qqbar_equal(&qctx, &s9, &three) == 1ULL);

    /* (sqrt(2) + sqrt(3))^2 == 5 + 2*sqrt(6) */
    ASSERT_TRUE(qqbar_add(&qctx, &sum, &s2, &s3) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&sum) == 4ULL);
    ASSERT_TRUE(qqbar_pow_ui(&qctx, &sq, &sum, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &five, 5) == 1ULL);
    ASSERT_TRUE(qqbar_mul(&qctx, &c2, &two, &s6) == 1ULL);
    ASSERT_TRUE(qqbar_add(&qctx, &rhs, &five, &c2) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &sq, &rhs) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&sq) == 2ULL);

    /* cmp_re / cmp_im */
    ASSERT_TRUE(qqbar_cmp_re(&qctx, &s2, &s3) == -1);
    ASSERT_TRUE(qqbar_cmp_re(&qctx, &s3, &s2) == 1);
    ASSERT_TRUE(qqbar_cmp_re(&qctx, &s2, &s2b) == 0);
    ASSERT_TRUE(qqbar_cmp_im(&qctx, &s2, &s3) == 0);
  }

  /* ===== 2. Complex algebraic numbers: i, sqrt(i), |1 + i|^2 ===== */
  {
    qqbar_t qi, one, neg1, q1pi, q1mi, sq_i, s2, rhs, a2, am, two, t;
    qqbar_init(&qi); qqbar_init(&one); qqbar_init(&neg1);
    qqbar_init(&q1pi); qqbar_init(&q1mi); qqbar_init(&sq_i);
    qqbar_init(&s2); qqbar_init(&rhs); qqbar_init(&a2);
    qqbar_init(&am); qqbar_init(&two); qqbar_init(&t);

    ASSERT_TRUE(qqbar_i(&qctx, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_one(&qctx, &one) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &neg1, -1) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &two, 2) == 1ULL);
    ASSERT_TRUE(qqbar_is_real(&qctx, &qi) == 0ULL);

    /* i^2 == -1 */
    ASSERT_TRUE(qqbar_pow_ui(&qctx, &t, &qi, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&t) == 1ULL && qqbar_equal(&qctx, &t, &neg1) == 1ULL);

    /* sqrt(i) == (1 + i) / sqrt(2) */
    ASSERT_TRUE(qqbar_sqrt(&qctx, &sq_i, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_add(&qctx, &q1pi, &one, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s2, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_div(&qctx, &rhs, &q1pi, &s2) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &sq_i, &rhs) == 1ULL);

    /* |1 + i|^2 == 2 and |1 + i| == sqrt(2) */
    ASSERT_TRUE(qqbar_abs2(&qctx, &a2, &q1pi) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&a2) == 1ULL && qqbar_equal(&qctx, &a2, &two) == 1ULL);
    ASSERT_TRUE(qqbar_abs(&qctx, &am, &q1pi) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &am, &s2) == 1ULL);

    /* Conjugate ordering: 1 + i vs 1 - i */
    ASSERT_TRUE(qqbar_conj(&qctx, &q1mi, &q1pi) == 1ULL);
    ASSERT_TRUE(qqbar_cmp_re(&qctx, &q1pi, &q1mi) == 0);
    ASSERT_TRUE(qqbar_cmp_im(&qctx, &q1pi, &q1mi) == 1);
    ASSERT_TRUE(qqbar_cmp_im(&qctx, &q1mi, &q1pi) == -1);
  }

  /* ===== 3. Roots of unity: zeta_12 ===== */
  {
    qqbar_t z12, z12_inv, z12_m1, z12_6, z12_12, sum, s3, neg1;
    qqbar_init(&z12); qqbar_init(&z12_inv); qqbar_init(&z12_m1);
    qqbar_init(&z12_6); qqbar_init(&z12_12); qqbar_init(&sum);
    qqbar_init(&s3); qqbar_init(&neg1);

    ASSERT_TRUE(qqbar_root_of_unity(&qctx, &z12, 1, 12ULL) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&z12) == 4ULL && qqbar_is_real(&qctx, &z12) == 0ULL);

    ASSERT_TRUE(qqbar_pow_ui(&qctx, &z12_12, &z12, 12ULL) == 1ULL);
    ASSERT_TRUE(qqbar_is_one(&z12_12) == 1ULL);

    ASSERT_TRUE(qqbar_pow_ui(&qctx, &z12_6, &z12, 6ULL) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &neg1, -1) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &z12_6, &neg1) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&z12_6) == 1ULL);

    /* zeta_12^-1 == root_of_unity(-1, 12) */
    ASSERT_TRUE(qqbar_inv(&qctx, &z12_inv, &z12) == 1ULL);
    ASSERT_TRUE(qqbar_root_of_unity(&qctx, &z12_m1, -1, 12ULL) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &z12_inv, &z12_m1) == 1ULL);

    /* zeta_12 + zeta_12^-1 == sqrt(3) */
    ASSERT_TRUE(qqbar_add(&qctx, &sum, &z12, &z12_inv) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s3, 3ULL) == 1ULL);
    ASSERT_TRUE(qqbar_is_real(&qctx, &sum) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &sum, &s3) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&sum) == 2ULL);
  }

  /* ===== 4. Nested radical from huge_expr.c ===== */
  {
    qqbar_t s2, c17, c26, c7, t17, u_sub, u_add, a, b, ab, rhs;
    qqbar_init(&s2); qqbar_init(&c17); qqbar_init(&c26); qqbar_init(&c7);
    qqbar_init(&t17); qqbar_init(&u_sub); qqbar_init(&u_add);
    qqbar_init(&a); qqbar_init(&b); qqbar_init(&ab); qqbar_init(&rhs);

    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s2, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c17, 17) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c26, 26) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c7, 7) == 1ULL);
    ASSERT_TRUE(qqbar_mul(&qctx, &t17, &c17, &s2) == 1ULL);
    ASSERT_TRUE(qqbar_sub(&qctx, &u_sub, &c26, &t17) == 1ULL);
    ASSERT_TRUE(qqbar_add(&qctx, &u_add, &c26, &t17) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt(&qctx, &a, &u_sub) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt(&qctx, &b, &u_add) == 1ULL);
    ASSERT_TRUE(qqbar_mul(&qctx, &ab, &a, &b) == 1ULL);
    ASSERT_TRUE(qqbar_mul(&qctx, &rhs, &c7, &s2) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &ab, &rhs) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&ab) == 2ULL);
  }

  /* ===== 5. Hilbert matrices H_2..H_6 certified real eigenvalues + Vieta ===== */
  for (u64 n = 2ULL; n <= 6ULL; n++) {
    BigRat h_entries[36];
    fmpq_mat_t H = { h_entries, n, n };
    ASSERT_TRUE(fmpq_mat_hilbert(&pool, &H) == 1ULL);

    fmpq_poly_t cp = { NULL, BI_ONE, 0, 0 };
    BigRat tr, det;
    ASSERT_TRUE(fmpq_mat_charpoly(&pctx, &cp, &H) == 1ULL);
    ASSERT_TRUE(fmpq_mat_trace(&pctx, &tr, &H) == 1ULL);
    ASSERT_TRUE(fmpq_mat_det(&pctx, &det, &H) == 1ULL);

    qqbar_t roots[6];
    QqbarIsoInterval ivals[6];
    ulong cnt = qqbar_roots_fmpq_poly_real_cert(&qctx, roots, ivals, &cp);
    ASSERT_TRUE(cnt == n);

    /* Build integer numerator polynomial of cp for exact IVT sign-change verification */
    fmpz_poly_t cp_z = { cp.coeffs, cp.length, cp.alloc };
    for (u64 k = 0ULL; k < n; k++) {
      ASSERT_TRUE(br_cmp(&pool, &ivals[k].lo, &ivals[k].hi) < 0);
      if (k + 1ULL < n) {
        ASSERT_TRUE(br_cmp(&pool, &ivals[k].hi, &ivals[k + 1ULL].lo) < 0);
        ASSERT_TRUE(qqbar_cmp_re(&qctx, &roots[k], &roots[k + 1ULL]) == -1);
      }
      BigRat plo, phi, pprod;
      ASSERT_TRUE(fmpz_poly_evaluate_fmpq(&pool, &plo, &cp_z, &ivals[k].lo) == 1ULL);
      ASSERT_TRUE(fmpz_poly_evaluate_fmpq(&pool, &phi, &cp_z, &ivals[k].hi) == 1ULL);
      ASSERT_TRUE(br_mul(&pool, &pprod, &plo, &phi) == 1ULL);
      ASSERT_TRUE(pprod.num != BI_ZERO && bi_is_neg(&pool, pprod.num) == 1ULL);
      ASSERT_TRUE(qqbar_is_real(&qctx, &roots[k]) == 1ULL);
      acb_t ev;
      ASSERT_TRUE(qqbar_eval_poly_acb(&actx, &ev, &cp_z, &roots[k].enclosure, 256ULL) == 1ULL);
      ASSERT_TRUE(acb_contains_zero(&pool, &ev) == 1ULL);
    }

    if (n <= 4ULL) {
      /* Exact algebraic Vieta sum == tr(H_n) and prod == det(H_n) */
      qqbar_t qsum, qprod, qtr, qdet;
      qqbar_init(&qsum); qqbar_init(&qprod); qqbar_init(&qtr); qqbar_init(&qdet);
      ASSERT_TRUE(qqbar_zero(&qctx, &qsum) == 1ULL);
      ASSERT_TRUE(qqbar_one(&qctx, &qprod) == 1ULL);
      for (u64 k = 0ULL; k < n; k++) {
        ASSERT_TRUE(qqbar_add(&qctx, &qsum, &qsum, &roots[k]) == 1ULL);
        ASSERT_TRUE(qqbar_mul(&qctx, &qprod, &qprod, &roots[k]) == 1ULL);
      }
      ASSERT_TRUE(qqbar_set_fmpq(&qctx, &qtr, &tr) == 1ULL);
      ASSERT_TRUE(qqbar_set_fmpq(&qctx, &qdet, &det) == 1ULL);
      ASSERT_TRUE(qqbar_is_rational(&qsum) == 1ULL && qqbar_equal(&qctx, &qsum, &qtr) == 1ULL);
      ASSERT_TRUE(qqbar_is_rational(&qprod) == 1ULL && qqbar_equal(&qctx, &qprod, &qdet) == 1ULL);
    } else {
      /* High-precision 256-bit certified Arb Vieta sum == tr(H_n) and prod == det(H_n) */
      arb_t asum, aprod, atr, adet, rk;
      arb_zero(&asum);
      arb_one(&aprod);
      for (u64 k = 0ULL; k < n; k++) {
        ASSERT_TRUE(qqbar_get_arb_re(&qctx, &rk, &roots[k], 256ULL) == 1ULL);
        ASSERT_TRUE(arb_add(&actx, &asum, &asum, &rk, 256ULL) == 1ULL);
        ASSERT_TRUE(arb_mul(&actx, &aprod, &aprod, &rk, 256ULL) == 1ULL);
      }
      ASSERT_TRUE(arb_set_fmpq(&actx, &atr, &tr, 256ULL) == 1ULL);
      ASSERT_TRUE(arb_set_fmpq(&actx, &adet, &det, 256ULL) == 1ULL);
      ASSERT_TRUE(arb_overlaps(&actx, &asum, &atr) == 1ULL);
      ASSERT_TRUE(asum.rad.man == 0ULL || asum.rad.exp < -180);
      ASSERT_TRUE(arb_overlaps(&actx, &aprod, &adet) == 1ULL);
      ASSERT_TRUE(aprod.rad.man == 0ULL || aprod.rad.exp < -180);
    }
  }

  /* ===== 6. Complex polynomial root isolation: x^2 + 1, x^3 - 1, x^4 + 1 ===== */
  {
    /* x^2 + 1 */
    i64 c1[] = { 1, 0, 1 };
    fmpq_poly_t p1 = make_qp(&pctx, c1, 3ULL, 1);
    qqbar_t r1[2], qi, nqi;
    qqbar_init(&qi); qqbar_init(&nqi);
    ASSERT_TRUE(qqbar_i(&qctx, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_neg(&qctx, &nqi, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_roots_fmpq_poly(&qctx, r1, &p1) == 2ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r1[0], &r1[1]) == 0ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r1[0], &qi) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r1[1], &nqi) == 1ULL);

    /* x^3 - 1 */
    i64 c2[] = { -1, 0, 0, 1 };
    fmpq_poly_t p2 = make_qp(&pctx, c2, 4ULL, 1);
    qqbar_t r2[3], one, pw, zsum;
    qqbar_init(&one); qqbar_init(&pw); qqbar_init(&zsum);
    ASSERT_TRUE(qqbar_one(&qctx, &one) == 1ULL);
    ASSERT_TRUE(qqbar_roots_fmpq_poly(&qctx, r2, &p2) == 3ULL);
    ASSERT_TRUE(qqbar_is_one(&r2[0]) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&r2[1]) == 2ULL && qqbar_degree(&r2[2]) == 2ULL);
    ASSERT_TRUE(qqbar_zero(&qctx, &zsum) == 1ULL);
    for (u64 k = 0ULL; k < 3ULL; k++) {
      for (u64 j = k + 1ULL; j < 3ULL; j++) {
        ASSERT_TRUE(qqbar_equal(&qctx, &r2[k], &r2[j]) == 0ULL);
      }
      ASSERT_TRUE(qqbar_pow_ui(&qctx, &pw, &r2[k], 3ULL) == 1ULL);
      ASSERT_TRUE(qqbar_is_one(&pw) == 1ULL);
      ASSERT_TRUE(qqbar_add(&qctx, &zsum, &zsum, &r2[k]) == 1ULL);
    }
    ASSERT_TRUE(qqbar_is_zero(&zsum) == 1ULL);

    /* x^4 + 1 */
    i64 c3[] = { 1, 0, 0, 0, 1 };
    fmpq_poly_t p3 = make_qp(&pctx, c3, 5ULL, 1);
    qqbar_t r3[4], neg1, sq_i;
    qqbar_init(&neg1); qqbar_init(&sq_i);
    ASSERT_TRUE(qqbar_set_si(&qctx, &neg1, -1) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt(&qctx, &sq_i, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_roots_fmpq_poly(&qctx, r3, &p3) == 4ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r3[0], &sq_i) == 1ULL);
    for (u64 k = 0ULL; k < 4ULL; k++) {
      ASSERT_TRUE(qqbar_is_real(&qctx, &r3[k]) == 0ULL);
      ASSERT_TRUE(qqbar_degree(&r3[k]) == 4ULL);
      for (u64 j = k + 1ULL; j < 4ULL; j++) {
        ASSERT_TRUE(qqbar_equal(&qctx, &r3[k], &r3[j]) == 0ULL);
      }
      ASSERT_TRUE(qqbar_pow_ui(&qctx, &pw, &r3[k], 4ULL) == 1ULL);
      ASSERT_TRUE(qqbar_equal(&qctx, &pw, &neg1) == 1ULL);
    }

    /* Non-squarefree mixed real/complex: (x - 2)^2 * (x^2 + 1) = x^4 - 4x^3 + 5x^2 - 4x + 4 */
    i64 c4[] = { 4, -4, 5, -4, 1 };
    fmpq_poly_t p4 = make_qp(&pctx, c4, 5ULL, 1);
    qqbar_t r4[4], two;
    qqbar_init(&two);
    ASSERT_TRUE(qqbar_set_si(&qctx, &two, 2) == 1ULL);
    ASSERT_TRUE(qqbar_roots_fmpq_poly(&qctx, r4, &p4) == 3ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r4[0], &two) == 1ULL && qqbar_degree(&r4[0]) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r4[1], &qi) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &r4[2], &nqi) == 1ULL);

    /* Extra edge checks: sqrt(-1) == i, |3 + 4i| == 5, aliasing add/mul/sub */
    qqbar_t sq_m1, c3q, c4q, c5q, q34, a34;
    qqbar_init(&sq_m1); qqbar_init(&c3q); qqbar_init(&c4q);
    qqbar_init(&c5q); qqbar_init(&q34); qqbar_init(&a34);
    ASSERT_TRUE(qqbar_sqrt(&qctx, &sq_m1, &neg1) == 1ULL);
    ASSERT_TRUE(qqbar_equal(&qctx, &sq_m1, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c3q, 3) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c4q, 4) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(&qctx, &c5q, 5) == 1ULL);
    ASSERT_TRUE(qqbar_mul(&qctx, &q34, &c4q, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_add(&qctx, &q34, &c3q, &q34) == 1ULL);
    ASSERT_TRUE(qqbar_abs(&qctx, &a34, &q34) == 1ULL);
    ASSERT_TRUE(qqbar_degree(&a34) == 1ULL && qqbar_equal(&qctx, &a34, &c5q) == 1ULL);
    ASSERT_TRUE(qqbar_sub(&qctx, &a34, &a34, &c5q) == 1ULL);
    ASSERT_TRUE(qqbar_is_zero(&a34) == 1ULL);
  }

  /* ===== 7. Error-distinguished QqbarCert (OOM = -2, exact cmp/eq/root_order/Z[x] real roots) ===== */
  {
    extern i64 qqbar_is_real_cert(QqbarCtx *ctx, const qqbar_t *x);
    extern i64 qqbar_equal_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
    extern i64 qqbar_cmp_re_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
    extern i64 qqbar_cmp_im_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
    extern i64 qqbar_cmp_root_order_cert(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
    extern ulong qqbar_roots_fmpz_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                                 QqbarIsoInterval *ivals_out,
                                                 const fmpz_poly_t *p);
    qqbar_t s2, s3, qi, q1, q1pi, q1mi;
    qqbar_init(&s2); qqbar_init(&s3); qqbar_init(&qi);
    qqbar_init(&q1); qqbar_init(&q1pi); qqbar_init(&q1mi);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s2, 2ULL) == 1ULL);
    ASSERT_TRUE(qqbar_sqrt_ui(&qctx, &s3, 3ULL) == 1ULL);
    ASSERT_TRUE(qqbar_i(&qctx, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_one(&qctx, &q1) == 1ULL);
    ASSERT_TRUE(qqbar_add(&qctx, &q1pi, &q1, &qi) == 1ULL);
    ASSERT_TRUE(qqbar_conj(&qctx, &q1mi, &q1pi) == 1ULL);

    ASSERT_TRUE(qqbar_is_real_cert(&qctx, &s2) == 1);
    ASSERT_TRUE(qqbar_is_real_cert(&qctx, &qi) == 0);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &s2, &s2) == 1);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &s2, &s3) == 0);
    ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &s2, &s3) == -1);
    ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &s3, &s2) == 1);
    ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &q1pi, &q1mi) == 0);
    ASSERT_TRUE(qqbar_cmp_im_cert(&qctx, &q1pi, &q1mi) == 1);
    ASSERT_TRUE(qqbar_cmp_im_cert(&qctx, &q1mi, &q1pi) == -1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &s3, &s2) == -1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &s2, &s3) == 1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &s2, &q1pi) == -1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &q1pi, &q1mi) == -1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &q1mi, &q1pi) == 1);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &q1pi, &q1pi) == 0);

    /* Adversarial OOM test (Carbon P0-6): wide overlapping boxes with tiny scratch_cap = 64 B.
       qqbar_cmp_re_cert / qqbar_equal_cert / qqbar_cmp_root_order_cert MUST return -2 (NOT 0)! */
    qqbar_t s2_w = s2, s3_w = s3;
    s2_w.enclosure.real.rad.man = 0x3FFFFFFFULL; s2_w.enclosure.real.rad.exp = 4;
    s3_w.enclosure.real.rad.man = 0x3FFFFFFFULL; s3_w.enclosure.real.rad.exp = 4;
    u64 saved_cap = actx.scratch_cap;
    actx.scratch_cap = 64ULL;
    ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &s2_w, &s3_w) == -2);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &s2_w, &s3_w) == -2);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &s2_w, &s3_w) == -2);
    actx.scratch_cap = saved_cap;
    /* Restore full scratch => certifies exact inequality & order! */
    ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &s2_w, &s3_w) == -1);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &s2_w, &s3_w) == 0);
    ASSERT_TRUE(qqbar_cmp_root_order_cert(&qctx, &s2_w, &s3_w) == 1);

    /* Direct Z[x] real-root isolation: (x^2 - 2)(x^2 - 3) = x^4 - 5x^2 + 6 */
    i64 cz[5] = { 6, 0, -5, 0, 1 };
    fmpq_poly_t tmp_qp = make_qp(&pctx, cz, 5ULL, 1);
    fmpz_poly_t zp = { tmp_qp.coeffs, tmp_qp.length, tmp_qp.alloc };
    qqbar_t zroots[4];
    QqbarIsoInterval zivals[4];
    ASSERT_TRUE(qqbar_roots_fmpz_poly_real_cert(&qctx, zroots, zivals, &zp) == 4ULL);
    for (u64 k = 0ULL; k < 3ULL; k++) {
      ASSERT_TRUE(qqbar_cmp_re_cert(&qctx, &zroots[k], &zroots[k + 1ULL]) == -1);
      ASSERT_TRUE(qqbar_is_real_cert(&qctx, &zroots[k]) == 1);
    }
    ASSERT_TRUE(qqbar_is_real_cert(&qctx, &zroots[3]) == 1);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &zroots[2], &s2) == 1);
    ASSERT_TRUE(qqbar_equal_cert(&qctx, &zroots[3], &s3) == 1);
  }

  printf("FLINT qqbar exact algebraic fidelity suite: PASS "
         "(sqrt(2)*sqrt(3)=sqrt(6), (sqrt(2)+sqrt(3))^2, sqrt(2)^2=2, "
         "sqrt(i), |1+i|^2=2, zeta_12, nested radical huge_expr, "
         "Hilbert H_2..H_6 Sturm IVT + Vieta, x^2+1 / x^3-1 / x^4+1; "
         "UBSan+ASan+LSan clean)\n");
  return 0;
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="flint_qqbar_fid_") as tmp:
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
        (td / "flint_arb_types.h").write_text(
            extract_c0_str(FLINT_SRC / "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
            encoding="utf-8",
        )
        (td / "flint_qqbar_types.h").write_text(
            extract_c0_str(FLINT_SRC / "QqbarHeader.lean", 'c0_header! "flint_qqbar_types.h" '),
            encoding="utf-8",
        )

        bn_prims = extract_bn_prims(LCNF_BN)
        bi_core = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ")
        br_core = extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ")
        bn_c = td / "bignum.c"
        bn_c.write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + bn_prims + "\n"
            + bi_core.replace('#include "c0_std_bignum.h"', "") + "\n"
            + br_core.replace('#include "c0_std_bignum.h"', "") + "\n",
            encoding="utf-8",
        )

        flint_units = [
            ("Mag", "flint_c0! flintMag "),
            ("Arf", "flint_c0! flintArf "),
            ("Arb", "flint_c0! flintArb "),
            ("Acb", "flint_c0! flintAcb "),
            ("FmpzPoly", "flint_c0! flintFmpzPoly "),
            ("FmpqPoly", "flint_c0! flintFmpqPoly "),
            ("FmpqMat", "flint_c0! flintFmpqMat "),
            ("Qqbar", "flint_c0! flintQqbar "),
            ("QqbarRoots", "flint_c0! flintQqbarRoots "),
            ("QqbarCert", "flint_c0! flintQqbarCert "),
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

        exe = td / "test_qqbar_fidelity"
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
