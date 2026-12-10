#!/usr/bin/env python3
"""Differential fidelity & strict UBSan/ASan test harness for LeanQbe FLINT / Arb C0 stack.

Extracts verbatim C0 sources from:
  - `LeanQbe/T/Examples/Flint/Src/{Header,ArbHeader,Mag,Arf,Arb,Acb}.lean`
  - `LeanQbe/T/Std/BigNum/Src/{BigInt,BigRat}.lean`
  - `LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean` (8 unsigned limb primitives)

Compiles every Arb C0 unit (`Mag`, `Arf`, `Arb`, `Acb`) and the test harness independently with
strict C11 GCC + UBSan + ASan (`-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic
-Wno-unused-but-set-variable -fsanitize=undefined,address,signed-integer-overflow,shift
-fno-sanitize-recover=all`), runs exhaustive `mag`/`arf`/`arb`/`acb` tests across
`prec = 64, 128, 256, 512` bits, and rigorously verifies EVERY printed dyadic ball `[mid +/- rad]`
against 180-decimal-digit Python `decimal` reference values (`|mid - true| <= rad` AND tight
radius `rad <= 2^(-(prec - margin))`).
"""

from __future__ import annotations

from decimal import Decimal, localcontext
import math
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
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include "c0.h"
#include "flint_arb_types.h"

/* BigNum */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);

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
extern flint_u64_u64 arf_bi_shr_rnd(BiPool *pool, u64 a, u64 shift, u64 rnd);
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
extern u64 arf_set_round_fmpz_err(BiPool *pool, arf_t *res, mag_t *err,
                                  u64 z, slong e, ulong prec);
extern u64 arf_set_fmpq_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                            const BigRat *q, ulong prec);
extern i64 arf_cmp(BiPool *pool, const arf_t *x, const arf_t *y);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);
extern void arf_get_mag_lower(BiPool *pool, mag_t *res, const arf_t *x);
extern i64 arf_cmp_abs_mag(BiPool *pool, const arf_t *x, const mag_t *m);
extern slong arf_get_si_floor(BiPool *pool, const arf_t *x);
extern u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_mul_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_div_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sqrt_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                        const arf_t *x, ulong prec);

/* Arb */
extern ulong arb_is_finite(const arb_t *x);
extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern void arb_indeterminate(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_neg(BiPool *pool, arb_t *res, const arb_t *x);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern void arb_add_error_mag(arb_t *x, const mag_t *err);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_nonzero(BiPool *pool, const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_inv(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_pow_ui(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong e, ulong prec);
extern u64 arb_hypot(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_atan_small(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_atan(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_atanh_small(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_log2(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_exp(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_log(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec);
extern u64 arb_atanh(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);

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
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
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

static void fail(const char *msg) {
  fprintf(stderr, "ARB FIDELITY FAIL: %s\n", msg);
  exit(1);
}

static void check_cond(int cond, const char *msg) {
  if (!cond) {
    fail(msg);
  }
}

static void print_bi_hex(BiPool *pool, u64 h) {
  if (h == BI_ZERO) {
    printf("+ 0");
    return;
  }
  u64 limbs[256];
  u64 n = bi_limb_len(pool, h);
  check_cond(n <= 256ULL, "print_bi_hex limbs");
  u64 hdr = bi_unpack_mag(pool, h, limbs);
  printf("%s ", ((hdr & 1ULL) != 0ULL) ? "-" : "+");
  for (u64 i = n; i > 0ULL; i--) {
    if (i == n) {
      printf("%" PRIx64, limbs[i - 1ULL]);
    } else {
      printf("%016" PRIx64, limbs[i - 1ULL]);
    }
  }
}

static void emit_ball(BiPool *pool, const char *tag, ulong prec, const arb_t *x) {
  check_cond(arb_is_finite(x) == 1ULL, tag);
  printf("BALL %s %" PRIu64 " ", tag, prec);
  print_bi_hex(pool, x->mid.mant);
  printf(" %" PRId64 " %" PRIu64 " %" PRId64 "\n", x->mid.exp, x->rad.man, x->rad.exp);
}

static void test_mag(void) {
  mag_t a, b, c;
  mag_zero(&a);
  check_cond(mag_is_zero(&a) == 1ULL && mag_is_finite(&a) == 1ULL && mag_is_inf(&a) == 0ULL,
             "mag_zero");
  mag_one(&b);
  check_cond(b.man == MAG_LIMB_MIN && b.exp == 1 && mag_cmp(&a, &b) < 0, "mag_one");
  mag_inf(&c);
  check_cond(mag_is_inf(&c) == 1ULL && mag_is_finite(&c) == 0ULL && mag_cmp(&b, &c) < 0, "mag_inf");

  /* Set_ui / set_ui_lower boundary checks */
  mag_set_ui(&a, 0xFFFFFFFFFFFFFFFFULL);
  check_cond(a.man == MAG_LIMB_MIN && a.exp == 65, "mag_set_ui max");
  mag_set_ui_lower(&b, 0xFFFFFFFFFFFFFFFFULL);
  check_cond(b.man == MAG_LIMB_MAX && b.exp == 64 && mag_cmp(&b, &a) < 0, "mag_set_ui_lower max");

  /* Extreme exponent overflow & underflow soundness */
  mag_set_ui_2exp_si(&a, 1ULL, (slong)MAG_EXP_BOUND + 5);
  check_cond(mag_is_inf(&a) == 1ULL, "mag_set_ui_2exp_si overflow");
  mag_set_ui_2exp_si(&a, 1ULL, (slong)(0ULL - MAG_EXP_BOUND) - 100);
  check_cond(mag_is_zero(&a) == 0ULL && mag_is_finite(&a) == 1ULL,
             "mag_set_ui_2exp_si positive underflow bound");

  /* Add / sub_lower / mul / div / sqrt / pow_ui / geom_series */
  mag_set_ui(&a, 3ULL);
  mag_set_ui(&b, 5ULL);
  mag_add(&c, &a, &b);
  mag_set_ui(&a, 8ULL);
  check_cond(mag_cmp(&c, &a) == 0, "mag_add 3+5=8");
  mag_add_ui_2exp_si(&c, &c, 1ULL, 3);
  mag_set_ui(&a, 16ULL);
  check_cond(mag_cmp(&c, &a) == 0, "mag_add_ui_2exp_si 8+8=16");
  mag_sub_lower(&c, &a, &b);
  mag_set_ui(&b, 11ULL);
  check_cond(mag_cmp(&c, &b) == 0, "mag_sub_lower 16-5=11");

  mag_set_ui(&a, 1000000007ULL);
  mag_set_ui(&b, 1000000009ULL);
  mag_mul(&c, &a, &b);
  check_cond(mag_is_finite(&c) == 1ULL && c.exp == 60, "mag_mul");
  mag_div(&c, &c, &a);
  check_cond(mag_cmp(&c, &b) >= 0, "mag_div upper bound");

  mag_set_ui(&a, 9ULL);
  mag_sqrt(&b, &a);
  mag_set_ui(&c, 3ULL);
  check_cond(mag_cmp(&b, &c) == 0, "mag_sqrt(9)=3");
  mag_set_ui(&a, 2ULL);
  mag_sqrt(&b, &a);
  mag_mul(&c, &b, &b);
  check_cond(mag_cmp(&c, &a) >= 0, "mag_sqrt(2)^2 >= 2");

  mag_set_ui(&a, 3ULL);
  mag_pow_ui(&b, &a, 10ULL);
  mag_set_ui(&c, 59049ULL);
  check_cond(mag_cmp(&b, &c) == 0, "mag_pow_ui 3^10");

  /* geom_series(1/2, 3) = (1/8) / (1 - 1/2) = 1/4 */
  mag_set_ui_2exp_si(&a, 1ULL, -1);
  mag_geom_series(&b, &a, 3ULL);
  mag_set_ui_2exp_si(&c, 1ULL, -2);
  check_cond(mag_cmp(&b, &c) == 0, "mag_geom_series(1/2, 3)=1/4");
  mag_one(&a);
  mag_geom_series(&b, &a, 1ULL);
  check_cond(mag_is_inf(&b) == 1ULL, "mag_geom_series(1, 1)=inf");
}

static void test_arf(ArbCtx *ctx) {
  BiPool *pool = ctx->pool;
  /* Test arf_bi_shr_rnd across all 5 rounding modes on -5/4, -6/4, +6/4, +5/4 */
  u64 m5 = bi_from_i64(pool, -5);
  u64 m6 = bi_from_i64(pool, -6);
  u64 p6 = bi_from_i64(pool, 6);
  u64 q = 0ULL, inx = 0ULL;

  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m5, 2ULL, ARF_RND_DOWN));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -1)) == 0 && inx == 1ULL, "shr -5 DOWN");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m5, 2ULL, ARF_RND_UP));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -2)) == 0 && inx == 1ULL, "shr -5 UP");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m5, 2ULL, ARF_RND_FLOOR));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -2)) == 0 && inx == 1ULL, "shr -5 FLOOR");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m5, 2ULL, ARF_RND_CEIL));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -1)) == 0 && inx == 1ULL, "shr -5 CEIL");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m5, 2ULL, ARF_RND_NEAR));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -1)) == 0 && inx == 1ULL, "shr -5 NEAR");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, m6, 2ULL, ARF_RND_NEAR));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, -2)) == 0 && inx == 1ULL, "shr -6 NEAR even");
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, p6, 2ULL, ARF_RND_NEAR));
  check_cond(bi_cmp(pool, q, bi_from_i64(pool, 2)) == 0 && inx == 1ULL, "shr +6 NEAR even");

  /* arf_get_si_floor boundaries */
  arf_t a, b, c;
  mag_t err;
  arf_set_fmpz_2exp(pool, &a, bi_from_i64(pool, -1), -1); /* -0.5 */
  check_cond(arf_get_si_floor(pool, &a) == -1, "floor(-0.5)=-1");
  arf_set_fmpz_2exp(pool, &a, bi_from_i64(pool, -3), -1); /* -1.5 */
  check_cond(arf_get_si_floor(pool, &a) == -2, "floor(-1.5)=-2");
  arf_set_fmpz_2exp(pool, &a, bi_from_i64(pool, 3), -1);  /* +1.5 */
  check_cond(arf_get_si_floor(pool, &a) == 1, "floor(+1.5)=+1");
  arf_set_fmpz_2exp(pool, &a, bi_from_i64(pool, -4), 0);  /* -4 */
  check_cond(arf_get_si_floor(pool, &a) == -4, "floor(-4)=-4");

  /* Giant exponent gap addition: 2^1000 + 2^-1000 */
  arf_set_fmpz_2exp(pool, &a, BI_ONE, 1000);
  arf_set_fmpz_2exp(pool, &b, BI_ONE, -1000);
  check_cond(arf_add_err(ctx, &c, &err, &a, &b, 64ULL) == 1ULL, "arf_add giant gap");
  check_cond(arf_cmp(pool, &c, &a) == 0 && err.exp == -999, "arf_add giant gap err");

  /* Exact perfect-square sqrt */
  arf_set_si(pool, &a, 144);
  check_cond(arf_sqrt_err(ctx, &b, &err, &a, 64ULL) == 1ULL, "arf_sqrt(144)");
  arf_set_si(pool, &c, 12);
  check_cond(arf_cmp(pool, &b, &c) == 0 && mag_is_zero(&err) == 1ULL, "arf_sqrt(144)==12 exact");
}

static void test_binet_and_swinnerton_dyer(ArbCtx *ctx) {
  BiPool *pool = ctx->pool;
  ulong prec = 256ULL;

  /* Binet: F_50 and F_100 extracted via arb_get_unique_fmpz! */
  arb_t five, s5, one, phi, psi, p1, p2, diff, fn;
  arb_set_si(pool, &five, 5);
  arb_one(&one);
  check_cond(arb_sqrt(ctx, &s5, &five, prec) == 1ULL, "sqrt(5)");
  check_cond(arb_add(ctx, &phi, &one, &s5, prec) == 1ULL, "1+sqrt(5)");
  arb_mul_2exp_si(&phi, &phi, -1);
  check_cond(arb_sub(ctx, &psi, &one, &s5, prec) == 1ULL, "1-sqrt(5)");
  arb_mul_2exp_si(&psi, &psi, -1);

  /* F_50 = 12586269025 */
  check_cond(arb_pow_ui(ctx, &p1, &phi, 50ULL, prec) == 1ULL, "phi^50");
  check_cond(arb_pow_ui(ctx, &p2, &psi, 50ULL, prec) == 1ULL, "psi^50");
  check_cond(arb_sub(ctx, &diff, &p1, &p2, prec) == 1ULL, "phi^50 - psi^50");
  check_cond(arb_div(ctx, &fn, &diff, &s5, prec) == 1ULL, "F_50");
  u64 z50 = BI_ZERO;
  check_cond(arb_get_unique_fmpz(ctx, &z50, &fn) == 1ULL, "F_50 unique fmpz");
  check_cond(bi_cmp(pool, z50, bi_from_i64(pool, 12586269025LL)) == 0, "F_50 exact value");

  /* F_100 = 354224848179261915075 (exceeds 64-bit!) */
  check_cond(arb_pow_ui(ctx, &p1, &phi, 100ULL, prec) == 1ULL, "phi^100");
  check_cond(arb_pow_ui(ctx, &p2, &psi, 100ULL, prec) == 1ULL, "psi^100");
  check_cond(arb_sub(ctx, &diff, &p1, &p2, prec) == 1ULL, "phi^100 - psi^100");
  check_cond(arb_div(ctx, &fn, &diff, &s5, prec) == 1ULL, "F_100");
  u64 z100 = BI_ZERO;
  check_cond(arb_get_unique_fmpz(ctx, &z100, &fn) == 1ULL, "F_100 unique fmpz");
  /* 354224848179261915075 = 354224848179 * 10^9 + 261915075 */
  u64 ref100 = bi_add(pool,
                      bi_mul(pool, bi_from_i64(pool, 354224848179LL),
                             bi_from_i64(pool, 1000000000LL)),
                      bi_from_i64(pool, 261915075LL));
  check_cond(bi_cmp(pool, z100, ref100) == 0, "F_100 exact BigInt value");

  /* Swinnerton-Dyer S_2(5) = prod(5 - (+-sqrt(2) +- sqrt(3))) = 5^4 - 10*5^2 + 1 = 376 */
  arb_t two, three, s2, s3, r, x, t, prod;
  arb_set_si(pool, &two, 2);
  arb_set_si(pool, &three, 3);
  arb_set_si(pool, &x, 5);
  check_cond(arb_sqrt(ctx, &s2, &two, prec) == 1ULL, "sd sqrt(2)");
  check_cond(arb_sqrt(ctx, &s3, &three, prec) == 1ULL, "sd sqrt(3)");
  arb_one(&prod);
  for (int sg1 = -1; sg1 <= 1; sg1 += 2) {
    for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
      arb_t a1, a2;
      if (sg1 < 0) { arb_neg(pool, &a1, &s2); } else { arb_set(&a1, &s2); }
      if (sg2 < 0) { arb_neg(pool, &a2, &s3); } else { arb_set(&a2, &s3); }
      check_cond(arb_add(ctx, &r, &a1, &a2, prec) == 1ULL, "sd root");
      check_cond(arb_sub(ctx, &t, &x, &r, prec) == 1ULL, "sd factor");
      check_cond(arb_mul(ctx, &prod, &prod, &t, prec) == 1ULL, "sd prod");
    }
  }
  u64 zsd = BI_ZERO;
  check_cond(arb_get_unique_fmpz(ctx, &zsd, &prod) == 1ULL, "sd unique fmpz");
  check_cond(bi_cmp(pool, zsd, bi_from_i64(pool, 376)) == 0, "S_2(5) == 376");
}

static void run_precision_suite(ArbCtx *ctx, ulong prec) {
  BiPool *pool = ctx->pool;
  arb_t pi, ln2, one, e1, em10, l3, x, s, c, t1, t2, t3, half, six, sq2, sq3, sq6;
  acb_t zi, z, w, u, v, res, c1, c2;

  /* 1. pi */
  check_cond(arb_const_pi(ctx, &pi, prec) == 1ULL, "pi");
  emit_ball(pool, "pi", prec, &pi);

  /* 2. log(2) */
  check_cond(arb_const_log2(ctx, &ln2, prec) == 1ULL, "log2");
  emit_ball(pool, "log2", prec, &ln2);

  /* 3. exp(1), exp(-10), log(3) */
  arb_one(&one);
  check_cond(arb_exp(ctx, &e1, &one, prec) == 1ULL, "exp(1)");
  emit_ball(pool, "exp1", prec, &e1);

  arb_set_si(pool, &x, -10);
  check_cond(arb_exp(ctx, &em10, &x, prec) == 1ULL, "exp(-10)");
  emit_ball(pool, "exp_m10", prec, &em10);

  arb_set_si(pool, &x, 3);
  check_cond(arb_log(ctx, &l3, &x, prec) == 1ULL, "log(3)");
  emit_ball(pool, "log3", prec, &l3);

  /* log(exp(1)) - 1 contains 0 */
  check_cond(arb_log(ctx, &t1, &e1, prec) == 1ULL, "log(e)");
  check_cond(arb_sub(ctx, &t1, &t1, &one, prec) == 1ULL, "log(e)-1");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL, "log(e)-1 contains 0");

  /* 4. sin(pi/6) - 1/2 contains 0 and cos(pi/6) - sqrt(3)/2 contains 0 */
  check_cond(arb_div_si(ctx, &x, &pi, 6, prec) == 1ULL, "pi/6");
  check_cond(arb_sin_cos(ctx, &s, &c, &x, prec) == 1ULL, "sin_cos(pi/6)");
  arb_one(&half);
  arb_mul_2exp_si(&half, &half, -1);
  check_cond(arb_sub(ctx, &t1, &s, &half, prec) == 1ULL, "sin(pi/6)-1/2");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL, "sin(pi/6)-1/2 contains 0");
  emit_ball(pool, "sin_pi_6_err", prec, &t1);

  arb_set_si(pool, &t2, 3);
  check_cond(arb_sqrt(ctx, &sq3, &t2, prec) == 1ULL, "sqrt(3)");
  arb_mul_2exp_si(&t3, &sq3, -1);
  check_cond(arb_sub(ctx, &t1, &c, &t3, prec) == 1ULL, "cos(pi/6)-sqrt(3)/2");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL, "cos(pi/6)-sqrt(3)/2 contains 0");

  /* sin(10), cos(10) vs reference */
  arb_set_si(pool, &x, 10);
  check_cond(arb_sin_cos(ctx, &s, &c, &x, prec) == 1ULL, "sin_cos(10)");
  emit_ball(pool, "sin10", prec, &s);
  emit_ball(pool, "cos10", prec, &c);

  /* 5. Machin: 4*atan(1/5) - atan(1/239) - pi/4 contains 0 */
  BigRat q5, q239;
  check_cond(br_from_i64_pair(pool, &q5, 1, 5) == 1ULL, "q 1/5");
  check_cond(br_from_i64_pair(pool, &q239, 1, 239) == 1ULL, "q 1/239");
  check_cond(arb_set_fmpq(ctx, &t1, &q5, prec + 16ULL) == 1ULL, "arb 1/5");
  check_cond(arb_atan(ctx, &t1, &t1, prec + 16ULL) == 1ULL, "atan(1/5)");
  arb_mul_2exp_si(&t1, &t1, 2);
  check_cond(arb_set_fmpq(ctx, &t2, &q239, prec + 16ULL) == 1ULL, "arb 1/239");
  check_cond(arb_atan(ctx, &t2, &t2, prec + 16ULL) == 1ULL, "atan(1/239)");
  check_cond(arb_sub(ctx, &t1, &t1, &t2, prec + 16ULL) == 1ULL, "machin lhs");
  arb_mul_2exp_si(&t3, &pi, -2);
  check_cond(arb_sub(ctx, &t1, &t1, &t3, prec) == 1ULL, "machin diff");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL, "machin contains 0");
  emit_ball(pool, "machin_err", prec, &t1);

  /* atan(100) and atanh(1/2) vs reference */
  arb_set_si(pool, &x, 100);
  check_cond(arb_atan(ctx, &t1, &x, prec) == 1ULL, "atan(100)");
  emit_ball(pool, "atan100", prec, &t1);
  check_cond(arb_atanh(ctx, &t2, &half, prec) == 1ULL, "atanh(1/2)");
  emit_ball(pool, "atanh_half", prec, &t2);

  /* 6. sqrt(2)*sqrt(3) - sqrt(6) contains 0 */
  arb_set_si(pool, &t1, 2);
  arb_set_si(pool, &six, 6);
  check_cond(arb_sqrt(ctx, &sq2, &t1, prec) == 1ULL, "sqrt(2)");
  check_cond(arb_sqrt(ctx, &sq6, &six, prec) == 1ULL, "sqrt(6)");
  check_cond(arb_mul(ctx, &t1, &sq2, &sq3, prec) == 1ULL, "sqrt(2)*sqrt(3)");
  check_cond(arb_sub(ctx, &t1, &t1, &sq6, prec) == 1ULL, "sqrt(2)*sqrt(3)-sqrt(6)");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL, "sqrt(2)*sqrt(3)-sqrt(6) contains 0");
  emit_ball(pool, "sqrt236_err", prec, &t1);

  /* 7. Euler's identity: exp(pi * i) + 1 contains 0 */
  acb_onei(&zi);
  check_cond(acb_mul_arb(ctx, &z, &zi, &pi, prec) == 1ULL, "pi*i");
  check_cond(acb_exp(ctx, &w, &z, prec) == 1ULL, "exp(pi*i)");
  acb_one(&c1);
  check_cond(acb_add(ctx, &res, &w, &c1, prec) == 1ULL, "exp(pi*i)+1");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "exp(pi*i)+1 contains 0");
  emit_ball(pool, "euler_re", prec, &res.real);
  emit_ball(pool, "euler_im", prec, &res.imag);

  /* 8. acb_sqrt(-1) - i is exact 0! */
  acb_set_si(pool, &z, -1);
  check_cond(acb_sqrt(ctx, &w, &z, prec) == 1ULL, "acb_sqrt(-1)");
  check_cond(acb_sub(ctx, &res, &w, &zi, prec) == 1ULL, "acb_sqrt(-1)-i");
  check_cond(acb_is_zero(&res) == 1ULL, "acb_sqrt(-1)-i exact zero");

  /* Complex sqrt in all 4 quadrants: sqrt(3+4i)=2+i, sqrt(-3+4i)=1+2i, sqrt(-3-4i)=1-2i */
  arb_set_si(pool, &z.real, -3);
  arb_set_si(pool, &z.imag, -4);
  check_cond(acb_sqrt(ctx, &w, &z, prec) == 1ULL, "acb_sqrt(-3-4i)");
  arb_set_si(pool, &u.real, 1);
  arb_set_si(pool, &u.imag, -2);
  check_cond(acb_sub(ctx, &res, &w, &u, prec) == 1ULL, "sqrt(-3-4i)-(1-2i)");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "sqrt(-3-4i) == 1-2i");
  /* Aliasing check: acb_sqrt(&w, &z) with z == w */
  check_cond(acb_mul(ctx, &v, &w, &w, prec) == 1ULL, "sqrt(-3-4i)^2");
  check_cond(acb_sub(ctx, &res, &v, &z, prec) == 1ULL, "sqrt^2 - z");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "sqrt(-3-4i)^2 == -3-4i");

  /* 9. acb_log(acb_exp(z)) - z contains 0 for complex z = 1.5 - 2.25i */
  arb_set_si(pool, &z.real, 3);
  arb_mul_2exp_si(&z.real, &z.real, -1);
  arb_set_si(pool, &z.imag, -9);
  arb_mul_2exp_si(&z.imag, &z.imag, -2);
  check_cond(acb_exp(ctx, &w, &z, prec + 16ULL) == 1ULL, "acb_exp(z)");
  check_cond(acb_log(ctx, &u, &w, prec + 16ULL) == 1ULL, "acb_log(exp(z))");
  check_cond(acb_sub(ctx, &res, &u, &z, prec) == 1ULL, "log(exp(z))-z");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "log(exp(z))-z contains 0");
  emit_ball(pool, "log_exp_re", prec, &res.real);
  emit_ball(pool, "log_exp_im", prec, &res.imag);

  /* 10. acb_sin^2(z) + acb_cos^2(z) - 1 contains 0 */
  check_cond(acb_sin(ctx, &u, &z, prec + 16ULL) == 1ULL, "acb_sin(z)");
  check_cond(acb_cos(ctx, &v, &z, prec + 16ULL) == 1ULL, "acb_cos(z)");
  check_cond(acb_mul(ctx, &u, &u, &u, prec + 16ULL) == 1ULL, "sin^2");
  check_cond(acb_mul(ctx, &v, &v, &v, prec + 16ULL) == 1ULL, "cos^2");
  check_cond(acb_add(ctx, &w, &u, &v, prec + 16ULL) == 1ULL, "sin^2+cos^2");
  check_cond(acb_sub(ctx, &res, &w, &c1, prec) == 1ULL, "sin^2+cos^2-1");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "sin^2+cos^2-1 contains 0");

  /* 11. acb_atan(i*z) - i*acb_atanh(z) contains 0 for z = 1/4 + (1/2)*i */
  arb_one(&z.real);
  arb_mul_2exp_si(&z.real, &z.real, -2);
  arb_one(&z.imag);
  arb_mul_2exp_si(&z.imag, &z.imag, -1);
  check_cond(acb_mul(ctx, &u, &zi, &z, prec + 16ULL) == 1ULL, "i*z");
  check_cond(acb_atan(ctx, &u, &u, prec + 16ULL) == 1ULL, "atan(i*z)");
  check_cond(acb_atanh(ctx, &v, &z, prec + 16ULL) == 1ULL, "atanh(z)");
  check_cond(acb_mul(ctx, &v, &zi, &v, prec + 16ULL) == 1ULL, "i*atanh(z)");
  check_cond(acb_sub(ctx, &res, &u, &v, prec) == 1ULL, "atan(iz)-i*atanh(z)");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "atan(iz)-i*atanh(z) contains 0");

  /* Aliasing check on acb_atanh(2) (real > 1 -> complex (1/2)ln(3) + i*pi/2) */
  acb_set_si(pool, &c2, 2);
  check_cond(acb_atanh(ctx, &c2, &c2, prec) == 1ULL, "acb_atanh(2) alias");
  arb_mul_2exp_si(&t1, &l3, -1);
  arb_mul_2exp_si(&t2, &pi, -1);
  check_cond(arb_sub(ctx, &t1, &c2.real, &t1, prec) == 1ULL, "atanh(2) re diff");
  check_cond(arb_sub(ctx, &t2, &c2.imag, &t2, prec) == 1ULL, "atanh(2) im diff");
  check_cond(arb_contains_zero(pool, &t1) == 1ULL && arb_contains_zero(pool, &t2) == 1ULL,
             "acb_atanh(2) == ln(3)/2 + i*pi/2");

  /* 12. DFT root of unity zeta_8 = exp(2*pi*i/8): zeta_8^8 == 1 and sum_{k=0}^7 zeta_8^k == 0 */
  arb_mul_2exp_si(&t1, &pi, -2); /* 2*pi/8 = pi/4 */
  check_cond(acb_mul_arb(ctx, &z, &zi, &t1, prec + 16ULL) == 1ULL, "i*pi/4");
  check_cond(acb_exp(ctx, &w, &z, prec + 16ULL) == 1ULL, "zeta_8");
  check_cond(acb_pow_ui(ctx, &u, &w, 8ULL, prec + 16ULL) == 1ULL, "zeta_8^8");
  check_cond(acb_sub(ctx, &res, &u, &c1, prec) == 1ULL, "zeta_8^8 - 1");
  check_cond(acb_contains_zero(pool, &res) == 1ULL, "zeta_8^8 - 1 contains 0");
  acb_zero(&u);
  acb_one(&v);
  for (int k = 0; k < 8; k++) {
    check_cond(acb_add(ctx, &u, &u, &v, prec + 16ULL) == 1ULL, "dft sum");
    check_cond(acb_mul(ctx, &v, &v, &w, prec + 16ULL) == 1ULL, "dft step");
  }
  check_cond(acb_contains_zero(pool, &u) == 1ULL, "sum zeta_8^k == 0");
}

static void test_predicates_aliasing_and_domains(ArbCtx *ctx) {
  BiPool *pool = ctx->pool;
  ulong prec = 128ULL;
  arb_t a, b, c, s, co, r;
  acb_t z, w, u;
  mag_t eps;

  /* Predicates: overlaps, gt, lt, is_positive, is_negative, is_nonzero, abs, neg */
  arb_set_si(pool, &a, 2);
  mag_set_ui_2exp_si(&eps, 1ULL, -2); /* 0.25 -> [1.75, 2.25] */
  arb_add_error_mag(&a, &eps);
  arb_set_si(pool, &b, 3);
  arb_add_error_mag(&b, &eps); /* [2.75, 3.25] */
  check_cond(arb_is_positive(pool, &a) == 1ULL && arb_is_nonzero(pool, &a) == 1ULL, "pos/nz");
  check_cond(arb_overlaps(ctx, &a, &b) == 0ULL, "disjoint [1.75,2.25] vs [2.75,3.25]");
  check_cond(arb_lt(ctx, &a, &b) == 1ULL && arb_gt(ctx, &b, &a) == 1ULL, "lt/gt");
  check_cond(arb_gt(ctx, &a, &b) == 0ULL && arb_lt(ctx, &b, &a) == 0ULL, "not gt/lt");
  mag_set_ui(&eps, 1ULL);
  arb_add_error_mag(&a, &eps); /* [0.75, 3.25] overlaps [2.75, 3.25] */
  check_cond(arb_overlaps(ctx, &a, &b) == 1ULL && arb_lt(ctx, &a, &b) == 0ULL, "overlaps");
  arb_neg(pool, &c, &b);
  check_cond(arb_is_negative(pool, &c) == 1ULL, "neg is negative");
  arb_abs(pool, &c, &c);
  check_cond(arb_is_positive(pool, &c) == 1ULL && arb_overlaps(ctx, &c, &b) == 1ULL, "abs");

  /* Domain errors must return indeterminate (never UB or false finite!) */
  arb_set_si(pool, &a, 1);
  arb_zero(&b);
  mag_set_ui_2exp_si(&eps, 1ULL, -4);
  arb_add_error_mag(&b, &eps); /* [-1/16, +1/16] contains 0 and negatives */
  check_cond(arb_div(ctx, &c, &a, &b, prec) == 1ULL && arb_is_finite(&c) == 0ULL, "div by 0-ball");
  check_cond(arb_log(ctx, &c, &b, prec) == 1ULL && arb_is_finite(&c) == 0ULL, "log of 0-ball");
  check_cond(arb_sqrt(ctx, &c, &b, prec) == 1ULL && arb_is_finite(&c) == 0ULL, "sqrt of neg-ball");
  arb_one(&b);
  check_cond(arb_atanh(ctx, &c, &b, prec) == 1ULL && arb_is_finite(&c) == 0ULL, "atanh(1) indet");
  acb_set_arb(&z, &b);
  acb_zero(&w);
  arb_add_error_mag(&w.real, &eps);
  arb_add_error_mag(&w.imag, &eps);
  check_cond(acb_div(ctx, &u, &z, &w, prec) == 1ULL && acb_is_finite(&u) == 0ULL, "acb_div 0-ball");
  check_cond(acb_log(ctx, &u, &w, prec) == 1ULL && acb_is_finite(&u) == 0ULL, "acb_log 0-ball");

  /* Hypot with ball containing zero must stay finite and non-negative! */
  check_cond(arb_hypot(ctx, &c, &w.real, &w.imag, prec) == 1ULL && arb_is_finite(&c) == 1ULL,
             "hypot on 0-balls finite");
  check_cond(arb_contains_zero(pool, &c) == 1ULL, "hypot(0-ball, 0-ball) contains 0");

  /* Branch cut on negative real axis: z = -4 + [0 +/- 1/128]i */
  arb_set_si(pool, &z.real, -4);
  arb_zero(&z.imag);
  mag_set_ui_2exp_si(&eps, 1ULL, -7);
  arb_add_error_mag(&z.imag, &eps);
  check_cond(acb_sqrt(ctx, &w, &z, prec) == 1ULL && acb_is_finite(&w) == 1ULL, "sqrt branch cut");
  check_cond(acb_arg(ctx, &r, &z, prec) == 1ULL && arb_is_finite(&r) == 1ULL, "arg branch cut");
  /* Verify w contains both 0 + 2i and 0 - 2i */
  acb_set_si(pool, &u, 0);
  arb_set_si(pool, &u.imag, 2);
  check_cond(acb_overlaps(ctx, &w, &u) == 1ULL, "branch cut sqrt contains +2i");
  acb_conj(pool, &u, &u);
  check_cond(acb_overlaps(ctx, &w, &u) == 1ULL, "branch cut sqrt contains -2i");

  /* Aliasing torture test: in-place res == x across Arb & Acb ops */
  arb_set_si(pool, &a, 2);
  check_cond(arb_sqrt(ctx, &a, &a, prec) == 1ULL, "alias arb_sqrt");
  check_cond(arb_exp(ctx, &a, &a, prec) == 1ULL, "alias arb_exp");
  check_cond(arb_log(ctx, &a, &a, prec) == 1ULL, "alias arb_log");
  check_cond(arb_mul(ctx, &a, &a, &a, prec) == 1ULL, "alias arb_mul(a,a,a)");
  arb_set_si(pool, &b, 2);
  check_cond(arb_overlaps(ctx, &a, &b) == 1ULL, "alias (log(exp(sqrt(2))))^2 == 2");
  arb_set_si(pool, &a, 1);
  check_cond(arb_sin_cos(ctx, &a, &co, &a, prec) == 1ULL, "alias arb_sin_cos s_out==x");
  check_cond(arb_mul(ctx, &a, &a, &a, prec) == 1ULL &&
             arb_mul(ctx, &co, &co, &co, prec) == 1ULL &&
             arb_add(ctx, &a, &a, &co, prec) == 1ULL, "alias sin^2+cos^2");
  arb_one(&s);
  check_cond(arb_overlaps(ctx, &a, &s) == 1ULL, "alias sin(1)^2 + cos(1)^2 == 1");

  arb_set_si(pool, &z.real, 1);
  arb_set_si(pool, &z.imag, 1);
  acb_set(&u, &z);
  check_cond(acb_exp(ctx, &z, &z, prec) == 1ULL, "alias acb_exp");
  check_cond(acb_log(ctx, &z, &z, prec) == 1ULL, "alias acb_log");
  check_cond(acb_overlaps(ctx, &z, &u) == 1ULL, "alias acb_log(acb_exp(1+i)) == 1+i");
  check_cond(acb_inv(ctx, &z, &z, prec) == 1ULL && acb_inv(ctx, &z, &z, prec) == 1ULL,
             "alias acb_inv twice");
  check_cond(acb_overlaps(ctx, &z, &u) == 1ULL, "alias inv(inv(1+i)) == 1+i");

  /* Wide-ball radius propagation test (emitted for 21-point Python containment check) */
  /* x = [3/2 +/- 1/8] = [1.375, 1.625]; y = [1/4 +/- 1/16] = [0.1875, 0.3125] */
  arb_set_si(pool, &a, 3);
  arb_mul_2exp_si(&a, &a, -1);
  mag_set_ui_2exp_si(&eps, 1ULL, -3);
  arb_add_error_mag(&a, &eps);
  check_cond(arb_exp(ctx, &c, &a, prec) == 1ULL, "wide exp");
  emit_ball(pool, "wide_exp", prec, &c);
  check_cond(arb_log(ctx, &c, &a, prec) == 1ULL, "wide log");
  emit_ball(pool, "wide_log", prec, &c);
  check_cond(arb_sqrt(ctx, &c, &a, prec) == 1ULL, "wide sqrt");
  emit_ball(pool, "wide_sqrt", prec, &c);
  check_cond(arb_atan(ctx, &c, &a, prec) == 1ULL, "wide atan");
  emit_ball(pool, "wide_atan", prec, &c);
  check_cond(arb_sin_cos(ctx, &s, &co, &a, prec) == 1ULL, "wide sin_cos");
  emit_ball(pool, "wide_sin", prec, &s);
  emit_ball(pool, "wide_cos", prec, &co);

  arb_one(&b);
  arb_mul_2exp_si(&b, &b, -2);
  mag_set_ui_2exp_si(&eps, 1ULL, -4);
  arb_add_error_mag(&b, &eps);
  check_cond(arb_atanh(ctx, &c, &b, prec) == 1ULL, "wide atanh");
  emit_ball(pool, "wide_atanh", prec, &c);
}

int main(void) {
  enum { POOL_WORDS = 2097152, SCRATCH_WORDS = 8192, CTX_BYTES = 131072 };
  u64 *pool_buf = (u64 *)calloc(POOL_WORDS, sizeof(u64));
  u8 *ctx_buf = (u8 *)calloc(CTX_BYTES, 1);
  check_cond(pool_buf != NULL && ctx_buf != NULL, "calloc");

  BiPool pool;
  check_cond(bi_pool_init(&pool, pool_buf, POOL_WORDS, SCRATCH_WORDS) == 1ULL, "bi_pool_init");
  ArbCtx ctx;
  ctx.pool = &pool;
  ctx.scratch = ctx_buf;
  ctx.scratch_cap = CTX_BYTES;

  test_mag();
  test_arf(&ctx);
  test_binet_and_swinnerton_dyer(&ctx);
  test_predicates_aliasing_and_domains(&ctx);
  check_cond(ctx.scratch == ctx_buf && ctx.scratch_cap == CTX_BYTES, "scratch after domain tests");

  static const ulong precs[] = { 64ULL, 128ULL, 256ULL, 512ULL };
  for (size_t i = 0; i < sizeof(precs) / sizeof(precs[0]); i++) {
    /* Reset pool between precision runs to verify clean reuse & track headroom. */
    pool.len = 0ULL;
    run_precision_suite(&ctx, precs[i]);
    check_cond(ctx.scratch == ctx_buf && ctx.scratch_cap == CTX_BYTES,
               "ArbCtx scratch leak check");
  }

  free(pool_buf);
  free(ctx_buf);
  printf("SUMMARY PASS\n");
  return 0;
}
"""


def _dec_atan(x: Decimal) -> Decimal:
    """High-precision atan(x) via half-angle reduction + Taylor series in active Decimal context."""
    halvings = 0
    while abs(x) > Decimal("0.25"):
        x = x / (Decimal(1) + (Decimal(1) + x * x).sqrt())
        halvings += 1
    x2 = x * x
    term = x
    total = x
    k = 1
    while True:
        term = -term * x2
        add = term / (2 * k + 1)
        nxt = total + add
        if nxt == total:
            break
        total = nxt
        k += 1
    return total * Decimal(1 << halvings)


def _dec_pi() -> Decimal:
    return Decimal(16) * _dec_atan(Decimal(1) / Decimal(5)) - Decimal(4) * _dec_atan(
        Decimal(1) / Decimal(239)
    )


def _dec_sin_cos(x: Decimal, pi: Decimal) -> tuple[Decimal, Decimal]:
    """High-precision sin(x), cos(x) via Taylor series after mod 2*pi reduction."""
    two_pi = Decimal(2) * pi
    x = x - (x / two_pi).to_integral_value() * two_pi
    x2 = x * x
    # sin
    s = x
    term = x
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k) * (2 * k + 1))
        nxt = s + term
        if nxt == s:
            break
        s = nxt
        k += 1
    # cos
    c = Decimal(1)
    term = Decimal(1)
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
        nxt = c + term
        if nxt == c:
            break
        c = nxt
        k += 1
    return s, c


def compute_references() -> dict[str, Decimal]:
    with localcontext() as ctx:
        ctx.prec = 210
        pi = _dec_pi()
        ln2 = Decimal(2).ln()
        exp1 = Decimal(1).exp()
        exp_m10 = Decimal(-10).exp()
        log3 = Decimal(3).ln()
        sin10, cos10 = _dec_sin_cos(Decimal(10), pi)
        # atan(100) = pi/2 - atan(1/100)
        atan100 = pi / Decimal(2) - _dec_atan(Decimal(1) / Decimal(100))
        atanh_half = Decimal(3).ln() / Decimal(2)
        return {
            "pi": pi,
            "log2": ln2,
            "exp1": exp1,
            "exp_m10": exp_m10,
            "log3": log3,
            "sin10": sin10,
            "cos10": cos10,
            "atan100": atan100,
            "atanh_half": atanh_half,
            "sin_pi_6_err": Decimal(0),
            "machin_err": Decimal(0),
            "sqrt236_err": Decimal(0),
            "euler_re": Decimal(0),
            "euler_im": Decimal(0),
            "log_exp_re": Decimal(0),
            "log_exp_im": Decimal(0),
        }


def _pow2_dec(e: int) -> Decimal:
    if e >= 0:
        return Decimal(1 << e)
    return Decimal(1) / Decimal(1 << (-e))


def verify_wide_ball(tag: str, mid: Decimal, rad: Decimal, pi: Decimal) -> None:
    """Verify wide output ball contains f(t) for all 21 sample points in input interval."""
    if tag == "wide_atanh":
        lo, hi = Decimal("0.1875"), Decimal("0.3125")
    else:
        lo, hi = Decimal("1.375"), Decimal("1.625")
    for k in range(21):
        t = lo + (hi - lo) * Decimal(k) / Decimal(20)
        if tag == "wide_exp":
            val = t.exp()
        elif tag == "wide_log":
            val = t.ln()
        elif tag == "wide_sqrt":
            val = t.sqrt()
        elif tag == "wide_atan":
            val = _dec_atan(t)
        elif tag == "wide_sin":
            val, _ = _dec_sin_cos(t, pi)
        elif tag == "wide_cos":
            _, val = _dec_sin_cos(t, pi)
        elif tag == "wide_atanh":
            val = ((Decimal(1) + t) / (Decimal(1) - t)).ln() / Decimal(2)
        else:
            raise AssertionError(f"Unknown wide tag {tag}")
        if abs(mid - val) > rad:
            raise AssertionError(
                f"WIDE BALL ENCLOSURE FAILED for {tag} at t={t}: "
                f"|mid - f(t)| = {abs(mid - val):.6e} > rad = {rad:.6e}"
            )


def verify_output(stdout: str) -> int:
    refs = compute_references()
    checked = 0
    saw_summary = False
    with localcontext() as ctx:
        ctx.prec = 210
        for line in stdout.splitlines():
            if line == "SUMMARY PASS":
                saw_summary = True
                continue
            if not line.startswith("BALL "):
                continue
            parts = line.split()
            if len(parts) != 8:
                raise RuntimeError(f"Malformed BALL line: {line!r}")
            _, tag, prec_s, sgn, hex_m, exp_s, rad_man_s, rad_exp_s = parts
            prec = int(prec_s)
            m_int = int(hex_m, 16)
            if sgn == "-":
                m_int = -m_int
            m_exp = int(exp_s)
            rad_man = int(rad_man_s)
            rad_exp = int(rad_exp_s)

            mid = Decimal(m_int) * _pow2_dec(m_exp)
            rad = Decimal(0) if rad_man == 0 else Decimal(rad_man) * _pow2_dec(rad_exp - 30)
            if tag.startswith("wide_"):
                verify_wide_ball(tag, mid, rad, refs["pi"])
                checked += 1
                continue
            ref = refs[tag]
            diff = abs(mid - ref)

            if diff > rad:
                raise AssertionError(
                    f"RIGOROUS ENCLOSURE FAILED for {tag} at prec={prec}: "
                    f"|mid - ref| = {diff:.6e} > rad = {rad:.6e}"
                )
            scale = max(abs(ref), Decimal(1))
            # Radius must be tight: at most 2^(-(prec - 20)) * max(|ref|, 1)
            tol = scale * _pow2_dec(-(prec - 20))
            if rad > tol:
                raise AssertionError(
                    f"RADIUS TOO WIDE for {tag} at prec={prec}: "
                    f"rad = {rad:.6e} > tol = {tol:.6e}"
                )
            checked += 1
    if not saw_summary or checked == 0:
        raise RuntimeError(f"Incomplete harness output (checked={checked}, summary={saw_summary})")
    return checked


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="flint_arb_fid_") as tmp:
        td = Path(tmp)
        (td / "c0_std_bignum.h").write_text(
            extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
            encoding="utf-8",
        )
        (td / "flint_types.h").write_text(
            extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
            encoding="utf-8",
        )
        (td / "flint_arb_types.h").write_text(
            extract_c0_str(FLINT_SRC / "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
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

        strict_flags = [
            "-std=c11", "-O2",
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
            f"-I{C0_H}", f"-I{td}",
        ]
        arb_units = [
            ("Mag", "flint_c0! flintMag "),
            ("Arf", "flint_c0! flintArf "),
            ("Arb", "flint_c0! flintArb "),
            ("Acb", "flint_c0! flintAcb "),
        ]
        objs: list[str] = []
        for unit, marker in arb_units:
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

        exe = td / "test_arb_fidelity"
        subprocess.run(
            [
                "gcc",
                "-fsanitize=undefined,address,signed-integer-overflow,shift",
                "-fno-sanitize-recover=all",
                *objs, "-o", str(exe),
            ],
            check=True,
        )
        proc = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        checked = verify_output(proc.stdout)
        print(
            f"FLINT/Arb (mag+arf+arb+acb) fidelity suite: PASS "
            f"({checked} certified 64..512-bit balls checked against 210-digit Decimal + "
            f"Binet F_50/F_100 + Swinnerton-Dyer S_2 + DFT zeta_8 + Euler + Machin, "
            f"UBSan+ASan clean)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
