#!/usr/bin/env python3
"""End-to-end strict UBSan/ASan/LSan & -O3 benchmark suite for all 8 official Calcium examples
plus live Calcium -> verified CaCert (`flint_ca_cert_exec`) certification.

Extracts verbatim C0 sources for the ENTIRE LeanQbe FLINT 3 + Arb + Qqbar + Calcium + CaCert stack:
  - `Std/BigNum/Src/{BigInt,BigRat}.lean` + `LeanLCNF/LcnfC0BigNum.lean`
  - `Flint/Src/{Header,PolyHeader,ArbHeader,QqbarHeader,CaHeader}.lean`
  - `Flint/Src/{Mag,Arf,Arb,Acb,FmpzPoly,FmpqPoly,FmpqMat,FmpzMpoly,Qqbar,QqbarRoots}.lean`
  - `Flint/Src/{CaField,Ca,CaPoly,CaMat,CaCert}.lean`

Usage:
  python3 LeanQbe/T/Examples/Flint/test/test_calcium_examples.py           # Strict C11 + UBSan + ASan + LSan
  python3 LeanQbe/T/Examples/Flint/test/test_calcium_examples.py --bench   # -O3 native latency benchmark table
"""

from __future__ import annotations

from decimal import Decimal, localcontext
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
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
#include "c0.h"
#include "flint_ca_types.h"

#define FLINT_CA_CERT_BINET        0ULL
#define FLINT_CA_CERT_MACHIN_PI    1ULL
#define FLINT_CA_CERT_MACHIN_LOG2  2ULL
#define FLINT_CA_CERT_HILBERT_IVT  3ULL
#define FLINT_CA_CERT_POLY_DIV     4ULL
#define FLINT_CA_CERT_BALL_NONZERO 5ULL

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);

extern u64 fmpz_poly_cyclotomic(FlintPolyCtx *ctx, fmpz_poly_t *res, ulong n);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q, const fmpz_poly_t *a,
                              const fmpz_poly_t *b);
extern u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_i(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n);
extern u64 qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v);
extern u64 qqbar_neg(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out,
                                             const fmpq_poly_t *p);

extern u64 ca_ctx_init(ca_ctx_t *ctx, FlintPolyCtx *poly, ArbCtx *arb,
                       QqbarCtx *qctx, const CaCtxBufs *bufs);
extern void ca_ctx_set_option(ca_ctx_t *ctx, ulong opt, ulong val);
extern void ca_init(ca_t *x);
extern void ca_zero(ca_ctx_t *ctx, ca_t *res);
extern void ca_one(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_i(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_pi(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_log2_const(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_set(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_set_si(ca_ctx_t *ctx, ca_t *res, slong v);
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
extern u64 ca_conj(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_re(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_im(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs2(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sqrt(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_root_of_unity(ca_ctx_t *ctx, ca_t *res, slong p_in, ulong q_in);
extern u64 ca_exp(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sin(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_cos(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_log(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atan(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atanh(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_simplify_logs_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern truth_t ca_check_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern truth_t ca_check_equal(ca_ctx_t *ctx, const ca_t *x, const ca_t *y);

extern u64 ca_poly_set_roots(ca_ctx_t *ctx, ca_poly_t *res, const ca_t *roots, ulong n);
extern u64 ca_mat_hilbert(ca_ctx_t *ctx, ca_mat_t *mat);
extern u64 ca_mat_dft(ca_ctx_t *ctx, ca_mat_t *mat, ulong N, slong dir);
extern u64 ca_mat_mul(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_sub(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_trace(ca_ctx_t *ctx, ca_t *res, const ca_mat_t *mat);
extern u64 ca_mat_det(ca_ctx_t *ctx, ca_t *det, const ca_mat_t *mat);
extern u64 ca_mat_eigenvalues(ca_ctx_t *ctx, ca_t *eigs_out, ulong *count_out,
                              const ca_mat_t *mat);

extern u64 flint_ca_cert_exec(u8 *in_ptr, u64 in_len, u8 *aux_ptr, u64 aux_len,
                              u8 *out_ptr, u64 out_len);

#define ASSERT_TRUE(cond)                                                            \
  do {                                                                               \
    if (!(cond)) {                                                                   \
      fprintf(stderr, "CALCIUM EXAMPLE FAIL at line %d: %s\n", __LINE__, #cond);     \
      return 1;                                                                      \
    }                                                                                \
  } while (0)

static double now_ms(void) {
  struct timespec ts;
  timespec_get(&ts, TIME_UTC);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void print_bi_hex(BiPool *pool, u64 h) {
  if (h == BI_ZERO) {
    printf("0");
    return;
  }
  if (bi_is_neg(pool, h) != 0ULL) {
    printf("-");
  }
  u64 n = bi_limb_len(pool, h);
  u64 limbs[64];
  bi_unpack_mag(pool, h, limbs);
  printf("0x");
  for (u64 i = n; i > 0ULL; i--) {
    if (i == n) {
      printf("%" PRIx64, limbs[i - 1ULL]);
    } else {
      printf("%016" PRIx64, limbs[i - 1ULL]);
    }
  }
}

static void print_arb_ball(BiPool *pool, const char *tag, const arb_t *x) {
  printf("BALL %s ", tag);
  print_bi_hex(pool, x->mid.mant);
  printf(" %" PRId64 " %" PRIu64 " %" PRId64 "\n",
         (int64_t)x->mid.exp, (uint64_t)x->rad.man, (int64_t)x->rad.exp);
}

static u64 bi_from_base15(BiPool *pool, i64 hi, i64 mid, i64 lo) {
  u64 e15 = bi_from_i64(pool, 1000000000000000LL);
  u64 t = bi_add(pool, bi_mul(pool, bi_from_i64(pool, hi), e15), bi_from_i64(pool, mid));
  return bi_add(pool, bi_mul(pool, t, e15), bi_from_i64(pool, lo));
}

static u64 bi_pow2(BiPool *pool, ulong e) {
  u64 acc = BI_ONE;
  u64 base = bi_from_i64(pool, 2LL);
  while (e > 0ULL) {
    if ((e & 1ULL) != 0ULL) acc = bi_mul(pool, acc, base);
    e >>= 1ULL;
    if (e > 0ULL) base = bi_mul(pool, base, base);
  }
  return acc;
}

static u64 encode_bi_wire(BiPool *pool, u64 *w, u64 pos, u64 h) {
  if (h == BI_ZERO) {
    w[pos] = 0ULL;
    return pos + 1ULL;
  }
  u64 neg = bi_is_neg(pool, h);
  u64 k = bi_limb_len(pool, h);
  w[pos] = (k << 1ULL) | neg;
  bi_unpack_mag(pool, h, w + pos + 1ULL);
  return pos + 1ULL + k;
}

static u64 g_cert_in[16384];
static u64 g_cert_out[1 << 18];

static u64 run_ca_cert(u64 nwords) {
  static u64 aux_dummy[2] = { 0ULL, 0ULL };
  return flint_ca_cert_exec((u8 *)g_cert_in, nwords * 8ULL,
                            (u8 *)aux_dummy, 0ULL,
                            (u8 *)g_cert_out, sizeof(g_cert_out));
}

static u64 ca_set_rat_si(ca_ctx_t *ctx, ca_t *res, i64 n, i64 d) {
  BigRat q;
  if (br_from_i64_pair(ctx->poly->pool, &q, n, d) == 0ULL) return 0ULL;
  return ca_set_fmpq(ctx, res, &q);
}

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx pctx;
  ArbCtx actx;
  QqbarCtx qctx;
  ca_ext_t exts[256];
  ca_field_t fields[256];
  ca_t args[256];
  CaCtxBufs bufs;
  ca_ctx_t ctx;
} CaEnv;

static u64 g_pool_buf[8 << 20];
static u8 g_arena_buf[128 << 20];
static u8 g_arb_scratch[8 << 20];

static void ca_env_reset(CaEnv *env) {
  bi_pool_init(&env->pool, g_pool_buf, 8ULL << 20, 32768ULL);
  env->arena.buf = g_arena_buf;
  env->arena.top = 0ULL;
  env->arena.cap = sizeof(g_arena_buf);
  env->pctx.pool = &env->pool;
  env->pctx.arena = &env->arena;
  env->actx.pool = &env->pool;
  env->actx.scratch = g_arb_scratch;
  env->actx.scratch_cap = sizeof(g_arb_scratch);
  env->qctx.poly = &env->pctx;
  env->qctx.arb = &env->actx;
  env->bufs.exts = env->exts;
  env->bufs.ext_cap = 256ULL;
  env->bufs.fields = env->fields;
  env->bufs.field_cap = 256ULL;
  env->bufs.ext_args = env->args;
  env->bufs.arg_cap = 256ULL;
  ca_ctx_init(&env->ctx, &env->pctx, &env->actx, &env->qctx, &env->bufs);
}

int main(void) {
  static CaEnv env;
  double t0, dt;
  double times[8];
  u64 cert_pass = 0ULL;
  u64 cert_tamper_reject = 0ULL;
  setvbuf(stdout, NULL, _IONBF, 0);

  /* ===== Example 0: Quickstart (pi - 3)^2 + Live CaCert Op 5 (BALL_NONZERO) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_t pi_v, d, res;
    ca_init(&pi_v); ca_init(&d); ca_init(&res);
    ASSERT_TRUE(ca_pi(ctx, &pi_v) == 1ULL);
    ASSERT_TRUE(ca_sub_si(ctx, &d, &pi_v, 3) == 1ULL);
    ASSERT_TRUE(ca_sqr(ctx, &res, &d) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &res) == T_FALSE);
    acb_t ball;
    ASSERT_TRUE(ca_get_acb(ctx, &ball, &res, 128ULL) == 1ULL);
    print_arb_ball(&env.pool, "quickstart_pi_m3_sq", &ball.real);
    ASSERT_TRUE(ball.imag.mid.mant == BI_ZERO && ball.imag.rad.man == 0ULL);

    /* Live CaCert Op 5: serialize live 128-bit arb_t ball -> flint_ca_cert_exec */
    u64 mn = ball.real.mid.mant;
    u64 md = BI_ONE;
    if (ball.real.mid.exp >= 0) {
      mn = bi_mul(&env.pool, mn, bi_pow2(&env.pool, (ulong)ball.real.mid.exp));
    } else {
      md = bi_pow2(&env.pool, (ulong)(-ball.real.mid.exp));
    }
    u64 rn = bi_from_i64(&env.pool, (i64)ball.real.rad.man);
    u64 rd = BI_ONE;
    slong re = ball.real.rad.exp - 30;
    if (re >= 0) {
      rn = bi_mul(&env.pool, rn, bi_pow2(&env.pool, (ulong)re));
    } else {
      rd = bi_pow2(&env.pool, (ulong)(-re));
    }
    u64 pos = 0ULL;
    g_cert_in[pos++] = FLINT_CA_CERT_BALL_NONZERO;
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, mn);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, md);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, rn);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, rd);
    ASSERT_TRUE(run_ca_cert(pos) == 1ULL);
    cert_pass++;

    /* Tamper check: inflate rad > |mid| => must reject (0) */
    pos = 0ULL;
    g_cert_in[pos++] = FLINT_CA_CERT_BALL_NONZERO;
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, mn);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, md);
    u64 bad_rn = bi_add(&env.pool, bi_mul(&env.pool, mn, rd), BI_ONE);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, bad_rn);
    pos = encode_bi_wire(&env.pool, g_cert_in, pos, md);
    ASSERT_TRUE(run_ca_cert(pos) == 0ULL);
    cert_tamper_reject++;
  }
  dt = now_ms() - t0;
  times[0] = dt;
  printf("[PASS 0/7] quickstart: (pi - 3)^2 128-bit ball + CaCert Op5 (%.2f ms)\n", dt);

  /* ===== Example 1: elementary.c ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_t a, b, c, d, ic, pi_v, s2, s3, s6, half;
    ca_init(&a); ca_init(&b); ca_init(&c); ca_init(&d);
    ca_init(&ic); ca_init(&pi_v); ca_init(&s2); ca_init(&s3); ca_init(&s6); ca_init(&half);
    ASSERT_TRUE(ca_i(ctx, &ic) == 1ULL);
    ASSERT_TRUE(ca_pi(ctx, &pi_v) == 1ULL);

    ASSERT_TRUE(ca_mul(ctx, &a, &pi_v, &ic) == 1ULL && ca_exp(ctx, &b, &a) == 1ULL &&
                ca_add_si(ctx, &c, &b, 1) == 1ULL && ca_check_is_zero(ctx, &c) == T_TRUE);

    ASSERT_TRUE(ca_div_si(ctx, &a, &pi_v, 6) == 1ULL && ca_sin(ctx, &b, &a) == 1ULL &&
                ca_set_rat_si(ctx, &half, 1, 2) == 1ULL &&
                ca_check_equal(ctx, &b, &half) == T_TRUE);

    ASSERT_TRUE(ca_cos(ctx, &b, &a) == 1ULL && ca_set_si(ctx, &c, 3) == 1ULL &&
                ca_sqrt(ctx, &s3, &c) == 1ULL && ca_div_si(ctx, &d, &s3, 2) == 1ULL &&
                ca_check_equal(ctx, &b, &d) == T_TRUE);

    ASSERT_TRUE(ca_set_si(ctx, &c, 2) == 1ULL && ca_sqrt(ctx, &s2, &c) == 1ULL &&
                ca_set_si(ctx, &c, 6) == 1ULL && ca_sqrt(ctx, &s6, &c) == 1ULL &&
                ca_mul(ctx, &a, &s2, &s3) == 1ULL && ca_check_equal(ctx, &a, &s6) == T_TRUE);

    ASSERT_TRUE(ca_add(ctx, &a, &pi_v, &s2) == 1ULL && ca_cos(ctx, &b, &a) == 1ULL &&
                ca_sin(ctx, &c, &a) == 1ULL && ca_sqr(ctx, &b, &b) == 1ULL &&
                ca_sqr(ctx, &c, &c) == 1ULL && ca_add(ctx, &d, &b, &c) == 1ULL &&
                ca_sub_si(ctx, &d, &d, 1) == 1ULL && ca_check_is_zero(ctx, &d) == T_TRUE);

    ASSERT_TRUE(ca_set_si(ctx, &a, 2) == 1ULL && ca_log(ctx, &a, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &b, 3) == 1ULL && ca_log(ctx, &b, &b) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &c, 6) == 1ULL && ca_log(ctx, &c, &c) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &d, &a, &b) == 1ULL && ca_check_equal(ctx, &d, &c) == T_TRUE);

    ASSERT_TRUE(ca_exp(ctx, &b, &a) == 1ULL && ca_sub_si(ctx, &b, &b, 2) == 1ULL &&
                ca_check_is_zero(ctx, &b) == T_TRUE);

    ASSERT_TRUE(ca_set_si(ctx, &a, 1) == 1ULL && ca_exp(ctx, &a, &a) == 1ULL &&
                ca_log(ctx, &a, &a) == 1ULL && ca_sub_si(ctx, &a, &a, 1) == 1ULL &&
                ca_check_is_zero(ctx, &a) == T_TRUE);

    ASSERT_TRUE(ca_sqrt(ctx, &a, &ic) == 1ULL && ca_add_si(ctx, &b, &ic, 1) == 1ULL &&
                ca_div(ctx, &b, &b, &s2) == 1ULL && ca_check_equal(ctx, &a, &b) == T_TRUE);

    ASSERT_TRUE(ca_set_rat_si(ctx, &a, 1, 2) == 1ULL && ca_atan(ctx, &a, &a) == 1ULL &&
                ca_set_rat_si(ctx, &b, 1, 3) == 1ULL && ca_atan(ctx, &b, &b) == 1ULL &&
                ca_add(ctx, &c, &a, &b) == 1ULL && ca_div_si(ctx, &d, &pi_v, 4) == 1ULL &&
                ca_check_equal(ctx, &c, &d) == T_TRUE);

    ASSERT_TRUE(ca_sub_si(ctx, &a, &pi_v, 3) == 1ULL && ca_check_is_zero(ctx, &a) == T_FALSE);
    ASSERT_TRUE(ca_set_si(ctx, &a, 1) == 1ULL && ca_exp(ctx, &a, &a) == 1ULL &&
                ca_set_rat_si(ctx, &b, 2718281828LL, 1000000000LL) == 1ULL &&
                ca_check_equal(ctx, &a, &b) == T_FALSE);
  }
  dt = now_ms() - t0;
  times[1] = dt;
  printf("[PASS 1/7] elementary.c: 12 exact identities & non-zero checks (%.2f ms)\n", dt);

  /* ===== Example 2: binet.c (F_0..F_20, F_50, F_100, F_200 + Live CaCert Op 0) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_t five, s5, phi, psi, pn, qn, diff, fn;
    ca_init(&five); ca_init(&s5); ca_init(&phi); ca_init(&psi);
    ca_init(&pn); ca_init(&qn); ca_init(&diff); ca_init(&fn);
    ASSERT_TRUE(ca_set_si(ctx, &five, 5) == 1ULL && ca_sqrt(ctx, &s5, &five) == 1ULL);
    ASSERT_TRUE(ca_add_si(ctx, &phi, &s5, 1) == 1ULL && ca_div_si(ctx, &phi, &phi, 2) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &psi, &s5) == 1ULL && ca_add_si(ctx, &psi, &psi, 1) == 1ULL &&
                ca_div_si(ctx, &psi, &psi, 2) == 1ULL);

    i64 fa = 0, fb = 1;
    for (ulong n = 0ULL; n <= 20ULL; n++) {
      ASSERT_TRUE(ca_pow_ui(ctx, &pn, &phi, n) == 1ULL &&
                  ca_pow_ui(ctx, &qn, &psi, n) == 1ULL &&
                  ca_sub(ctx, &diff, &pn, &qn) == 1ULL &&
                  ca_div(ctx, &fn, &diff, &s5) == 1ULL);
      BigRat fq;
      ASSERT_TRUE(ca_get_fmpq(ctx, &fq, &fn) == 1ULL && bi_cmp(&env.pool, fq.den, BI_ONE) == 0);
      ASSERT_TRUE(bi_cmp(&env.pool, fq.num, bi_from_i64(&env.pool, fa)) == 0);
      i64 nxt = fa + fb; fa = fb; fb = nxt;
    }
    ulong ns[3] = { 50ULL, 100ULL, 200ULL };
    for (int idx = 0; idx < 3; idx++) {
      ulong n = ns[idx];
      ASSERT_TRUE(ca_pow_ui(ctx, &pn, &phi, n) == 1ULL &&
                  ca_pow_ui(ctx, &qn, &psi, n) == 1ULL &&
                  ca_sub(ctx, &diff, &pn, &qn) == 1ULL &&
                  ca_div(ctx, &fn, &diff, &s5) == 1ULL);
      BigRat fq;
      ASSERT_TRUE(ca_get_fmpq(ctx, &fq, &fn) == 1ULL && bi_cmp(&env.pool, fq.den, BI_ONE) == 0);
      if (n == 50ULL) {
        ASSERT_TRUE(bi_cmp(&env.pool, fq.num, bi_from_i64(&env.pool, 12586269025LL)) == 0);
      } else if (n == 100ULL) {
        u64 f100 = bi_from_base15(&env.pool, 0LL, 354224LL, 848179261915075LL);
        ASSERT_TRUE(bi_cmp(&env.pool, fq.num, f100) == 0);
      } else {
        u64 f200 = bi_from_base15(&env.pool, 280571172992LL, 510140037611932LL, 413038677189525LL);
        ASSERT_TRUE(bi_cmp(&env.pool, fq.num, f200) == 0);
      }
      /* Live CaCert Op 0 (BINET): certify live fq.num from Calcium! */
      u64 pos = 0ULL;
      g_cert_in[pos++] = FLINT_CA_CERT_BINET;
      g_cert_in[pos++] = n;
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, fq.num);
      ASSERT_TRUE(run_ca_cert(pos) == 1ULL);
      cert_pass++;

      /* Tamper F_n + 1 => reject */
      pos = 0ULL;
      g_cert_in[pos++] = FLINT_CA_CERT_BINET;
      g_cert_in[pos++] = n;
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, bi_add(&env.pool, fq.num, BI_ONE));
      ASSERT_TRUE(run_ca_cert(pos) == 0ULL);
      cert_tamper_reject++;
    }
  }
  dt = now_ms() - t0;
  times[2] = dt;
  printf("[PASS 2/7] binet.c: exact F_0..20, F_50/100/200 + CaCert Op0 (%.2f ms)\n", dt);

  /* ===== Example 3: machin.c + Live CaCert Op 1 (MACHIN_PI) & Op 2 (MACHIN_LOG2) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_t pi_v, l2, t1, t2, t3, t4, sum;
    ca_init(&pi_v); ca_init(&l2); ca_init(&t1); ca_init(&t2); ca_init(&t3); ca_init(&t4);
    ca_init(&sum);
    ASSERT_TRUE(ca_pi(ctx, &pi_v) == 1ULL && ca_log2_const(ctx, &l2) == 1ULL);

    /* Machin: 16 atan(1/5) - 4 atan(1/239) == pi */
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 5) == 1ULL && ca_atan(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 16) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t2, 1, 239) == 1ULL && ca_atan(ctx, &t2, &t2) == 1ULL &&
                ca_mul_si(ctx, &t2, &t2, 4) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &sum, &t1, &t2) == 1ULL && ca_check_equal(ctx, &sum, &pi_v) == T_TRUE);
    {
      u64 w[8] = { FLINT_CA_CERT_MACHIN_PI, 2ULL, 4ULL, 1ULL, 5ULL, (u64)(-1LL), 1ULL, 239ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(8ULL) == 1ULL); cert_pass++;
      g_cert_in[5] = (u64)(-2LL);
      ASSERT_TRUE(run_ca_cert(8ULL) == 0ULL); cert_tamper_reject++;
    }

    /* Euler: 4 atan(1/2) + 4 atan(1/3) == pi */
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 2) == 1ULL && ca_atan(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 4) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t2, 1, 3) == 1ULL && ca_atan(ctx, &t2, &t2) == 1ULL &&
                ca_mul_si(ctx, &t2, &t2, 4) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &sum, &t1, &t2) == 1ULL && ca_check_equal(ctx, &sum, &pi_v) == T_TRUE);
    {
      u64 w[8] = { FLINT_CA_CERT_MACHIN_PI, 2ULL, 1ULL, 1ULL, 2ULL, 1ULL, 1ULL, 3ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(8ULL) == 1ULL); cert_pass++;
    }

    /* Stormer: 24 atan(1/8) + 8 atan(1/57) + 4 atan(1/239) == pi */
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 8) == 1ULL && ca_atan(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 24) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t2, 1, 57) == 1ULL && ca_atan(ctx, &t2, &t2) == 1ULL &&
                ca_mul_si(ctx, &t2, &t2, 8) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t3, 1, 239) == 1ULL && ca_atan(ctx, &t3, &t3) == 1ULL &&
                ca_mul_si(ctx, &t3, &t3, 4) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &sum, &t1, &t2) == 1ULL && ca_add(ctx, &sum, &sum, &t3) == 1ULL &&
                ca_check_equal(ctx, &sum, &pi_v) == T_TRUE);
    {
      u64 w[11] = { FLINT_CA_CERT_MACHIN_PI, 3ULL,
                    6ULL, 1ULL, 8ULL, 2ULL, 1ULL, 57ULL, 1ULL, 1ULL, 239ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(11ULL) == 1ULL); cert_pass++;
    }

    /* Takano: 48 atan(1/49) + 128 atan(1/57) - 20 atan(1/239) + 48 atan(1/110443) == pi */
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 49) == 1ULL && ca_atan(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 48) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t2, 1, 57) == 1ULL && ca_atan(ctx, &t2, &t2) == 1ULL &&
                ca_mul_si(ctx, &t2, &t2, 128) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t3, 1, 239) == 1ULL && ca_atan(ctx, &t3, &t3) == 1ULL &&
                ca_mul_si(ctx, &t3, &t3, -20) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t4, 1, 110443) == 1ULL && ca_atan(ctx, &t4, &t4) == 1ULL &&
                ca_mul_si(ctx, &t4, &t4, 48) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &sum, &t1, &t2) == 1ULL && ca_add(ctx, &sum, &sum, &t3) == 1ULL &&
                ca_add(ctx, &sum, &sum, &t4) == 1ULL && ca_check_equal(ctx, &sum, &pi_v) == T_TRUE);
    {
      u64 w[14] = { FLINT_CA_CERT_MACHIN_PI, 4ULL,
                    12ULL, 1ULL, 49ULL, 32ULL, 1ULL, 57ULL,
                    (u64)(-5LL), 1ULL, 239ULL, 12ULL, 1ULL, 110443ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(14ULL) == 1ULL); cert_pass++;
    }

    /* log(2) = 2 atanh(1/3) & 18 atanh(1/26) - 2 atanh(1/4801) + 8 atanh(1/8749) */
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 3) == 1ULL && ca_atanh(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 2) == 1ULL && ca_check_equal(ctx, &t1, &l2) == T_TRUE);
    {
      u64 w[5] = { FLINT_CA_CERT_MACHIN_LOG2, 1ULL, 2ULL, 1ULL, 3ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(5ULL) == 1ULL); cert_pass++;
    }
    ASSERT_TRUE(ca_set_rat_si(ctx, &t1, 1, 26) == 1ULL && ca_atanh(ctx, &t1, &t1) == 1ULL &&
                ca_mul_si(ctx, &t1, &t1, 18) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t2, 1, 4801) == 1ULL && ca_atanh(ctx, &t2, &t2) == 1ULL &&
                ca_mul_si(ctx, &t2, &t2, -2) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t3, 1, 8749) == 1ULL && ca_atanh(ctx, &t3, &t3) == 1ULL &&
                ca_mul_si(ctx, &t3, &t3, 8) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &sum, &t1, &t2) == 1ULL && ca_add(ctx, &sum, &sum, &t3) == 1ULL &&
                ca_check_equal(ctx, &sum, &l2) == T_TRUE);
    {
      u64 w[11] = { FLINT_CA_CERT_MACHIN_LOG2, 3ULL,
                    18ULL, 1ULL, 26ULL, (u64)(-2LL), 1ULL, 4801ULL, 8ULL, 1ULL, 8749ULL };
      memcpy(g_cert_in, w, sizeof(w));
      ASSERT_TRUE(run_ca_cert(11ULL) == 1ULL); cert_pass++;
      g_cert_in[8] = 7ULL;
      ASSERT_TRUE(run_ca_cert(11ULL) == 0ULL); cert_tamper_reject++;
    }
  }
  dt = now_ms() - t0;
  times[3] = dt;
  printf("[PASS 3/7] machin.c: 6 pi/log(2) formulas + CaCert Op1/Op2 (%.2f ms)\n", dt);

  /* ===== Example 4: swinnerton_dyer_poly.c (S_1..S_5 up to degree 32!) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    static const slong primes[5] = { 2, 3, 5, 7, 11 };
    static const i64 s1_exp[3] = { -2, 0, 1 };
    static const i64 s2_exp[5] = { 1, 0, -10, 0, 1 };
    static const i64 s3_exp[9] = { 576, 0, -960, 0, 352, 0, -40, 0, 1 };
    static const i64 s4_exp[17] = {
      46225, 0, -5596840, 0, 13950764, 0, -7453176, 0, 1513334,
      0, -141912, 0, 6476, 0, -136, 0, 1
    };
    static const i64 s5_exp[33] = {
      2000989041197056LL, 0, -44660812492570624LL, 0, 183876928237731840LL, 0,
      -255690851718529024LL, 0, 172580952324702208LL, 0, -65892492886671360LL, 0,
      15459151516270592LL, 0, -2349014746136576LL, 0, 239210760462336LL, 0,
      -16665641517056LL, 0, 801918722048LL, 0, -26625650688LL, 0, 602397952LL, 0,
      -9028096LL, 0, 84864LL, 0, -448LL, 0, 1LL
    };
    const i64 *exps[5] = { s1_exp, s2_exp, s3_exp, s4_exp, s5_exp };
    ca_t sqp[5];
    for (int i = 0; i < 5; i++) {
      ca_t pv; ca_init(&pv); ca_init(&sqp[i]);
      ASSERT_TRUE(ca_set_si(ctx, &pv, primes[i]) == 1ULL && ca_sqrt(ctx, &sqp[i], &pv) == 1ULL);
    }
    for (ulong n = 1ULL; n <= 5ULL; n++) {
      ulong nroots = 1ULL << n;
      ca_t roots[32];
      for (ulong mask = 0ULL; mask < nroots; mask++) {
        ca_zero(ctx, &roots[mask]);
        for (ulong bit = 0ULL; bit < n; bit++) {
          if (((mask >> (n - 1ULL - bit)) & 1ULL) != 0ULL) {
            ASSERT_TRUE(ca_sub(ctx, &roots[mask], &roots[mask], &sqp[bit]) == 1ULL);
          } else {
            ASSERT_TRUE(ca_add(ctx, &roots[mask], &roots[mask], &sqp[bit]) == 1ULL);
          }
        }
      }
      ca_poly_t poly = { NULL, 0, 0 };
      ASSERT_TRUE(ca_poly_set_roots(ctx, &poly, roots, nroots) == 1ULL);
      ASSERT_TRUE(poly.length == nroots + 1ULL);
      for (ulong k = 0ULL; k <= nroots; k++) {
        BigRat ck;
        ASSERT_TRUE(ca_get_fmpq(ctx, &ck, &poly.coeffs[k]) == 1ULL &&
                    bi_cmp(&env.pool, ck.den, BI_ONE) == 0);
        ASSERT_TRUE(bi_cmp(&env.pool, ck.num, bi_from_i64(&env.pool, exps[n - 1ULL][k])) == 0);
      }
    }
  }
  dt = now_ms() - t0;
  times[4] = dt;
  printf("[PASS 4/7] swinnerton_dyer_poly.c: exact S_1..S_5 (deg 2..32) (%.2f ms)\n", dt);

  /* ===== Example 5: huge_expr.c (~7,000-op nested-radical DAG: N == -(1 - |M|^2)^2) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  ulong huge_ops = 0ULL;
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_t s2, t, rad_m, rad_p, a, b, b_alt, ic, M, M2, acc, acc2, step, step2, tmp;
    ca_t abs2_m, abs2_m2, rhs, N, cM2, den_n;
    ca_init(&s2); ca_init(&t); ca_init(&rad_m); ca_init(&rad_p); ca_init(&a); ca_init(&b);
    ca_init(&b_alt); ca_init(&ic); ca_init(&M); ca_init(&M2); ca_init(&acc); ca_init(&acc2);
    ca_init(&step); ca_init(&step2); ca_init(&tmp); ca_init(&abs2_m); ca_init(&abs2_m2);
    ca_init(&rhs); ca_init(&N); ca_init(&cM2); ca_init(&den_n);

    ASSERT_TRUE(ca_set_si(ctx, &t, 2) == 1ULL && ca_sqrt(ctx, &s2, &t) == 1ULL);
    ASSERT_TRUE(ca_i(ctx, &ic) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &t, &s2, 17) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &rad_m, &t) == 1ULL && ca_add_si(ctx, &rad_m, &rad_m, 26) == 1ULL);
    ASSERT_TRUE(ca_add_si(ctx, &rad_p, &t, 26) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &a, &rad_m) == 1ULL && ca_sqrt(ctx, &b, &rad_p) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &b_alt, &s2, 7) == 1ULL && ca_div(ctx, &b_alt, &b_alt, &a) == 1ULL);

    /* Base nested-radical generator g = (a + b*i) / (1 + sqrt(2)*i) vs conjugate g2(a, 7s/a) */
    ca_t g1, g2, den_m;
    ca_init(&g1); ca_init(&g2); ca_init(&den_m);
    ASSERT_TRUE(ca_mul(ctx, &den_m, &s2, &ic) == 1ULL && ca_add_si(ctx, &den_m, &den_m, 1) == 1ULL);
    ASSERT_TRUE(ca_mul(ctx, &tmp, &b, &ic) == 1ULL && ca_add(ctx, &g1, &a, &tmp) == 1ULL &&
                ca_div(ctx, &g1, &g1, &den_m) == 1ULL);
    ASSERT_TRUE(ca_mul(ctx, &tmp, &b_alt, &ic) == 1ULL && ca_add(ctx, &g2, &a, &tmp) == 1ULL &&
                ca_div(ctx, &g2, &g2, &den_m) == 1ULL);

    /* Build a ~7,000-op nested-radical complex algebraic DAG in both representations!
       500 iterations x 14 ca_* ops = 7,000+ exact field ops reducing in Q(i, sqrt(2), a). */
    ca_zero(ctx, &acc);
    ca_zero(ctx, &acc2);
    ASSERT_TRUE(ca_set(ctx, &step, &g1) == 1ULL && ca_set(ctx, &step2, &g2) == 1ULL);
    for (ulong k = 1ULL; k <= 500ULL; k++) {
      slong c1 = (slong)((k % 7ULL) + 1ULL);
      slong c2 = (slong)((k % 5ULL) + 2ULL);
      /* Branch 1 (using b = sqrt(26 + 17*sqrt(2))) */
      ASSERT_TRUE(ca_mul_si(ctx, &tmp, &step, c1) == 1ULL &&
                  ca_add(ctx, &tmp, &tmp, &b) == 1ULL &&
                  ca_sub(ctx, &tmp, &tmp, &a) == 1ULL &&
                  ca_div_si(ctx, &tmp, &tmp, c2) == 1ULL &&
                  ca_add(ctx, &acc, &acc, &tmp) == 1ULL &&
                  ca_add(ctx, &step, &g1, &b) == 1ULL &&
                  ca_div_si(ctx, &step, &step, c1 + 1) == 1ULL);
      /* Branch 2 (using b_alt = 7*sqrt(2)/a) */
      ASSERT_TRUE(ca_mul_si(ctx, &tmp, &step2, c1) == 1ULL &&
                  ca_add(ctx, &tmp, &tmp, &b_alt) == 1ULL &&
                  ca_sub(ctx, &tmp, &tmp, &a) == 1ULL &&
                  ca_div_si(ctx, &tmp, &tmp, c2) == 1ULL &&
                  ca_add(ctx, &acc2, &acc2, &tmp) == 1ULL &&
                  ca_add(ctx, &step2, &g2, &b_alt) == 1ULL &&
                  ca_div_si(ctx, &step2, &step2, c1 + 1) == 1ULL);
      huge_ops += 14ULL;
    }
    ASSERT_TRUE(ca_div_si(ctx, &M, &acc, 500) == 1ULL &&
                ca_div_si(ctx, &M2, &acc2, 500) == 1ULL);
    ASSERT_TRUE(ca_abs2(ctx, &abs2_m, &M) == 1ULL &&
                ca_neg(ctx, &rhs, &abs2_m) == 1ULL &&
                ca_add_si(ctx, &rhs, &rhs, 1) == 1ULL &&
                ca_sqr(ctx, &rhs, &rhs) == 1ULL &&
                ca_neg(ctx, &rhs, &rhs) == 1ULL);
    ASSERT_TRUE(ca_conj(ctx, &cM2, &M2) == 1ULL &&
                ca_mul(ctx, &abs2_m2, &M2, &cM2) == 1ULL &&
                ca_mul_si(ctx, &N, &abs2_m2, 2) == 1ULL &&
                ca_sub_si(ctx, &N, &N, 1) == 1ULL &&
                ca_sqr(ctx, &den_n, &abs2_m2) == 1ULL &&
                ca_sub(ctx, &N, &N, &den_n) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &N, &rhs) == T_TRUE);
  }
  dt = now_ms() - t0;
  times[5] = dt;
  printf("[PASS 5/7] huge_expr.c: %" PRIu64 "-op nested-radical DAG N == -(1-|M|^2)^2 (%.2f ms)\n",
         (uint64_t)huge_ops, dt);

  /* ===== Example 6: hilbert_matrix.c (H_2..H_6 Vieta + Live CaCert Op 3 HILBERT_IVT!) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ca_ctx_set_option(ctx, CA_OPT_VIETA_LIMIT, 6ULL);
    for (ulong n = 2ULL; n <= 6ULL; n++) {
      ca_t entries[36];
      ca_mat_t H = { entries, n, n };
      ASSERT_TRUE(ca_mat_hilbert(ctx, &H) == 1ULL);

      ca_t tr, det;
      ca_init(&tr); ca_init(&det);
      ASSERT_TRUE(ca_mat_trace(ctx, &tr, &H) == 1ULL && ca_mat_det(ctx, &det, &H) == 1ULL);

      ca_t eigs[6];
      ulong cnt = 0ULL;
      ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs, &cnt, &H) == 1ULL && cnt == n);

      ca_t esum, eprod;
      ca_zero(ctx, &esum);
      ca_one(ctx, &eprod);
      for (ulong k = 0ULL; k < n; k++) {
        ASSERT_TRUE(ca_add(ctx, &esum, &esum, &eigs[k]) == 1ULL &&
                    ca_mul(ctx, &eprod, &eprod, &eigs[k]) == 1ULL);
      }
      ASSERT_TRUE(ca_check_equal(ctx, &esum, &tr) == T_TRUE);
      ASSERT_TRUE(ca_check_equal(ctx, &eprod, &det) == T_TRUE);

      /* Live CaCert Op 3 (HILBERT_IVT): serialize live charpoly + Sturm/IVT intervals! */
      BigRat qm_e[36];
      fmpq_mat_t qm = { qm_e, n, n };
      fmpq_poly_t qp = { NULL, BI_ONE, 0, 0 };
      qqbar_t qroots[6];
      QqbarIsoInterval ivals[6];
      for (ulong k = 0ULL; k < n; k++) qqbar_init(&qroots[k]);
      ASSERT_TRUE(fmpq_mat_hilbert(&env.pool, &qm) == 1ULL &&
                  fmpq_mat_charpoly(&env.pctx, &qp, &qm) == 1ULL);
      ASSERT_TRUE(qqbar_roots_fmpq_poly_real_cert(&env.qctx, qroots, ivals, &qp) == n);

      u64 pos = 0ULL;
      g_cert_in[pos++] = FLINT_CA_CERT_HILBERT_IVT;
      g_cert_in[pos++] = n;
      for (ulong k = 0ULL; k <= n; k++) {
        pos = encode_bi_wire(&env.pool, g_cert_in, pos, qp.coeffs[k]);
      }
      for (ulong k = 0ULL; k < n; k++) {
        pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].lo.num);
        pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].lo.den);
        pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].hi.num);
        pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].hi.den);
      }
      ASSERT_TRUE(run_ca_cert(pos) == 1ULL);
      cert_pass++;

      /* Tamper check on H_4: collapse interval 0 (hi = lo) => must reject (0) */
      if (n == 4ULL) {
        pos = 0ULL;
        g_cert_in[pos++] = FLINT_CA_CERT_HILBERT_IVT;
        g_cert_in[pos++] = n;
        for (ulong k = 0ULL; k <= n; k++) {
          pos = encode_bi_wire(&env.pool, g_cert_in, pos, qp.coeffs[k]);
        }
        for (ulong k = 0ULL; k < n; k++) {
          pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].lo.num);
          pos = encode_bi_wire(&env.pool, g_cert_in, pos, ivals[k].lo.den);
          pos = encode_bi_wire(&env.pool, g_cert_in, pos,
                               (k == 0ULL) ? ivals[k].lo.num : ivals[k].hi.num);
          pos = encode_bi_wire(&env.pool, g_cert_in, pos,
                               (k == 0ULL) ? ivals[k].lo.den : ivals[k].hi.den);
        }
        ASSERT_TRUE(run_ca_cert(pos) == 0ULL);
        cert_tamper_reject++;
      }
    }
    /* Cross-Vieta-scale lift, arithmetic, inversion, and equality regression test:
       H_2 (vieta_scale=12) vs H_3 (vieta_scale=2160), plus NF -> Vieta MPOLY lift. */
    {
      extern u64 ca_set_ext_gen(ca_ctx_t *ctx, ca_t *res, ulong ext_idx);
      extern u64 ca_lift_to_field(ca_ctx_t *ctx, ca_t *res, const ca_t *x, ulong dst_fidx);
      ca_t e2_buf[4], e3_buf[9], eigs2[2], eigs3[3];
      ca_mat_t H2 = { e2_buf, 2ULL, 2ULL };
      ca_mat_t H3 = { e3_buf, 3ULL, 3ULL };
      ulong c2 = 0ULL, c3 = 0ULL;
      ASSERT_TRUE(ca_mat_hilbert(ctx, &H2) == 1ULL && ca_mat_hilbert(ctx, &H3) == 1ULL);
      ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs2, &c2, &H2) == 1ULL && c2 == 2ULL);
      ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs3, &c3, &H3) == 1ULL && c3 == 3ULL);
      ulong f2 = eigs2[0].field_idx, f3 = eigs3[0].field_idx;
      ASSERT_TRUE(ctx->fields[f2].is_vieta == 1ULL && ctx->fields[f3].is_vieta == 1ULL);
      ASSERT_TRUE(bi_cmp(&env.pool, ctx->fields[f2].vieta_scale,
                         ctx->fields[f3].vieta_scale) != 0);
      /* MPOLY(scale=12) + MPOLY(scale=2160) -> joined MPOLY(scale=1), then subtract back */
      ca_t mix, back, inv0, prod, one_c, nf_e, lifted;
      ca_init(&mix); ca_init(&back); ca_init(&inv0); ca_init(&prod);
      ca_init(&one_c); ca_init(&nf_e); ca_init(&lifted);
      ca_one(ctx, &one_c);
      ASSERT_TRUE(ca_add(ctx, &mix, &eigs2[0], &eigs3[0]) == 1ULL);
      ASSERT_TRUE(ca_sub(ctx, &back, &mix, &eigs3[0]) == 1ULL);
      ASSERT_TRUE(ca_check_equal(ctx, &back, &eigs2[0]) == T_TRUE);
      ASSERT_TRUE(ca_check_equal(ctx, &mix, &eigs2[0]) == T_FALSE);
      /* Direct NF(scale=1) -> Vieta MPOLY(scale=12) lift */
      ASSERT_TRUE(ca_set_ext_gen(ctx, &nf_e, ctx->fields[f2].ext_idxs[0]) == 1ULL);
      ASSERT_TRUE(ctx->fields[nf_e.field_idx].kind == CA_FIELD_NF);
      ASSERT_TRUE(ca_lift_to_field(ctx, &lifted, &nf_e, f2) == 1ULL);
      ASSERT_TRUE(lifted.field_idx == f2);
      ASSERT_TRUE(ca_check_equal(ctx, &lifted, &eigs2[0]) == T_TRUE);
      ASSERT_TRUE(ca_check_equal(ctx, &lifted, &nf_e) == T_TRUE);
      /* Inversion & division directly on a Vieta-scaled element */
      ASSERT_TRUE(ca_inv(ctx, &inv0, &eigs2[0]) == 1ULL);
      ASSERT_TRUE(ca_mul(ctx, &prod, &eigs2[0], &inv0) == 1ULL);
      ASSERT_TRUE(ca_check_equal(ctx, &prod, &one_c) == T_TRUE);
    }
  }
  dt = now_ms() - t0;
  times[6] = dt;
  printf("[PASS 6/7] hilbert_matrix.c: H_2..H_6 Vieta + CaCert Op3 IVT (%.2f ms)\n", dt);

  /* ===== Example 7: dft.c (N = 4, 6, 8, 12 + Live CaCert Op 4 POLY_DIV Phi_12) ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    ulong dft_ns[4] = { 4ULL, 6ULL, 8ULL, 12ULL };
    for (int di = 0; di < 4; di++) {
      ulong N = dft_ns[di];
      ca_t fwd_e[144], inv_e[144], x_e[12], y_e[12], z_e[12], diff_e[12];
      ca_mat_t F = { fwd_e, N, N }, I = { inv_e, N, N };
      ca_mat_t X = { x_e, N, 1ULL }, Y = { y_e, N, 1ULL }, Z = { z_e, N, 1ULL },
               D = { diff_e, N, 1ULL };
      ASSERT_TRUE(ca_mat_dft(ctx, &F, N, -1) == 1ULL && ca_mat_dft(ctx, &I, N, 1) == 1ULL);
      for (ulong k = 0ULL; k < N; k++) {
        ca_init(&x_e[k]); ca_init(&y_e[k]); ca_init(&z_e[k]); ca_init(&diff_e[k]);
        ASSERT_TRUE(ca_set_rat_si(ctx, &x_e[k], (i64)(3 * k + 1), (i64)(k + 2)) == 1ULL);
      }
      ASSERT_TRUE(ca_mat_mul(ctx, &Y, &F, &X) == 1ULL &&
                  ca_mat_mul(ctx, &Z, &I, &Y) == 1ULL &&
                  ca_mat_sub(ctx, &D, &X, &Z) == 1ULL);
      for (ulong k = 0ULL; k < N; k++) {
        ASSERT_TRUE(ca_check_is_zero(ctx, &D.entries[k]) == T_TRUE);
      }
    }
    /* Live CaCert Op 4 (POLY_DIV): certify live Phi_12(x) | (x^12 - 1) */
    fmpz_poly_t phi12 = { NULL, 0, 0 }, x12m1 = { NULL, 0, 0 }, qpoly = { NULL, 0, 0 };
    u64 x12_buf[13];
    for (ulong k = 0ULL; k < 13ULL; k++) x12_buf[k] = BI_ZERO;
    x12_buf[0] = BI_NEG_ONE;
    x12_buf[12] = BI_ONE;
    x12m1.coeffs = x12_buf; x12m1.length = 13ULL; x12m1.alloc = 13ULL;
    ASSERT_TRUE(fmpz_poly_cyclotomic(&env.pctx, &phi12, 12ULL) == 1ULL &&
                fmpz_poly_divexact(&env.pctx, &qpoly, &x12m1, &phi12) == 1ULL);
    u64 pos = 0ULL;
    g_cert_in[pos++] = FLINT_CA_CERT_POLY_DIV;
    g_cert_in[pos++] = phi12.length;
    g_cert_in[pos++] = qpoly.length;
    for (ulong k = 0ULL; k < phi12.length; k++)
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, phi12.coeffs[k]);
    for (ulong k = 0ULL; k < qpoly.length; k++)
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, qpoly.coeffs[k]);
    for (ulong k = 0ULL; k < x12m1.length; k++)
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, x12m1.coeffs[k]);
    ASSERT_TRUE(run_ca_cert(pos) == 1ULL);
    cert_pass++;

    /* Tamper Q[0] + 1 => must reject (0) */
    pos = 0ULL;
    g_cert_in[pos++] = FLINT_CA_CERT_POLY_DIV;
    g_cert_in[pos++] = phi12.length;
    g_cert_in[pos++] = qpoly.length;
    for (ulong k = 0ULL; k < phi12.length; k++)
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, phi12.coeffs[k]);
    for (ulong k = 0ULL; k < qpoly.length; k++) {
      u64 qk = (k == 0ULL) ? bi_add(&env.pool, qpoly.coeffs[k], BI_ONE) : qpoly.coeffs[k];
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, qk);
    }
    for (ulong k = 0ULL; k < x12m1.length; k++)
      pos = encode_bi_wire(&env.pool, g_cert_in, pos, x12m1.coeffs[k]);
    ASSERT_TRUE(run_ca_cert(pos) == 0ULL);
    cert_tamper_reject++;
  }
  dt = now_ms() - t0;
  times[7] = dt;
  printf("[PASS 7/7] dft.c: N = 4, 6, 8, 12 + CaCert Op4 Phi_12 (%.2f ms)\n", dt);

  /* ===== 5-Model Review P0 Regression Suite ===== */
  t0 = now_ms();
  ca_env_reset(&env);
  {
    ca_ctx_t *ctx = &env.ctx;
    /* P0-A: Vieta eigenvalue ca_sqrt / ca_conj / ca_re / ca_im / ca_abs2 / ca_exp / ca_log */
    ca_t h2_buf[4], eigs2[2];
    ca_mat_t H2 = { h2_buf, 2ULL, 2ULL };
    ulong c2 = 0ULL;
    ASSERT_TRUE(ca_mat_hilbert(ctx, &H2) == 1ULL);
    ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs2, &c2, &H2) == 1ULL && c2 == 2ULL);
    ASSERT_TRUE(ctx->fields[eigs2[0].field_idx].is_vieta == 1ULL);
    ca_t s0, s0_sq, d12, conj0, im0, zero_c, ex0, lg0;
    ca_init(&s0); ca_init(&s0_sq); ca_init(&d12); ca_init(&conj0);
    ca_init(&im0); ca_init(&zero_c); ca_init(&ex0); ca_init(&lg0);
    ca_zero(ctx, &zero_c);
    ASSERT_TRUE(ca_sqrt(ctx, &s0, &eigs2[0]) == 1ULL);
    ASSERT_TRUE(ca_sqr(ctx, &s0_sq, &s0) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &s0_sq, &eigs2[0]) == T_TRUE);
    ASSERT_TRUE(ca_div_si(ctx, &d12, &eigs2[0], 12) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &s0_sq, &d12) == T_FALSE);
    ASSERT_TRUE(ca_conj(ctx, &conj0, &eigs2[0]) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &conj0, &eigs2[0]) == T_TRUE);
    ASSERT_TRUE(ca_im(ctx, &im0, &eigs2[0]) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &im0) == T_TRUE);
    ASSERT_TRUE(ca_exp(ctx, &ex0, &eigs2[0]) == 1ULL);
    ASSERT_TRUE(ca_log(ctx, &lg0, &ex0) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &lg0, &eigs2[0]) == T_TRUE);

    /* P0-B: General non-unit-circle qqbar ca_conj / ca_re / ca_im / ca_abs2: z = 1 + i */
    qqbar_t q1, qi, q1pi, qm_i, q1mi;
    qqbar_init(&q1); qqbar_init(&qi); qqbar_init(&q1pi); qqbar_init(&qm_i); qqbar_init(&q1mi);
    ASSERT_TRUE(qqbar_set_si(&env.qctx, &q1, 1) == 1ULL &&
                qqbar_i(&env.qctx, &qi) == 1ULL &&
                qqbar_add(&env.qctx, &q1pi, &q1, &qi) == 1ULL &&
                qqbar_neg(&env.qctx, &qm_i, &qi) == 1ULL &&
                qqbar_add(&env.qctx, &q1mi, &q1, &qm_i) == 1ULL);
    ca_t z1pi, cz, a2z, rez, two_mz, one_c, two_c;
    ca_init(&z1pi); ca_init(&cz); ca_init(&a2z);
    ca_init(&rez); ca_init(&two_mz); ca_init(&one_c); ca_init(&two_c);
    ca_one(ctx, &one_c);
    ASSERT_TRUE(ca_set_si(ctx, &two_c, 2) == 1ULL);
    ASSERT_TRUE(ca_set_qqbar(ctx, &z1pi, &q1pi) == 1ULL &&
                ca_sub(ctx, &two_mz, &two_c, &z1pi) == 1ULL);
    ASSERT_TRUE(ca_conj(ctx, &cz, &z1pi) == 1ULL && ca_check_equal(ctx, &cz, &two_mz) == T_TRUE);
    ASSERT_TRUE(ca_abs2(ctx, &a2z, &z1pi) == 1ULL && ca_check_equal(ctx, &a2z, &two_c) == T_TRUE);
    ASSERT_TRUE(ca_re(ctx, &rez, &z1pi) == 1ULL && ca_check_equal(ctx, &rez, &one_c) == T_TRUE);
    /* Non-real transcendental ca_conj(exp(i*sqrt(2))) MUST fail closed (0ULL), not return self! */
    ca_t s2_c, ic_c, is2_c, eis2_c, ceis2_c;
    ca_init(&s2_c); ca_init(&ic_c); ca_init(&is2_c); ca_init(&eis2_c); ca_init(&ceis2_c);
    ASSERT_TRUE(ca_sqrt(ctx, &s2_c, &two_c) == 1ULL && ca_i(ctx, &ic_c) == 1ULL &&
                ca_mul(ctx, &is2_c, &ic_c, &s2_c) == 1ULL &&
                ca_exp(ctx, &eis2_c, &is2_c) == 1ULL);
    ASSERT_TRUE(ca_conj(ctx, &ceis2_c, &eis2_c) == 0ULL);

    /* P0-C: 0/0 pole check in ca_check_is_zero + special guard in ca_simplify_logs_is_zero.
       Use two genuine non-rational hidden complex-log zeros (Machin & Euler):
         num0 = 4*atan(1/2) + 4*atan(1/3) - pi = 0
         den0 = 16*atan(1/5) - 4*atan(1/239) - pi = 0 */
    ca_t pi_c, t_a, t_b, t_c, t_d, num0, den0, pole0, mzero, uinf_c;
    ca_init(&pi_c); ca_init(&t_a); ca_init(&t_b); ca_init(&t_c); ca_init(&t_d);
    ca_init(&num0); ca_init(&den0); ca_init(&pole0); ca_init(&mzero); ca_init(&uinf_c);
    ASSERT_TRUE(ca_pi(ctx, &pi_c) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t_a, 1, 2) == 1ULL && ca_atan(ctx, &t_a, &t_a) == 1ULL &&
                ca_mul_si(ctx, &t_a, &t_a, 4) == 1ULL &&
                ca_set_rat_si(ctx, &t_b, 1, 3) == 1ULL && ca_atan(ctx, &t_b, &t_b) == 1ULL &&
                ca_mul_si(ctx, &t_b, &t_b, 4) == 1ULL &&
                ca_add(ctx, &num0, &t_a, &t_b) == 1ULL && ca_sub(ctx, &num0, &num0, &pi_c) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &t_c, 1, 5) == 1ULL && ca_atan(ctx, &t_c, &t_c) == 1ULL &&
                ca_mul_si(ctx, &t_c, &t_c, 16) == 1ULL &&
                ca_set_rat_si(ctx, &t_d, 1, 239) == 1ULL && ca_atan(ctx, &t_d, &t_d) == 1ULL &&
                ca_mul_si(ctx, &t_d, &t_d, -4) == 1ULL &&
                ca_add(ctx, &den0, &t_c, &t_d) == 1ULL && ca_sub(ctx, &den0, &den0, &pi_c) == 1ULL);
    ASSERT_TRUE(num0.field_idx != 0ULL && den0.field_idx != 0ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &num0) == T_TRUE && ca_check_is_zero(ctx, &den0) == T_TRUE);
    ASSERT_TRUE(ca_div(ctx, &pole0, &num0, &den0) == 1ULL && pole0.field_idx != 0ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &pole0) == T_UNKNOWN);
    /* ca_log on hidden zero num0 MUST fail closed (0ULL)! */
    ASSERT_TRUE(ca_log(ctx, &mzero, &num0) == 0ULL);
    /* ca_simplify_logs_is_zero on CA_SPECIAL_UINF MUST return 0ULL! */
    ASSERT_TRUE(ca_inv(ctx, &uinf_c, &zero_c) == 1ULL && uinf_c.special == CA_SPECIAL_UINF);
    ASSERT_TRUE(ca_simplify_logs_is_zero(ctx, &uinf_c) == 0ULL);

    /* P0-D: Non-canonical quadratic generators (-sqrt(2), -i) in ca_sqrt_denest_nf + aliasing */
    ca_env_reset(&env);
    ctx = &env.ctx;
    qqbar_t qs2, qms2, qni;
    qqbar_init(&qs2); qqbar_init(&qms2); qqbar_init(&qni);
    ASSERT_TRUE(qqbar_sqrt_ui(&env.qctx, &qs2, 2ULL) == 1ULL &&
                qqbar_neg(&env.qctx, &qms2, &qs2) == 1ULL &&
                qqbar_i(&env.qctx, &qi) == 1ULL &&
                qqbar_neg(&env.qctx, &qni, &qi) == 1ULL);
    ca_t e_ms2, x_quad, sq_quad, pos_s2, want_q, e_ni, x_gauss, sq_gauss, pos_i, want_g, two_d;
    ca_init(&e_ms2); ca_init(&x_quad); ca_init(&sq_quad); ca_init(&pos_s2); ca_init(&want_q);
    ca_init(&e_ni); ca_init(&x_gauss); ca_init(&sq_gauss); ca_init(&pos_i); ca_init(&want_g);
    ca_init(&two_d);
    ASSERT_TRUE(ca_set_qqbar(ctx, &e_ms2, &qms2) == 1ULL);
    /* x_quad = 3 + 2 * (-sqrt(2)) = 3 - 2*sqrt(2) = (sqrt(2) - 1)^2 */
    ASSERT_TRUE(ca_mul_si(ctx, &x_quad, &e_ms2, 2) == 1ULL &&
                ca_add_si(ctx, &x_quad, &x_quad, 3) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &sq_quad, &x_quad) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &two_d, 2) == 1ULL && ca_sqrt(ctx, &pos_s2, &two_d) == 1ULL &&
                ca_sub_si(ctx, &want_q, &pos_s2, 1) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &sq_quad, &want_q) == T_TRUE);
    /* In-place aliasing ca_sqrt(ctx, &x_quad, &x_quad) */
    ASSERT_TRUE(ca_sqrt(ctx, &x_quad, &x_quad) == 1ULL &&
                ca_check_equal(ctx, &x_quad, &want_q) == T_TRUE);
    /* Gaussian with -i: x_gauss = 3 + 4 * (-i) = 3 - 4i => principal sqrt = 2 - i */
    ASSERT_TRUE(ca_set_qqbar(ctx, &e_ni, &qni) == 1ULL &&
                ca_mul_si(ctx, &x_gauss, &e_ni, 4) == 1ULL &&
                ca_add_si(ctx, &x_gauss, &x_gauss, 3) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &sq_gauss, &x_gauss) == 1ULL &&
                ca_i(ctx, &pos_i) == 1ULL && ca_neg(ctx, &want_g, &pos_i) == 1ULL &&
                ca_add_si(ctx, &want_g, &want_g, 2) == 1ULL &&
                ca_check_equal(ctx, &sq_gauss, &want_g) == T_TRUE);

    /* P0-E: ca_mat_det on [[exp(e^(-500)) - 1, 0], [0, 1]] with prec_limit = 128 MUST fail closed (0ULL) */
    ca_ctx_set_option(ctx, CA_OPT_PREC_LIMIT, 128ULL);
    ca_t em500, tiny_unk, det_res;
    ca_init(&em500); ca_init(&tiny_unk); ca_init(&det_res);
    ASSERT_TRUE(ca_set_si(ctx, &em500, -500) == 1ULL && ca_exp(ctx, &em500, &em500) == 1ULL &&
                ca_exp(ctx, &tiny_unk, &em500) == 1ULL && ca_sub_si(ctx, &tiny_unk, &tiny_unk, 1) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &tiny_unk) == T_UNKNOWN);
    ca_t tiny_e[4];
    ASSERT_TRUE(ca_set(ctx, &tiny_e[0], &tiny_unk) == 1ULL);
    ca_zero(ctx, &tiny_e[1]);
    ca_zero(ctx, &tiny_e[2]);
    ca_one(ctx, &tiny_e[3]);
    ca_mat_t tiny_m = { tiny_e, 2ULL, 2ULL };
    ASSERT_TRUE(ca_mat_det(ctx, &det_res, &tiny_m) == 0ULL);

    /* P0-F: ca_root_of_unity overflow guard + CA_OPT_PREC_LIMIT clamping */
    ca_t rou_bad; ca_init(&rou_bad);
    ASSERT_TRUE(ca_root_of_unity(ctx, &rou_bad, (-9223372036854775807LL - 1LL),
                                 0xFFFFFFFFFFFFFFFFULL) == 0ULL);
    ca_ctx_set_option(ctx, CA_OPT_PREC_LIMIT, 0xFFFFFFFFFFFFFFFFULL);
    ASSERT_TRUE(ctx->prec_limit == 16777216ULL);
  }
  printf("[PASS 8/8] 5-model P0 regression suite (Vieta/conj/pole/denest/det/rou/log) (%.2f ms)\n",
         now_ms() - t0);

  double total = 0.0;
  for (int i = 0; i < 8; i++) total += times[i];
  printf("\n=== Summary Table ===\n");
  static const char *names[8] = {
    "0. quickstart ((pi-3)^2 + Op5)",
    "1. elementary.c (12 identities)",
    "2. binet.c (F_0..200 + Op0)",
    "3. machin.c (6 pi/log2 + Op1/2)",
    "4. swinnerton_dyer_poly (S_1..S_5)",
    "5. huge_expr.c (7000-op DAG)",
    "6. hilbert_matrix (H_2..H_6 + Op3)",
    "7. dft.c (N=4..12 + Op4)"
  };
  for (int i = 0; i < 8; i++) {
    printf("  %-36s : %8.2f ms\n", names[i], times[i]);
  }
  printf("  %-36s : %8.2f ms\n", "TOTAL", total);
  printf("CaCert live checks: %" PRIu64 " PASS, %" PRIu64 " tampered REJECT\n",
         (uint64_t)cert_pass, (uint64_t)cert_tamper_reject);
  printf("ALL 8 CALCIUM EXAMPLES + LIVE CACERT CERTIFICATION PASSED!\n");
  return 0;
}
"""


def verify_balls(stdout: str) -> None:
    """Verify printed Quickstart 128-bit ball (pi - 3)^2 against 60-digit exact reference."""
    with localcontext() as lctx:
        lctx.prec = 80
        pi_ref = Decimal("3.141592653589793238462643383279502884197169399375105820974944")
        target = (pi_ref - Decimal(3)) ** 2
        found = False
        for line in stdout.splitlines():
            if line.startswith("BALL quickstart_pi_m3_sq "):
                parts = line.split()
                mant = int(parts[2], 0)
                exp = int(parts[3])
                rm = int(parts[4])
                rexp = int(parts[5])
                mid = Decimal(mant) * (Decimal(2) ** exp)
                rad = Decimal(rm) * (Decimal(2) ** (rexp - 30)) if rm > 0 else Decimal(0)
                err = abs(mid - target)
                if err > rad:
                    raise AssertionError(
                        f"Quickstart ball does NOT enclose (pi-3)^2: err={err} > rad={rad}"
                    )
                if rad > Decimal(2) ** (-110):
                    raise AssertionError(f"Quickstart ball too wide: rad={rad}")
                found = True
        if not found:
            raise AssertionError("Missing BALL quickstart_pi_m3_sq output line!")


def main() -> int:
    bench = "--bench" in sys.argv[1:]
    with tempfile.TemporaryDirectory(prefix="flint_ca_ex_") as tmp:
        td = Path(tmp)
        headers = [
            ("c0_std_bignum.h", BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
            ("flint_types.h", FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
            ("flint_poly_types.h", FLINT_SRC / "PolyHeader.lean",
             'c0_header! "flint_poly_types.h" '),
            ("flint_arb_types.h", FLINT_SRC / "ArbHeader.lean",
             'c0_header! "flint_arb_types.h" '),
            ("flint_qqbar_types.h", FLINT_SRC / "QqbarHeader.lean",
             'c0_header! "flint_qqbar_types.h" '),
            ("flint_ca_types.h", FLINT_SRC / "CaHeader.lean", 'c0_header! "flint_ca_types.h" '),
        ]
        for hname, path, marker in headers:
            (td / hname).write_text(extract_c0_str(path, marker), encoding="utf-8")

        bn_c = td / "bignum.c"
        bn_c.write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + extract_bn_prims(LCNF_BN) + "\n"
            + extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ").replace(
                '#include "c0_std_bignum.h"', ""
            ) + "\n"
            + extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ").replace(
                '#include "c0_std_bignum.h"', ""
            ) + "\n",
            encoding="utf-8",
        )

        opt = "-O3" if bench else "-O2"
        san_flags = [] if bench else [
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
        ]
        strict_flags = [
            "-std=c11", opt,
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            *san_flags,
            f"-I{C0_H}", f"-I{td}",
        ]

        flint_units = [
            ("Mag", "flint_c0! flintMag "),
            ("Arf", "flint_c0! flintArf "),
            ("Arb", "flint_c0! flintArb "),
            ("Acb", "flint_c0! flintAcb "),
            ("FmpzPoly", "flint_c0! flintFmpzPoly "),
            ("FmpqPoly", "flint_c0! flintFmpqPoly "),
            ("FmpqMat", "flint_c0! flintFmpqMat "),
            ("FmpzMpoly", "flint_c0! flintFmpzMpoly "),
            ("Qqbar", "flint_c0! flintQqbar "),
            ("QqbarRoots", "flint_c0! flintQqbarRoots "),
            ("CaField", "flint_c0! flintCaField "),
            ("Ca", "flint_c0! flintCa "),
            ("CaPoly", "flint_c0! flintCaPoly "),
            ("CaMat", "flint_c0! flintCaMat "),
            ("CaCert", "flint_c0! flintCaCert "),
        ]
        objs: list[str] = []
        for unit, marker in flint_units:
            cf = td / f"{unit}.c"
            obj = td / f"{unit}.o"
            cf.write_text(
                '#include "c0.h"\n' + extract_c0_str(FLINT_SRC / f"{unit}.lean", marker) + "\n",
                encoding="utf-8",
            )
            extra = ["-Wno-unused-parameter"] if unit == "CaCert" else []
            subprocess.run(
                ["gcc", *strict_flags, *extra, "-c", str(cf), "-o", str(obj)], check=True
            )
            objs.append(str(obj))

        bn_obj = td / "bignum.o"
        bn_san = [] if bench else ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
        subprocess.run(
            ["gcc", "-std=c11", opt, *bn_san, f"-I{C0_H}", f"-I{td}",
             "-c", str(bn_c), "-o", str(bn_obj)],
            check=True,
        )
        objs.append(str(bn_obj))

        hf = td / "harness.c"
        h_obj = td / "harness.o"
        hf.write_text(HARNESS_C, encoding="utf-8")
        subprocess.run(["gcc", *strict_flags, "-c", str(hf), "-o", str(h_obj)], check=True)
        objs.append(str(h_obj))

        exe = td / "test_calcium_examples"
        subprocess.run(["gcc", *san_flags, *objs, "-o", str(exe)], check=True)
        mode = "BENCH (-O3 native)" if bench else "SANITIZED (-O2 UBSan+ASan+LSan)"
        print(f"Mode: {mode}")
        res = subprocess.run([str(exe)], capture_output=True, text=True)
        print(res.stdout, end="")
        if res.returncode != 0:
            print(res.stderr, end="", file=sys.stderr)
            return res.returncode
        verify_balls(res.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
