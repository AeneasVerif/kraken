#!/usr/bin/env python3
"""5 Flagship Real-World Applications for Verified LeanQbe FLINT 3 / Arb / Qqbar / Calcium.

Workloads:
  1. Quantum Circuit Equivalence & Quantum Information:
     - 8x8 Clifford+T Toffoli gate synthesis (Nielsen & Chuang Fig. 4.9, 7 T-gates):
       certify U_circuit - U_Toffoli = 0 and U^dag U - I_8 = 0 over Q(zeta_8, sqrt(2)).
     - Exact SIC-POVM equiangularity |<psi_j | psi_k>|^2 = 1/(d+1) for d=2 (tetrahedron)
       and d=3 (Hesse Weyl-Heisenberg SIC-POVM, 9 states, 81 overlaps + completeness),
       plus Tsirelson CHSH bound <Phi+|S|Phi+> = 2*sqrt(2) and S^3 = 8*S.
  2. Degenerate Exact Computational Geometry Predicates (orient2d, inCircle):
     - Exact algebraic circle-circle & line-circle intersections (exact 0 degeneracies).
     - 10^-30 near-degenerate perturbations where IEEE-754 double collapses to 0.0
       while exact ca_mat_det + qqbar_cmp_re certifies opposite signs (+1 vs -1).
     - Irrational-angle rotated regular n-gons (n = 5, 8, 12, 17): exact inCircle = 0.
  3. Pathological Clustered-Root & Ill-Conditioned Polynomial Isolation:
     - Mignotte clustered polynomials M_{d,a}(x) = x^d - 2*(a*x - 1)^2 for
       d in {6, 8}, a in {100, 1000} (certified real isolation + bracketing 1/a +
       root separation < 2*a^{-(d+2)/2} + complex isolation & ca_poly_set_roots check).
     - Wilkinson polynomial W_12(x) = prod_{k=1}^{12} (x - k): exact real isolation
       + ca_poly_set_roots reconstruction prod(x - r_k) - W_12(x) = 0.
  4. Gauss's 17-gon + Ramanujan Radicals + Wester CAS Zero-Equivalence:
     - Gauss's 4-deep nested radical for cos(2*pi/17) == Re(zeta_17).
     - Nested radical denesting (ca_sqrt_denest_nf) & Ramanujan radical identities.
     - Wester CAS zero-equivalence: e^{i*pi}+1=0, log(72)-3*log(2)-2*log(3)=0,
       log(360)-3*log(2)-2*log(3)-log(5)=0, Machin 4*atan(1/5)-atan(1/239)-pi/4=0,
       atanh(1/2)-log(3)/2=0, 2*atanh(1/3)-log(2)=0, trig/exp identities.
  5. Exact Algebraic Spectral Graph Theory with Repeated Eigenvalues:
     - Petersen graph (10x10): {3^(1), 1^(5), (-2)^(4)} => E = 16, Cayley-Hamilton p_A(A)=0.
     - Cycle C_5 (5x5): {2^(1), ((-1+-sqrt(5))/2)^(2)} => E = 2 + 2*sqrt(5), p_A(A)=0.
     - Icosahedron graph (12x12): {5^(1), sqrt(5)^(3), (-1)^(5), (-sqrt(5))^(3)}
       => E = 10 + 6*sqrt(5), full 12x12 Cayley-Hamilton p_A(A)=0.

Usage:
  python3 -B test/flint/test_cas_applications.py --gcc-only
  python3 -B test/flint/test_cas_applications.py [--runs 3] [--no-inline]
"""

from __future__ import annotations

import argparse
import re
import statistics
import subprocess
import sys
import tempfile
import time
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
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include "c0.h"
#include "flint_ca_types.h"

/* BigNum / BigRat */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);

/* Arb / Acb */
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);

/* FmpzPoly / FmpqPoly */
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                              const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);

/* Qqbar */
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_zero(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_one(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v);
extern u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern u64 qqbar_get_fmpq(QqbarCtx *ctx, BigRat *res, const qqbar_t *x);
extern ulong qqbar_degree(const qqbar_t *x);
extern u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sqrt(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *ivals_out,
                                             const fmpq_poly_t *p);
extern ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out,
                                   const fmpq_poly_t *p);

/* Calcium */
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
extern u64 ca_conj(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_re(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_im(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs2(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_abs(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sqrt(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sqrt_denest_nf(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_root_of_unity(ca_ctx_t *ctx, ca_t *res, slong p, ulong q);
extern u64 ca_exp(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_cos(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_sin(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_log(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atan(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_atanh(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_simplify_logs_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern truth_t ca_check_is_zero(ca_ctx_t *ctx, const ca_t *x);
extern truth_t ca_check_equal(ca_ctx_t *ctx, const ca_t *x, const ca_t *y);

/* CaPoly & CaMat */
extern u64 ca_poly_fit_length(ca_ctx_t *ctx, ca_poly_t *p, ulong len);
extern u64 ca_poly_set_roots(ca_ctx_t *ctx, ca_poly_t *res, const ca_t *roots, ulong n);
extern u64 ca_poly_evaluate(ca_ctx_t *ctx, ca_t *res, const ca_poly_t *p, const ca_t *x);
extern void ca_mat_zero(ca_ctx_t *ctx, ca_mat_t *mat);
extern void ca_mat_one(ca_ctx_t *ctx, ca_mat_t *mat);
extern u64 ca_mat_set(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *mat);
extern u64 ca_mat_mul(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_sub(ca_ctx_t *ctx, ca_mat_t *res, const ca_mat_t *a, const ca_mat_t *b);
extern u64 ca_mat_det(ca_ctx_t *ctx, ca_t *det, const ca_mat_t *mat);
extern u64 ca_mat_charpoly(ca_ctx_t *ctx, ca_poly_t *cp, const ca_mat_t *mat);
extern u64 ca_mat_eigenvalues(ca_ctx_t *ctx, ca_t *eigs_out, ulong *count_out,
                              const ca_mat_t *mat);

#define ASSERT_TRUE(cond)                                                          \
  do {                                                                             \
    if (!(cond)) {                                                                 \
      fprintf(stderr, "CAS APP FAIL at line %d: %s\n", __LINE__, #cond);           \
      return 1;                                                                    \
    }                                                                              \
  } while (0)

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx pctx;
  ArbCtx actx;
  QqbarCtx qctx;
  ca_ext_t exts[512];
  ca_field_t fields[512];
  ca_t args[512];
  CaCtxBufs bufs;
  ca_ctx_t ctx;
} CaEnv;

static u64 g_pool_buf[12 << 20];
static u8 g_arena_buf[128 << 20];
static u8 g_arb_scratch[8 << 20];

static void ca_env_reset(CaEnv *env) {
  if (bi_pool_init(&env->pool, g_pool_buf, 12ULL << 20, 65536ULL) == 0ULL) abort();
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
  env->bufs.ext_cap = 512ULL;
  env->bufs.fields = env->fields;
  env->bufs.field_cap = 512ULL;
  env->bufs.ext_args = env->args;
  env->bufs.arg_cap = 512ULL;
  if (ca_ctx_init(&env->ctx, &env->pctx, &env->actx, &env->qctx, &env->bufs) == 0ULL) abort();
}

static u8 *drv_alloc(FlintArena *arena, u64 bytes) {
  if (bytes == 0ULL) bytes = 8ULL;
  u64 aligned = (bytes + 7ULL) & ~7ULL;
  if (arena->top + aligned > arena->cap) abort();
  u8 *p = arena->buf + arena->top;
  arena->top += aligned;
  return p;
}

static u64 ca_set_rat_si(ca_ctx_t *ctx, ca_t *res, i64 n, i64 d) {
  BigRat q;
  if (br_from_i64_pair(ctx->poly->pool, &q, n, d) == 0ULL) return 0ULL;
  return ca_set_fmpq(ctx, res, &q);
}

static u64 bi_pow10(BiPool *pool, ulong e) {
  u64 acc = BI_ONE;
  u64 base = bi_from_i64(pool, 10LL);
  for (ulong i = 0ULL; i < e; i++) {
    acc = bi_mul(pool, acc, base);
  }
  return acc;
}

static u64 bi_pow_i64(BiPool *pool, i64 b, ulong e) {
  u64 acc = BI_ONE;
  u64 base = bi_from_i64(pool, b);
  for (ulong i = 0ULL; i < e; i++) {
    acc = bi_mul(pool, acc, base);
  }
  return acc;
}

static void init_mat(ca_ctx_t *ctx, ca_mat_t *m, ca_t *buf, ulong r, ulong c) {
  m->entries = buf;
  m->r = r;
  m->c = c;
  for (ulong i = 0ULL; i < r * c; i++) ca_init(&buf[i]);
  ca_mat_zero(ctx, m);
}

/* ============================================================================
 * APP 1: Quantum Circuit Equivalence & Quantum Information
 * ============================================================================ */

static int apply_gate_left(ca_ctx_t *ctx, ca_mat_t *acc, const ca_mat_t *gate) {
  ca_t tmp_buf[64];
  ca_mat_t tmp;
  init_mat(ctx, &tmp, tmp_buf, 8ULL, 8ULL);
  if (ca_mat_mul(ctx, &tmp, gate, acc) == 0ULL) return 0;
  if (ca_mat_set(ctx, acc, &tmp) == 0ULL) return 0;
  return 1;
}

static int make_1q_gate_3q(ca_ctx_t *ctx, ca_mat_t *out, ulong qubit,
                           const ca_t *g00, const ca_t *g01,
                           const ca_t *g10, const ca_t *g11) {
  ca_mat_zero(ctx, out);
  ulong bit = 1ULL << (2ULL - qubit);
  for (ulong st = 0ULL; st < 8ULL; st++) {
    if ((st & bit) == 0ULL) {
      ulong st1 = st | bit;
      if (ca_set(ctx, &out->entries[st * 8ULL + st], g00) == 0ULL) return 0;
      if (ca_set(ctx, &out->entries[st * 8ULL + st1], g01) == 0ULL) return 0;
      if (ca_set(ctx, &out->entries[st1 * 8ULL + st], g10) == 0ULL) return 0;
      if (ca_set(ctx, &out->entries[st1 * 8ULL + st1], g11) == 0ULL) return 0;
    }
  }
  return 1;
}

static void make_cnot_3q(ca_ctx_t *ctx, ca_mat_t *out, ulong ctrl, ulong targ) {
  ca_mat_zero(ctx, out);
  ulong cbit = 1ULL << (2ULL - ctrl);
  ulong tbit = 1ULL << (2ULL - targ);
  for (ulong col = 0ULL; col < 8ULL; col++) {
    ulong row = ((col & cbit) != 0ULL) ? (col ^ tbit) : col;
    ca_one(ctx, &out->entries[row * 8ULL + col]);
  }
}

static int app1_quantum(CaEnv *env) {
  /* Part A: 8x8 Clifford+T Toffoli gate synthesis (Nielsen & Chuang Fig. 4.9) */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t z0, z1, neg1, s2, inv_s2, neg_inv_s2, z8, z8_dag, two;
    ca_init(&z0); ca_init(&z1); ca_init(&neg1); ca_init(&s2);
    ca_init(&inv_s2); ca_init(&neg_inv_s2); ca_init(&z8); ca_init(&z8_dag); ca_init(&two);

    ca_zero(ctx, &z0);
    ca_one(ctx, &z1);
    ASSERT_TRUE(ca_set_si(ctx, &neg1, -1) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &two, 2) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &s2, &two) == 1ULL);
    ASSERT_TRUE(ca_inv(ctx, &inv_s2, &s2) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &neg_inv_s2, &inv_s2) == 1ULL);
    ASSERT_TRUE(ca_root_of_unity(ctx, &z8, 1, 8ULL) == 1ULL);
    ASSERT_TRUE(ca_conj(ctx, &z8_dag, &z8) == 1ULL);

    ca_t u_buf[64], g_buf[64], tof_buf[64], diff_buf[64], udag_buf[64], prod_buf[64], id_buf[64];
    ca_mat_t U, G, Tof, Diff, Udag, Prod, Id8;
    init_mat(ctx, &U, u_buf, 8ULL, 8ULL);
    init_mat(ctx, &G, g_buf, 8ULL, 8ULL);
    init_mat(ctx, &Tof, tof_buf, 8ULL, 8ULL);
    init_mat(ctx, &Diff, diff_buf, 8ULL, 8ULL);
    init_mat(ctx, &Udag, udag_buf, 8ULL, 8ULL);
    init_mat(ctx, &Prod, prod_buf, 8ULL, 8ULL);
    init_mat(ctx, &Id8, id_buf, 8ULL, 8ULL);
    ca_mat_one(ctx, &U);
    ca_mat_one(ctx, &Id8);

    /* 1. H on q2 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &inv_s2, &inv_s2, &inv_s2, &neg_inv_s2));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 2. CNOT(q1 -> q2) */
    make_cnot_3q(ctx, &G, 1ULL, 2ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 3. T^dag on q2 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &z1, &z0, &z0, &z8_dag));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 4. CNOT(q0 -> q2) */
    make_cnot_3q(ctx, &G, 0ULL, 2ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 5. T on q2 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &z1, &z0, &z0, &z8));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 6. CNOT(q1 -> q2) */
    make_cnot_3q(ctx, &G, 1ULL, 2ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 7. T^dag on q2 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &z1, &z0, &z0, &z8_dag));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 8. CNOT(q0 -> q2) */
    make_cnot_3q(ctx, &G, 0ULL, 2ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 9. T on q1, T on q2 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 1ULL, &z1, &z0, &z0, &z8));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &z1, &z0, &z0, &z8));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 10. H on q2, CNOT(q0 -> q1) */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 2ULL, &inv_s2, &inv_s2, &inv_s2, &neg_inv_s2));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    make_cnot_3q(ctx, &G, 0ULL, 1ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 11. T on q0, T^dag on q1 */
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 0ULL, &z1, &z0, &z0, &z8));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    ASSERT_TRUE(make_1q_gate_3q(ctx, &G, 1ULL, &z1, &z0, &z0, &z8_dag));
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));
    /* 12. CNOT(q0 -> q1) */
    make_cnot_3q(ctx, &G, 0ULL, 1ULL);
    ASSERT_TRUE(apply_gate_left(ctx, &U, &G));

    /* Ideal Toffoli matrix: swaps |6> = |110> and |7> = |111> */
    ca_mat_one(ctx, &Tof);
    ca_zero(ctx, &Tof.entries[6ULL * 8ULL + 6ULL]);
    ca_zero(ctx, &Tof.entries[7ULL * 8ULL + 7ULL]);
    ca_one(ctx, &Tof.entries[6ULL * 8ULL + 7ULL]);
    ca_one(ctx, &Tof.entries[7ULL * 8ULL + 6ULL]);

    ASSERT_TRUE(ca_mat_sub(ctx, &Diff, &U, &Tof) == 1ULL);
    for (ulong i = 0ULL; i < 64ULL; i++) {
      ASSERT_TRUE(ca_check_is_zero(ctx, &Diff.entries[i]) == T_TRUE);
    }

    /* Certify unitarity U^dag * U - I_8 = 0 via ca_conj */
    for (ulong r = 0ULL; r < 8ULL; r++) {
      for (ulong c = 0ULL; c < 8ULL; c++) {
        ASSERT_TRUE(ca_conj(ctx, &Udag.entries[r * 8ULL + c],
                            &U.entries[c * 8ULL + r]) == 1ULL);
      }
    }
    ASSERT_TRUE(ca_mat_mul(ctx, &Prod, &Udag, &U) == 1ULL);
    ASSERT_TRUE(ca_mat_sub(ctx, &Diff, &Prod, &Id8) == 1ULL);
    for (ulong i = 0ULL; i < 64ULL; i++) {
      ASSERT_TRUE(ca_check_is_zero(ctx, &Diff.entries[i]) == T_TRUE);
    }
  }

  /* Part B: Exact SIC-POVM (d = 2 tetrahedron & d = 3 Hesse) + Tsirelson CHSH 2*sqrt(2) */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t ic, s2, s3, z8, r_amp, s_amp, t1, t2, one_third, one_quarter, c1, c2, c3;
    ca_init(&ic); ca_init(&s2); ca_init(&s3); ca_init(&z8);
    ca_init(&r_amp); ca_init(&s_amp); ca_init(&t1); ca_init(&t2);
    ca_init(&one_third); ca_init(&one_quarter); ca_init(&c1); ca_init(&c2); ca_init(&c3);

    ASSERT_TRUE(ca_i(ctx, &ic) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &c2, 2) == 1ULL && ca_sqrt(ctx, &s2, &c2) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &c3, 3) == 1ULL && ca_sqrt(ctx, &s3, &c3) == 1ULL);
    ASSERT_TRUE(ca_root_of_unity(ctx, &z8, 1, 8ULL) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &one_third, 1, 3) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &one_quarter, 1, 4) == 1ULL);
    ca_one(ctx, &c1);

    /* d = 2 SIC-POVM: Pauli orbit of |psi_0> = (sqrt((3+sqrt(3))/6), zeta_8*sqrt((3-sqrt(3))/6)) */
    ASSERT_TRUE(ca_add(ctx, &t1, &c3, &s3) == 1ULL && ca_div_si(ctx, &t1, &t1, 6) == 1ULL &&
                ca_sqrt(ctx, &r_amp, &t1) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &t2, &c3, &s3) == 1ULL && ca_div_si(ctx, &t2, &t2, 6) == 1ULL &&
                ca_sqrt(ctx, &s_amp, &t2) == 1ULL);
    ca_t psi2[4][2];
    for (ulong j = 0ULL; j < 4ULL; j++) {
      ca_init(&psi2[j][0]); ca_init(&psi2[j][1]);
    }
    /* |psi_0> = (r, z8*s) */
    ASSERT_TRUE(ca_set(ctx, &psi2[0][0], &r_amp) == 1ULL);
    ASSERT_TRUE(ca_mul(ctx, &psi2[0][1], &z8, &s_amp) == 1ULL);
    /* |psi_1> = Z |psi_0> = (r, -z8*s) */
    ASSERT_TRUE(ca_set(ctx, &psi2[1][0], &psi2[0][0]) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &psi2[1][1], &psi2[0][1]) == 1ULL);
    /* |psi_2> = X |psi_0> = (z8*s, r) */
    ASSERT_TRUE(ca_set(ctx, &psi2[2][0], &psi2[0][1]) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &psi2[2][1], &psi2[0][0]) == 1ULL);
    /* |psi_3> = Y |psi_0> = (-i*z8*s, i*r) */
    ASSERT_TRUE(ca_mul(ctx, &t1, &ic, &psi2[0][1]) == 1ULL &&
                ca_neg(ctx, &psi2[3][0], &t1) == 1ULL);
    ASSERT_TRUE(ca_mul(ctx, &psi2[3][1], &ic, &psi2[0][0]) == 1ULL);

    for (ulong j = 0ULL; j < 4ULL; j++) {
      for (ulong k = 0ULL; k < 4ULL; k++) {
        ca_t ip, c_j0, c_j1, p0, p1, a2, diff;
        ca_init(&ip); ca_init(&c_j0); ca_init(&c_j1);
        ca_init(&p0); ca_init(&p1); ca_init(&a2); ca_init(&diff);
        ASSERT_TRUE(ca_conj(ctx, &c_j0, &psi2[j][0]) == 1ULL);
        ASSERT_TRUE(ca_conj(ctx, &c_j1, &psi2[j][1]) == 1ULL);
        ASSERT_TRUE(ca_mul(ctx, &p0, &c_j0, &psi2[k][0]) == 1ULL);
        ASSERT_TRUE(ca_mul(ctx, &p1, &c_j1, &psi2[k][1]) == 1ULL);
        ASSERT_TRUE(ca_add(ctx, &ip, &p0, &p1) == 1ULL);
        ASSERT_TRUE(ca_abs2(ctx, &a2, &ip) == 1ULL);
        ASSERT_TRUE(ca_sub(ctx, &diff, &a2, (j == k) ? &c1 : &one_third) == 1ULL);
        ASSERT_TRUE(ca_check_is_zero(ctx, &diff) == T_TRUE);
      }
    }

    /* d = 3 Hesse Weyl-Heisenberg SIC-POVM: 9 states X^a Z^b (0, 1, -1)^T / sqrt(2) */
    ca_t w[3], inv_s2, neg_inv_s2;
    ca_init(&w[0]); ca_init(&w[1]); ca_init(&w[2]);
    ca_init(&inv_s2); ca_init(&neg_inv_s2);
    ca_one(ctx, &w[0]);
    ASSERT_TRUE(ca_root_of_unity(ctx, &w[1], 1, 3ULL) == 1ULL);
    ASSERT_TRUE(ca_sqr(ctx, &w[2], &w[1]) == 1ULL);
    ASSERT_TRUE(ca_inv(ctx, &inv_s2, &s2) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &neg_inv_s2, &inv_s2) == 1ULL);

    ca_t psi3[9][3];
    for (ulong a = 0ULL; a < 3ULL; a++) {
      for (ulong b = 0ULL; b < 3ULL; b++) {
        ulong idx = a * 3ULL + b;
        for (ulong r = 0ULL; r < 3ULL; r++) {
          ca_init(&psi3[idx][r]);
          ca_zero(ctx, &psi3[idx][r]);
        }
        /* Z^b (0, 1, -1)/sqrt(2) = (0, w^b / sqrt(2), -w^{2b} / sqrt(2)) */
        /* X^a shifts index r -> (r + a) % 3 */
        ASSERT_TRUE(ca_mul(ctx, &psi3[idx][(1ULL + a) % 3ULL], &w[b % 3ULL], &inv_s2) == 1ULL);
        ASSERT_TRUE(ca_mul(ctx, &psi3[idx][(2ULL + a) % 3ULL],
                           &w[(2ULL * b) % 3ULL], &neg_inv_s2) == 1ULL);
      }
    }
    /* Certify all 81 overlaps |<psi_j | psi_k>|^2 = delta_{jk} + (1 - delta_{jk})/4 */
    for (ulong j = 0ULL; j < 9ULL; j++) {
      for (ulong k = 0ULL; k < 9ULL; k++) {
        ca_t ip, cj, pk, a2, diff;
        ca_init(&ip); ca_init(&cj); ca_init(&pk); ca_init(&a2); ca_init(&diff);
        ca_zero(ctx, &ip);
        for (ulong r = 0ULL; r < 3ULL; r++) {
          ASSERT_TRUE(ca_conj(ctx, &cj, &psi3[j][r]) == 1ULL);
          ASSERT_TRUE(ca_mul(ctx, &pk, &cj, &psi3[k][r]) == 1ULL);
          ASSERT_TRUE(ca_add(ctx, &ip, &ip, &pk) == 1ULL);
        }
        ASSERT_TRUE(ca_abs2(ctx, &a2, &ip) == 1ULL);
        ASSERT_TRUE(ca_sub(ctx, &diff, &a2, (j == k) ? &c1 : &one_quarter) == 1ULL);
        ASSERT_TRUE(ca_check_is_zero(ctx, &diff) == T_TRUE);
      }
    }
    /* Certify POVM completeness: (1/3) sum_{j=0}^8 |psi_j><psi_j| = I_3 */
    for (ulong r = 0ULL; r < 3ULL; r++) {
      for (ulong c = 0ULL; c < 3ULL; c++) {
        ca_t acc, cj, term, scaled, diff;
        ca_init(&acc); ca_init(&cj); ca_init(&term); ca_init(&scaled); ca_init(&diff);
        ca_zero(ctx, &acc);
        for (ulong j = 0ULL; j < 9ULL; j++) {
          ASSERT_TRUE(ca_conj(ctx, &cj, &psi3[j][c]) == 1ULL);
          ASSERT_TRUE(ca_mul(ctx, &term, &psi3[j][r], &cj) == 1ULL);
          ASSERT_TRUE(ca_add(ctx, &acc, &acc, &term) == 1ULL);
        }
        ASSERT_TRUE(ca_div_si(ctx, &scaled, &acc, 3) == 1ULL);
        if (r == c) {
          ASSERT_TRUE(ca_sub_si(ctx, &diff, &scaled, 1) == 1ULL);
        } else {
          ASSERT_TRUE(ca_set(ctx, &diff, &scaled) == 1ULL);
        }
        ASSERT_TRUE(ca_check_is_zero(ctx, &diff) == T_TRUE);
      }
    }

    /* Tsirelson CHSH bound: S = Z(x)(Z+X)/s2 + Z(x)(Z-X)/s2 + X(x)(Z+X)/s2 - X(x)(Z-X)/s2
       = sqrt(2)*(Z(x)Z + X(x)X) */
    ca_t s_buf[16], s2_buf[16], id4_buf[16];
    ca_mat_t S, S2, Id4;
    init_mat(ctx, &S, s_buf, 4ULL, 4ULL);
    init_mat(ctx, &S2, s2_buf, 4ULL, 4ULL);
    init_mat(ctx, &Id4, id4_buf, 4ULL, 4ULL);
    ca_mat_one(ctx, &Id4);
    ca_t neg_s2;
    ca_init(&neg_s2);
    ASSERT_TRUE(ca_neg(ctx, &neg_s2, &s2) == 1ULL);
    /* S = sqrt(2) * [[1,0,0,1],[0,-1,1,0],[0,1,-1,0],[1,0,0,1]] */
    ASSERT_TRUE(ca_set(ctx, &S.entries[0 * 4 + 0], &s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[0 * 4 + 3], &s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[1 * 4 + 1], &neg_s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[1 * 4 + 2], &s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[2 * 4 + 1], &s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[2 * 4 + 2], &neg_s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[3 * 4 + 0], &s2) == 1ULL);
    ASSERT_TRUE(ca_set(ctx, &S.entries[3 * 4 + 3], &s2) == 1ULL);
    /* Certify <Phi+|S|Phi+> = 2*sqrt(2) where |Phi+> = (1/sqrt(2))*(|00> + |11>) */
    ca_t exp_val, two_s2, diff;
    ca_init(&exp_val); ca_init(&two_s2); ca_init(&diff);
    ASSERT_TRUE(ca_add(ctx, &t1, &S.entries[0 * 4 + 0], &S.entries[0 * 4 + 3]) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &t2, &S.entries[3 * 4 + 0], &S.entries[3 * 4 + 3]) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &exp_val, &t1, &t2) == 1ULL);
    ASSERT_TRUE(ca_div_si(ctx, &exp_val, &exp_val, 2) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &two_s2, &s2, 2) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &exp_val, &two_s2) == T_TRUE);
    /* Certify Tsirelson algebraic identity S^3 = 8 * S (so spec(S) subseteq {0, +-2*sqrt(2)}) */
    ca_t s3_buf[16];
    ca_mat_t S3;
    init_mat(ctx, &S3, s3_buf, 4ULL, 4ULL);
    ASSERT_TRUE(ca_mat_mul(ctx, &S2, &S, &S) == 1ULL);
    ASSERT_TRUE(ca_mat_mul(ctx, &S3, &S2, &S) == 1ULL);
    for (ulong r = 0ULL; r < 4ULL; r++) {
      for (ulong c = 0ULL; c < 4ULL; c++) {
        ca_t expect;
        ca_init(&expect);
        ASSERT_TRUE(ca_mul_si(ctx, &expect, &S.entries[r * 4ULL + c], 8) == 1ULL);
        ASSERT_TRUE(ca_check_equal(ctx, &S3.entries[r * 4ULL + c], &expect) == T_TRUE);
      }
    }
  }
  return 0;
}

/* ============================================================================
 * APP 2: Degenerate Exact Computational Geometry Predicates
 * ============================================================================ */

static int ca_orient2d(ca_ctx_t *ctx, ca_t *det,
                       const ca_t *ax, const ca_t *ay,
                       const ca_t *bx, const ca_t *by,
                       const ca_t *cx, const ca_t *cy) {
  ca_t buf[9];
  ca_mat_t M;
  init_mat(ctx, &M, buf, 3ULL, 3ULL);
  if (ca_set(ctx, &M.entries[0], ax) == 0ULL || ca_set(ctx, &M.entries[1], ay) == 0ULL) return 0;
  ca_one(ctx, &M.entries[2]);
  if (ca_set(ctx, &M.entries[3], bx) == 0ULL || ca_set(ctx, &M.entries[4], by) == 0ULL) return 0;
  ca_one(ctx, &M.entries[5]);
  if (ca_set(ctx, &M.entries[6], cx) == 0ULL || ca_set(ctx, &M.entries[7], cy) == 0ULL) return 0;
  ca_one(ctx, &M.entries[8]);
  return ca_mat_det(ctx, det, &M) != 0ULL;
}

static int ca_incircle(ca_ctx_t *ctx, ca_t *det,
                       const ca_t *ax, const ca_t *ay,
                       const ca_t *bx, const ca_t *by,
                       const ca_t *cx, const ca_t *cy,
                       const ca_t *dx, const ca_t *dy) {
  ca_t buf[16];
  ca_mat_t M;
  init_mat(ctx, &M, buf, 4ULL, 4ULL);
  const ca_t *xs[4] = { ax, bx, cx, dx };
  const ca_t *ys[4] = { ay, by, cy, dy };
  for (ulong r = 0ULL; r < 4ULL; r++) {
    ca_t x2, y2, r2;
    ca_init(&x2); ca_init(&y2); ca_init(&r2);
    if (ca_set(ctx, &M.entries[r * 4ULL + 0ULL], xs[r]) == 0ULL) return 0;
    if (ca_set(ctx, &M.entries[r * 4ULL + 1ULL], ys[r]) == 0ULL) return 0;
    if (ca_sqr(ctx, &x2, xs[r]) == 0ULL || ca_sqr(ctx, &y2, ys[r]) == 0ULL ||
        ca_add(ctx, &r2, &x2, &y2) == 0ULL) return 0;
    if (ca_set(ctx, &M.entries[r * 4ULL + 2ULL], &r2) == 0ULL) return 0;
    ca_one(ctx, &M.entries[r * 4ULL + 3ULL]);
  }
  return ca_mat_det(ctx, det, &M) != 0ULL;
}

static double dbl_orient2d(double ax, double ay, double bx, double by, double cx, double cy) {
  return (ax - cx) * (by - cy) - (ay - cy) * (bx - cx);
}

static double dbl_incircle(double ax, double ay, double bx, double by,
                           double cx, double cy, double dx, double dy) {
  double adx = ax - dx, ady = ay - dy;
  double bdx = bx - dx, bdy = by - dy;
  double cdx = cx - dx, cdy = cy - dy;
  double al = adx * adx + ady * ady;
  double bl = bdx * bdx + bdy * bdy;
  double cl = cdx * cdx + cdy * cdy;
  return al * (bdx * cdy - bdy * cdx)
       - bl * (adx * cdy - ady * cdx)
       + cl * (adx * bdy - ady * bdx);
}

/* Sign of a real ca_t via certified arb_is_positive/arb_is_negative & qqbar_cmp_re */
static int ca_real_sign_cert(ca_ctx_t *ctx, const ca_t *x, int *sgn_out) {
  if (ca_check_is_zero(ctx, x) == T_TRUE) {
    *sgn_out = 0;
    return 1;
  }
  BigRat qr;
  if (ca_get_fmpq(ctx, &qr, x) == 1ULL) {
    qqbar_t qx, q0;
    qqbar_init(&qx); qqbar_init(&q0);
    if (qqbar_set_fmpq(ctx->qctx, &qx, &qr) == 0ULL ||
        qqbar_zero(ctx->qctx, &q0) == 0ULL) return 0;
    i64 c = qqbar_cmp_re(ctx->qctx, &qx, &q0);
    *sgn_out = (c > 0) ? 1 : ((c < 0) ? -1 : 0);
    return 1;
  }
  ulong prec = 128ULL;
  for (int it = 0; it < 8; it++) {
    acb_t b;
    if (ca_get_acb(ctx, &b, x, prec) == 0ULL) return 0;
    if (arb_is_positive(ctx->poly->pool, &b.real) != 0ULL) {
      *sgn_out = 1;
      return 1;
    }
    if (arb_is_negative(ctx->poly->pool, &b.real) != 0ULL) {
      *sgn_out = -1;
      return 1;
    }
    prec *= 2ULL;
  }
  return 0;
}

static int app2_geometry(CaEnv *env) {
  /* Part A: Exact circle-circle & line-circle intersections + 10^-30 perturbations */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t c0, c1, neg1, c2, c7, s2, s7, inv_s2, neg_inv_s2, half, half_s7, neg_half_s7;
    ca_t eps, det;
    ca_init(&c0); ca_init(&c1); ca_init(&neg1); ca_init(&c2); ca_init(&c7);
    ca_init(&s2); ca_init(&s7); ca_init(&inv_s2); ca_init(&neg_inv_s2);
    ca_init(&half); ca_init(&half_s7); ca_init(&neg_half_s7); ca_init(&eps); ca_init(&det);

    ca_zero(ctx, &c0);
    ca_one(ctx, &c1);
    ASSERT_TRUE(ca_set_si(ctx, &neg1, -1) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &c2, 2) == 1ULL && ca_sqrt(ctx, &s2, &c2) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &c7, 7) == 1ULL && ca_sqrt(ctx, &s7, &c7) == 1ULL);
    ASSERT_TRUE(ca_inv(ctx, &inv_s2, &s2) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &neg_inv_s2, &inv_s2) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &half, 1, 2) == 1ULL);
    ASSERT_TRUE(ca_div_si(ctx, &half_s7, &s7, 2) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &neg_half_s7, &half_s7) == 1ULL);

    /* eps = 10^-30 */
    BigRat eps_q;
    u64 ten30 = bi_pow10(&env->pool, 30ULL);
    ASSERT_TRUE(br_normalize(&env->pool, &eps_q, BI_ONE, ten30) == 1ULL);
    ASSERT_TRUE(ca_set_fmpq(ctx, &eps, &eps_q) == 1ULL);

    /* 1. Circle-circle intersection: x^2+y^2=2 and (x-1)^2+y^2=2 => P1=(1/2, s7/2), P2=(1/2, -s7/2)
          with P3=(s2, 0), P4=(-1, 1) all on x^2+y^2=2 => inCircle == 0 */
    ASSERT_TRUE(ca_incircle(ctx, &det,
                            &half, &half_s7, &half, &neg_half_s7,
                            &s2, &c0, &neg1, &c1));
    ASSERT_TRUE(ca_check_is_zero(ctx, &det) == T_TRUE);

    /* 2. Line-circle intersection: y=x and x^2+y^2=1 => A=(-1/s2,-1/s2), B=(0,0), C=(1/s2,1/s2) */
    ASSERT_TRUE(ca_orient2d(ctx, &det, &neg_inv_s2, &neg_inv_s2, &c0, &c0, &inv_s2, &inv_s2));
    ASSERT_TRUE(ca_check_is_zero(ctx, &det) == T_TRUE);

    /* Perturb C by +10^-30 in y: double collapses to 0.0, Calcium certifies > 0! */
    volatile double d_inv_s2 = 1.0 / sqrt(2.0);
    volatile double d_eps = 1e-30;
    double d_orient = dbl_orient2d(-d_inv_s2, -d_inv_s2, 0.0, 0.0, d_inv_s2, d_inv_s2 + d_eps);
    ASSERT_TRUE(d_orient == 0.0); /* IEEE-754 double fails to detect 10^-30 perturbation! */

    ca_t cy_plus, cy_minus;
    ca_init(&cy_plus); ca_init(&cy_minus);
    ASSERT_TRUE(ca_add(ctx, &cy_plus, &inv_s2, &eps) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &cy_minus, &inv_s2, &eps) == 1ULL);
    ASSERT_TRUE(ca_orient2d(ctx, &det, &neg_inv_s2, &neg_inv_s2, &c0, &c0, &inv_s2, &cy_plus));
    int sgn = 0;
    ASSERT_TRUE(ca_real_sign_cert(ctx, &det, &sgn) && sgn == 1);
    ASSERT_TRUE(ca_orient2d(ctx, &det, &neg_inv_s2, &neg_inv_s2, &c0, &c0, &inv_s2, &cy_minus));
    ASSERT_TRUE(ca_real_sign_cert(ctx, &det, &sgn) && sgn == -1);

    /* 3. Near-degenerate inCircle: A=(1,0), B=(0,1), C=(-1,0), D=(0,-1 +- 10^-30) */
    double d_ic_in = dbl_incircle(1.0, 0.0, 0.0, 1.0, -1.0, 0.0, 0.0, -1.0 + d_eps);
    double d_ic_out = dbl_incircle(1.0, 0.0, 0.0, 1.0, -1.0, 0.0, 0.0, -1.0 - d_eps);
    ASSERT_TRUE(d_ic_in == 0.0 && d_ic_out == 0.0); /* IEEE-754 double collapses both to 0! */

    ca_t dy_in, dy_out;
    ca_init(&dy_in); ca_init(&dy_out);
    ASSERT_TRUE(ca_add(ctx, &dy_in, &neg1, &eps) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &dy_out, &neg1, &eps) == 1ULL);
    /* Exact cocircular: inCircle == 0 */
    ASSERT_TRUE(ca_incircle(ctx, &det, &c1, &c0, &c0, &c1, &neg1, &c0, &c0, &neg1));
    ASSERT_TRUE(ca_check_is_zero(ctx, &det) == T_TRUE);
    /* Strictly inside (+1) and strictly outside (-1), certified via qqbar_cmp_re! */
    ASSERT_TRUE(ca_incircle(ctx, &det, &c1, &c0, &c0, &c1, &neg1, &c0, &c0, &dy_in));
    ASSERT_TRUE(ca_real_sign_cert(ctx, &det, &sgn) && sgn == 1);
    ASSERT_TRUE(ca_incircle(ctx, &det, &c1, &c0, &c0, &c1, &neg1, &c0, &c0, &dy_out));
    ASSERT_TRUE(ca_real_sign_cert(ctx, &det, &sgn) && sgn == -1);
  }

  /* Part B: Irrational-angle rotated regular n-gons (n = 5, 8, 12, 17): exact inCircle == 0 */
  const ulong ns[4] = { 5ULL, 8ULL, 12ULL, 17ULL };
  for (ulong ti = 0ULL; ti < 4ULL; ti++) {
    ulong n = ns[ti];
    ca_env_reset(env);
    ca_ctx_t *ctx = &env->ctx;
    /* Rotation u = (1 + i*sqrt(3))/2 = zeta_6 (irrational angle pi/3) for n=5,8,12,
       and u = (1 + 2i)/sqrt(5) (irrational angle atan(2)) for n=17?
       Even cleaner: for n in {5, 8, 12}, rotate by zeta_8 (pi/4); for n=17, rotate by
       e^{i*atan(3/4)} = (4 + 3i)/5 or zeta_17^k itself (already irrational angles 2*pi*k/17!).
       Wait: (3 + 4i)/5 has rational coords but irrational angle atan(4/3); and for n=5,8,12
       we use zeta_8 (irrational coords AND irrational angle pi/4)! */
    ca_t zn, rot, v[4], vx[4], vy[4], det;
    ca_init(&zn); ca_init(&rot); ca_init(&det);
    ASSERT_TRUE(ca_root_of_unity(ctx, &zn, 1, n) == 1ULL);
    if (n <= 12ULL) {
      ASSERT_TRUE(ca_root_of_unity(ctx, &rot, 1, 8ULL) == 1ULL);
    } else {
      /* For n = 17: rotate by (3 + 4i)/5 (unit modulus, irrational angle atan(4/3)) */
      ca_t ic, re_r, im_r, t;
      ca_init(&ic); ca_init(&re_r); ca_init(&im_r); ca_init(&t);
      ASSERT_TRUE(ca_i(ctx, &ic) == 1ULL);
      ASSERT_TRUE(ca_set_rat_si(ctx, &re_r, 3, 5) == 1ULL);
      ASSERT_TRUE(ca_set_rat_si(ctx, &im_r, 4, 5) == 1ULL);
      ASSERT_TRUE(ca_mul(ctx, &t, &ic, &im_r) == 1ULL &&
                  ca_add(ctx, &rot, &re_r, &t) == 1ULL);
    }
    for (ulong k = 0ULL; k < 4ULL; k++) {
      ca_t zk;
      ca_init(&zk); ca_init(&v[k]); ca_init(&vx[k]); ca_init(&vy[k]);
      ASSERT_TRUE(ca_pow_ui(ctx, &zk, &zn, k) == 1ULL);
      ASSERT_TRUE(ca_mul(ctx, &v[k], &zk, &rot) == 1ULL);
      ASSERT_TRUE(ca_re(ctx, &vx[k], &v[k]) == 1ULL);
      ASSERT_TRUE(ca_im(ctx, &vy[k], &v[k]) == 1ULL);
    }
    ASSERT_TRUE(ca_incircle(ctx, &det,
                            &vx[0], &vy[0], &vx[1], &vy[1],
                            &vx[2], &vy[2], &vx[3], &vy[3]));
    ASSERT_TRUE(ca_check_is_zero(ctx, &det) == T_TRUE);
  }
  return 0;
}

/* ============================================================================
 * APP 3: Pathological Clustered-Root & Ill-Conditioned Polynomial Isolation
 * ============================================================================ */

static int build_mignotte_poly(FlintPolyCtx *pctx, fmpq_poly_t *p, ulong d, i64 a) {
  /* M_{d,a}(x) = x^d - 2*(a*x - 1)^2 = x^d - 2*a^2*x^2 + 4*a*x - 2 */
  p->coeffs = (u64 *)drv_alloc(pctx->arena, (d + 1ULL) * sizeof(u64));
  p->alloc = d + 1ULL;
  p->length = d + 1ULL;
  p->den = BI_ONE;
  for (ulong i = 0ULL; i <= d; i++) p->coeffs[i] = BI_ZERO;
  p->coeffs[0ULL] = bi_from_i64(pctx->pool, -2LL);
  p->coeffs[1ULL] = bi_from_i64(pctx->pool, 4LL * a);
  p->coeffs[2ULL] = bi_from_i64(pctx->pool, -2LL * a * a);
  p->coeffs[d] = BI_ONE;
  return fmpq_poly_canonicalise(pctx->pool, p) != 0ULL;
}

static int build_wilkinson_poly(FlintPolyCtx *pctx, fmpq_poly_t *p, ulong n) {
  /* W_n(x) = prod_{k=1}^n (x - k) */
  u64 *cs = (u64 *)drv_alloc(pctx->arena, (n + 1ULL) * sizeof(u64));
  cs[0ULL] = BI_ONE;
  for (ulong i = 1ULL; i <= n; i++) cs[i] = BI_ZERO;
  for (ulong k = 1ULL; k <= n; k++) {
    u64 bk = bi_from_i64(pctx->pool, (i64)k);
    for (ulong j = k; j >= 1ULL; j--) {
      u64 prod = bi_mul(pctx->pool, cs[j], bk);
      cs[j] = bi_sub(pctx->pool, cs[j - 1ULL], prod);
    }
    cs[0ULL] = bi_neg(pctx->pool, bi_mul(pctx->pool, cs[0ULL], bk));
  }
  p->coeffs = cs;
  p->alloc = n + 1ULL;
  p->length = n + 1ULL;
  p->den = BI_ONE;
  return fmpq_poly_canonicalise(pctx->pool, p) != 0ULL;
}

static int app3_clustered_roots(CaEnv *env) {
  /* Part A: Mignotte clustered polynomials M_{d,a}(x) = x^d - 2*(a*x - 1)^2 */
  const ulong ds[5] = { 6ULL, 6ULL, 6ULL, 8ULL, 8ULL };
  const i64 as[5] = { 10LL, 100LL, 1000LL, 100LL, 1000LL };
  for (ulong ti = 0ULL; ti < 5ULL; ti++) {
    ulong d = ds[ti];
    i64 a = as[ti];
    ca_env_reset(env);
    fmpq_poly_t p;
    ASSERT_TRUE(build_mignotte_poly(&env->pctx, &p, d, a));

    qqbar_t rroots[16];
    QqbarIsoInterval ivals[16];
    for (ulong i = 0ULL; i < d; i++) qqbar_init(&rroots[i]);
    ulong nr = qqbar_roots_fmpq_poly_real_cert(&env->qctx, rroots, ivals, &p);
    /* For even d >= 6 and a >= 10, M_{d,a} has exactly 4 real roots:
       r0 < 0 < r1 < 1/a < r2 < r3 */
    ASSERT_TRUE(nr == 4ULL);
    for (ulong i = 0ULL; i + 1ULL < nr; i++) {
      ASSERT_TRUE(br_cmp(&env->pool, &ivals[i].hi, &ivals[i + 1ULL].lo) < 0);
      ASSERT_TRUE(qqbar_cmp_re(&env->qctx, &rroots[i], &rroots[i + 1ULL]) < 0);
    }
    /* Certify r1 < 1/a < r2 */
    BigRat inv_a;
    qqbar_t q_inv_a;
    qqbar_init(&q_inv_a);
    ASSERT_TRUE(br_from_i64_pair(&env->pool, &inv_a, 1LL, a) == 1ULL);
    ASSERT_TRUE(qqbar_set_fmpq(&env->qctx, &q_inv_a, &inv_a) == 1ULL);
    ASSERT_TRUE(qqbar_cmp_re(&env->qctx, &rroots[1], &q_inv_a) < 0);
    ASSERT_TRUE(qqbar_cmp_re(&env->qctx, &q_inv_a, &rroots[2]) < 0);

    /* Certify tight cluster separation: exact qqbar gap r2 - r1 < 2*a^{-(d+2)/2} */
    qqbar_t gap, bound;
    qqbar_init(&gap); qqbar_init(&bound);
    ASSERT_TRUE(qqbar_sub(&env->qctx, &gap, &rroots[2], &rroots[1]) == 1ULL);
    BigRat bnd_q;
    u64 a_pow = bi_pow_i64(&env->pool, a, (d + 2ULL) / 2ULL);
    ASSERT_TRUE(br_normalize(&env->pool, &bnd_q, bi_from_i64(&env->pool, 2LL), a_pow) == 1ULL);
    ASSERT_TRUE(qqbar_set_fmpq(&env->qctx, &bound, &bnd_q) == 1ULL);
    ASSERT_TRUE(qqbar_cmp_re(&env->qctx, &gap, &bound) < 0);

    /* For M_{6,10}: isolate all 6 complex roots via qqbar_roots_fmpq_poly, and lift via
       companion matrix + ca_mat_eigenvalues (shared Vieta Groebner field) for ca_poly_set_roots */
    if (d == 6ULL && a == 10LL) {
      qqbar_t croots[16];
      for (ulong i = 0ULL; i < d; i++) qqbar_init(&croots[i]);
      ulong nc = qqbar_roots_fmpq_poly(&env->qctx, croots, &p);
      ASSERT_TRUE(nc == d);

      ca_t comp_buf[36];
      ca_mat_t Comp;
      init_mat(&env->ctx, &Comp, comp_buf, d, d);
      for (ulong r = 1ULL; r < d; r++) {
        ca_one(&env->ctx, &Comp.entries[r * d + (r - 1ULL)]);
      }
      for (ulong r = 0ULL; r < d; r++) {
        ca_t neg_c;
        ca_init(&neg_c);
        ASSERT_TRUE(ca_set_fmpz(&env->ctx, &neg_c, p.coeffs[r]) == 1ULL);
        ASSERT_TRUE(ca_neg(&env->ctx, &Comp.entries[r * d + (d - 1ULL)], &neg_c) == 1ULL);
      }
      ca_t ca_roots[16];
      ulong eig_cnt = 0ULL;
      for (ulong i = 0ULL; i < d; i++) ca_init(&ca_roots[i]);
      ASSERT_TRUE(ca_mat_eigenvalues(&env->ctx, ca_roots, &eig_cnt, &Comp) == 1ULL);
      ASSERT_TRUE(eig_cnt == d);

      ca_poly_t rec = { NULL, 0ULL, 0ULL };
      ASSERT_TRUE(ca_poly_set_roots(&env->ctx, &rec, ca_roots, d) == 1ULL);
      ASSERT_TRUE(rec.length == d + 1ULL);
      for (ulong i = 0ULL; i <= d; i++) {
        ca_t expected;
        ca_init(&expected);
        ASSERT_TRUE(ca_set_fmpz(&env->ctx, &expected, p.coeffs[i]) == 1ULL);
        ASSERT_TRUE(ca_check_equal(&env->ctx, &rec.coeffs[i], &expected) == T_TRUE);
      }
    }
  }

  /* Part B: Wilkinson polynomial W_12(x) = prod_{k=1}^{12} (x - k) */
  ca_env_reset(env);
  {
    const ulong N = 12ULL;
    fmpq_poly_t w12;
    ASSERT_TRUE(build_wilkinson_poly(&env->pctx, &w12, N));
    qqbar_t roots[16];
    QqbarIsoInterval ivals[16];
    for (ulong i = 0ULL; i < N; i++) qqbar_init(&roots[i]);
    ulong nr = qqbar_roots_fmpq_poly_real_cert(&env->qctx, roots, ivals, &w12);
    ASSERT_TRUE(nr == N);
    ca_t ca_roots[16];
    for (ulong k = 0ULL; k < N; k++) {
      BigRat rk;
      ASSERT_TRUE(qqbar_get_fmpq(&env->qctx, &rk, &roots[k]) == 1ULL);
      ASSERT_TRUE(bi_cmp(&env->pool, rk.num, bi_from_i64(&env->pool, (i64)(k + 1ULL))) == 0);
      ASSERT_TRUE(rk.den == BI_ONE);
      ca_init(&ca_roots[k]);
      ASSERT_TRUE(ca_set_qqbar(&env->ctx, &ca_roots[k], &roots[k]) == 1ULL);
    }
    ca_poly_t rec = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(ca_poly_set_roots(&env->ctx, &rec, ca_roots, N) == 1ULL);
    ASSERT_TRUE(rec.length == N + 1ULL);
    for (ulong i = 0ULL; i <= N; i++) {
      ca_t expected;
      ca_init(&expected);
      ASSERT_TRUE(ca_set_fmpz(&env->ctx, &expected, w12.coeffs[i]) == 1ULL);
      ASSERT_TRUE(ca_check_equal(&env->ctx, &rec.coeffs[i], &expected) == T_TRUE);
    }
  }
  return 0;
}

/* ============================================================================
 * APP 4: Gauss's 17-gon + Ramanujan Radicals + Wester CAS Zero-Equivalence
 * ============================================================================ */

static int app4_gauss_ramanujan_wester(CaEnv *env) {
  /* Part A: Gauss's 4-deep nested radical for cos(2*pi/17) == Re(zeta_17) */
  ca_env_reset(env);
  {
    /* 1. Calcium: ca_root_of_unity(1, 17) => cos17_cyc = Re(zeta_17) satisfies exact degree-8
          minimal polynomial p17(x) = 256*x^8+128*x^7-448*x^6-192*x^5+240*x^4+80*x^3-40*x^2-8*x+1 */
    ca_ctx_t *ctx = &env->ctx;
    ca_t z17, cos17_cyc, cos17_rad, diff;
    ca_init(&z17); ca_init(&cos17_cyc); ca_init(&cos17_rad); ca_init(&diff);
    ASSERT_TRUE(ca_root_of_unity(ctx, &z17, 1, 17ULL) == 1ULL);
    ASSERT_TRUE(ca_re(ctx, &cos17_cyc, &z17) == 1ULL);

    const i64 mp17[9] = { 1, -8, -40, 80, 240, -192, -448, 128, 256 };
    ca_t mp_val;
    ca_init(&mp_val);
    ASSERT_TRUE(ca_set_si(ctx, &mp_val, mp17[8]) == 1ULL);
    for (int k = 7; k >= 0; k--) {
      ASSERT_TRUE(ca_mul(ctx, &mp_val, &mp_val, &cos17_cyc) == 1ULL);
      ASSERT_TRUE(ca_add_si(ctx, &mp_val, &mp_val, mp17[k]) == 1ULL);
    }
    ASSERT_TRUE(ca_check_is_zero(ctx, &mp_val) == T_TRUE);

    /* 2. Build Gauss's 4-deep nested radical formula via ca_sqrt:
          (-1 + s17 + sqrt(34-2*s17) + 2*sqrt(17+3*s17-sqrt(34-2*s17)-2*sqrt(34+2*s17))) / 16
          and certify exact agreement with Re(zeta_17) at 256-bit Arb precision +
          exact qqbar isolation of p17's 8 real roots (largest root = cos(2*pi/17)) */
    ca_t c17, c34, s17, two_s17, a_in, b_in, a, b, inner, s_inner, num, tmp;
    ca_init(&c17); ca_init(&c34); ca_init(&s17); ca_init(&two_s17);
    ca_init(&a_in); ca_init(&b_in); ca_init(&a); ca_init(&b);
    ca_init(&inner); ca_init(&s_inner); ca_init(&num); ca_init(&tmp);
    ASSERT_TRUE(ca_set_si(ctx, &c17, 17) == 1ULL && ca_set_si(ctx, &c34, 34) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &s17, &c17) == 1ULL && ca_mul_si(ctx, &two_s17, &s17, 2) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &a_in, &c34, &two_s17) == 1ULL && ca_sqrt(ctx, &a, &a_in) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &b_in, &c34, &two_s17) == 1ULL && ca_sqrt(ctx, &b, &b_in) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &tmp, &s17, 3) == 1ULL && ca_add(ctx, &inner, &c17, &tmp) == 1ULL &&
                ca_sub(ctx, &inner, &inner, &a) == 1ULL && ca_mul_si(ctx, &tmp, &b, 2) == 1ULL &&
                ca_sub(ctx, &inner, &inner, &tmp) == 1ULL && ca_sqrt(ctx, &s_inner, &inner) == 1ULL);
    ASSERT_TRUE(ca_sub_si(ctx, &num, &s17, 1) == 1ULL && ca_add(ctx, &num, &num, &a) == 1ULL &&
                ca_mul_si(ctx, &tmp, &s_inner, 2) == 1ULL && ca_add(ctx, &num, &num, &tmp) == 1ULL &&
                ca_div_si(ctx, &cos17_rad, &num, 16) == 1ULL);

    /* Verify Gauss algebraic tower identities: a*b = 8*sqrt(17), a^2 + b^2 = 68,
       and (cos17_cyc - cos17_rad) contains 0 at 256-bit certified Arb ball */
    ca_t ab_prod, eight_s17, a2, b2, sum_sq, c68;
    ca_init(&ab_prod); ca_init(&eight_s17); ca_init(&a2); ca_init(&b2);
    ca_init(&sum_sq); ca_init(&c68);
    ASSERT_TRUE(ca_sqr(ctx, &a2, &a) == 1ULL && ca_sqr(ctx, &b2, &b) == 1ULL &&
                ca_add(ctx, &sum_sq, &a2, &b2) == 1ULL && ca_set_si(ctx, &c68, 68) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &sum_sq, &c68) == T_TRUE);
    ASSERT_TRUE(ca_mul(ctx, &ab_prod, &a, &b) == 1ULL && ca_mul_si(ctx, &eight_s17, &s17, 8) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &diff, &ab_prod, &eight_s17) == 1ULL);
    acb_t ball;
    ASSERT_TRUE(ca_get_acb(ctx, &ball, &diff, 256ULL) == 1ULL);
    ASSERT_TRUE(acb_contains_zero(&env->pool, &ball) != 0ULL);

    ASSERT_TRUE(ca_sub(ctx, &diff, &cos17_cyc, &cos17_rad) == 1ULL);
    ASSERT_TRUE(ca_get_acb(ctx, &ball, &diff, 256ULL) == 1ULL);
    ASSERT_TRUE(acb_contains_zero(&env->pool, &ball) != 0ULL);

    /* Certify all 8 real roots of p17(x) via Sturm/IVT qqbar_roots_fmpq_poly_real_cert */
    fmpq_poly_t p17;
    p17.coeffs = (u64 *)drv_alloc(env->pctx.arena, 9ULL * sizeof(u64));
    p17.alloc = 9ULL;
    p17.length = 9ULL;
    p17.den = BI_ONE;
    for (ulong k = 0ULL; k < 9ULL; k++) p17.coeffs[k] = bi_from_i64(&env->pool, mp17[k]);
    ASSERT_TRUE(fmpq_poly_canonicalise(&env->pool, &p17) == 1ULL);
    qqbar_t r17[8];
    QqbarIsoInterval iv17[8];
    for (ulong k = 0ULL; k < 8ULL; k++) qqbar_init(&r17[k]);
    ASSERT_TRUE(qqbar_roots_fmpq_poly_real_cert(&env->qctx, r17, iv17, &p17) == 8ULL);
    ASSERT_TRUE(qqbar_degree(&r17[7]) == 8ULL);
  }

  /* Part B: Ramanujan & nested radical denesting (ca_sqrt_denest_nf + qqbar_sqrt) */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t s2, s3, a, b, c, d, r1, r2;
    ca_init(&s2); ca_init(&s3);
    ca_init(&a); ca_init(&b); ca_init(&c); ca_init(&d); ca_init(&r1); ca_init(&r2);

    ASSERT_TRUE(ca_set_si(ctx, &a, 2) == 1ULL && ca_sqrt(ctx, &s2, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 3) == 1ULL && ca_sqrt(ctx, &s3, &a) == 1ULL);

    /* 1. sqrt(3 + 2*sqrt(2)) == 1 + sqrt(2) via ca_sqrt_denest_nf */
    ASSERT_TRUE(ca_mul_si(ctx, &a, &s2, 2) == 1ULL && ca_add_si(ctx, &a, &a, 3) == 1ULL);
    ASSERT_TRUE(ca_sqrt_denest_nf(ctx, &r1, &a) == 1ULL);
    ASSERT_TRUE(ca_add_si(ctx, &r2, &s2, 1) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &r1, &r2) == T_TRUE);

    /* 2. sqrt(11 + 6*sqrt(2)) == 3 + sqrt(2) via ca_sqrt_denest_nf */
    ASSERT_TRUE(ca_mul_si(ctx, &a, &s2, 6) == 1ULL && ca_add_si(ctx, &a, &a, 11) == 1ULL);
    ASSERT_TRUE(ca_sqrt_denest_nf(ctx, &r1, &a) == 1ULL);
    ASSERT_TRUE(ca_add_si(ctx, &r2, &s2, 3) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &r1, &r2) == T_TRUE);

    /* 3. sqrt(7 + 4*sqrt(3)) + sqrt(7 - 4*sqrt(3)) == 4 via ca_sqrt */
    ASSERT_TRUE(ca_mul_si(ctx, &a, &s3, 4) == 1ULL && ca_add_si(ctx, &b, &a, 7) == 1ULL);
    ASSERT_TRUE(ca_neg(ctx, &c, &a) == 1ULL && ca_add_si(ctx, &c, &c, 7) == 1ULL);
    ASSERT_TRUE(ca_sqrt(ctx, &r1, &b) == 1ULL && ca_sqrt(ctx, &r2, &c) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &d, &r1, &r2) == 1ULL && ca_sub_si(ctx, &d, &d, 4) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &d) == T_TRUE);

    /* 4. Ramanujan nested radical: sqrt(1 + 2*sqrt(1 + 3*sqrt(1 + 4*sqrt(1 + 5*7)))) == 3 */
    ASSERT_TRUE(ca_set_si(ctx, &a, 36) == 1ULL && ca_sqrt(ctx, &a, &a) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &a, &a, 4) == 1ULL && ca_add_si(ctx, &a, &a, 1) == 1ULL &&
                ca_sqrt(ctx, &a, &a) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &a, &a, 3) == 1ULL && ca_add_si(ctx, &a, &a, 1) == 1ULL &&
                ca_sqrt(ctx, &a, &a) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &a, &a, 2) == 1ULL && ca_add_si(ctx, &a, &a, 1) == 1ULL &&
                ca_sqrt(ctx, &a, &a) == 1ULL);
    ASSERT_TRUE(ca_sub_si(ctx, &a, &a, 3) == 1ULL && ca_check_is_zero(ctx, &a) == T_TRUE);

    /* 5. Cross-field Ramanujan radicals in qqbar:
          sqrt(5 + 2*sqrt(6)) == sqrt(2) + sqrt(3) and
          sqrt(26 - 17*sqrt(2)) * sqrt(26 + 17*sqrt(2)) == 7*sqrt(2) */
    QqbarCtx *qctx = &env->qctx;
    qqbar_t qs2, qs3, qs6, q2, q5, q7, q17, q26, qa, qb, qr1, qr2, qrhs;
    qqbar_init(&qs2); qqbar_init(&qs3); qqbar_init(&qs6);
    qqbar_init(&q2); qqbar_init(&q5); qqbar_init(&q7); qqbar_init(&q17); qqbar_init(&q26);
    qqbar_init(&qa); qqbar_init(&qb); qqbar_init(&qr1); qqbar_init(&qr2); qqbar_init(&qrhs);
    ASSERT_TRUE(qqbar_sqrt_ui(qctx, &qs2, 2ULL) == 1ULL &&
                qqbar_sqrt_ui(qctx, &qs3, 3ULL) == 1ULL &&
                qqbar_sqrt_ui(qctx, &qs6, 6ULL) == 1ULL);
    ASSERT_TRUE(qqbar_set_si(qctx, &q2, 2) == 1ULL && qqbar_set_si(qctx, &q5, 5) == 1ULL &&
                qqbar_set_si(qctx, &q7, 7) == 1ULL && qqbar_set_si(qctx, &q17, 17) == 1ULL &&
                qqbar_set_si(qctx, &q26, 26) == 1ULL);

    ASSERT_TRUE(qqbar_mul(qctx, &qa, &q2, &qs6) == 1ULL &&
                qqbar_add(qctx, &qa, &q5, &qa) == 1ULL &&
                qqbar_sqrt(qctx, &qr1, &qa) == 1ULL &&
                qqbar_add(qctx, &qrhs, &qs2, &qs3) == 1ULL &&
                qqbar_equal(qctx, &qr1, &qrhs) == 1ULL);

    ASSERT_TRUE(qqbar_mul(qctx, &qa, &q17, &qs2) == 1ULL &&
                qqbar_sub(qctx, &qb, &q26, &qa) == 1ULL &&
                qqbar_add(qctx, &qa, &q26, &qa) == 1ULL &&
                qqbar_sqrt(qctx, &qr1, &qb) == 1ULL &&
                qqbar_sqrt(qctx, &qr2, &qa) == 1ULL &&
                qqbar_mul(qctx, &qr1, &qr1, &qr2) == 1ULL &&
                qqbar_mul(qctx, &qrhs, &q7, &qs2) == 1ULL &&
                qqbar_equal(qctx, &qr1, &qrhs) == 1ULL);
  }

  /* Part C: Wester CAS Zero-Equivalence (exp, log, atan, atanh, trig) */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t ic, pi_v, a, b, c, d, l2, l3, l5, l72, l360;
    ca_init(&ic); ca_init(&pi_v); ca_init(&a); ca_init(&b); ca_init(&c); ca_init(&d);
    ca_init(&l2); ca_init(&l3); ca_init(&l5); ca_init(&l72); ca_init(&l360);

    ASSERT_TRUE(ca_i(ctx, &ic) == 1ULL && ca_pi(ctx, &pi_v) == 1ULL);

    /* 1. Euler: e^{i*pi} + 1 = 0 */
    ASSERT_TRUE(ca_mul(ctx, &a, &ic, &pi_v) == 1ULL && ca_exp(ctx, &b, &a) == 1ULL &&
                ca_add_si(ctx, &c, &b, 1) == 1ULL && ca_check_is_zero(ctx, &c) == T_TRUE);

    /* 2. log(72) - 3*log(2) - 2*log(3) = 0 */
    ASSERT_TRUE(ca_set_si(ctx, &a, 2) == 1ULL && ca_log(ctx, &l2, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 3) == 1ULL && ca_log(ctx, &l3, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 5) == 1ULL && ca_log(ctx, &l5, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 72) == 1ULL && ca_log(ctx, &l72, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 360) == 1ULL && ca_log(ctx, &l360, &a) == 1ULL);

    ASSERT_TRUE(ca_mul_si(ctx, &a, &l2, 3) == 1ULL && ca_mul_si(ctx, &b, &l3, 2) == 1ULL &&
                ca_sub(ctx, &c, &l72, &a) == 1ULL && ca_sub(ctx, &c, &c, &b) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &c) == T_TRUE);

    /* 3. log(360) - 3*log(2) - 2*log(3) - log(5) = 0 */
    ASSERT_TRUE(ca_sub(ctx, &c, &l360, &a) == 1ULL && ca_sub(ctx, &c, &c, &b) == 1ULL &&
                ca_sub(ctx, &c, &c, &l5) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &c) == T_TRUE);

    /* 4. Machin: 4*atan(1/5) - atan(1/239) - pi/4 = 0 (exercises ca_simplify_logs_is_zero) */
    ASSERT_TRUE(ca_set_rat_si(ctx, &a, 1, 5) == 1ULL && ca_atan(ctx, &a, &a) == 1ULL &&
                ca_mul_si(ctx, &a, &a, 4) == 1ULL);
    ASSERT_TRUE(ca_set_rat_si(ctx, &b, 1, 239) == 1ULL && ca_atan(ctx, &b, &b) == 1ULL);
    ASSERT_TRUE(ca_div_si(ctx, &c, &pi_v, 4) == 1ULL);
    ASSERT_TRUE(ca_sub(ctx, &d, &a, &b) == 1ULL && ca_sub(ctx, &d, &d, &c) == 1ULL);
    ASSERT_TRUE(ca_simplify_logs_is_zero(ctx, &d) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &d) == T_TRUE);

    /* 5. Hyperbolic: atanh(1/2) - log(3)/2 = 0 and 2*atanh(1/3) - log(2) = 0 */
    ASSERT_TRUE(ca_set_rat_si(ctx, &a, 1, 2) == 1ULL && ca_atanh(ctx, &a, &a) == 1ULL &&
                ca_div_si(ctx, &b, &l3, 2) == 1ULL && ca_sub(ctx, &c, &a, &b) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &c) == T_TRUE);

    ASSERT_TRUE(ca_set_rat_si(ctx, &a, 1, 3) == 1ULL && ca_atanh(ctx, &a, &a) == 1ULL &&
                ca_mul_si(ctx, &a, &a, 2) == 1ULL && ca_sub(ctx, &c, &a, &l2) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &c) == T_TRUE);

    /* 6. Trig: cos(pi/6) = sqrt(3)/2, 4*cos(pi/5)^2 - 2*cos(pi/5) - 1 = 0, and
          cos(pi/3 + sqrt(2))^2 + sin(pi/3 + sqrt(2))^2 = 1 */
    ca_t s3, s2;
    ca_init(&s3); ca_init(&s2);
    ASSERT_TRUE(ca_set_si(ctx, &a, 3) == 1ULL && ca_sqrt(ctx, &s3, &a) == 1ULL);
    ASSERT_TRUE(ca_set_si(ctx, &a, 2) == 1ULL && ca_sqrt(ctx, &s2, &a) == 1ULL);
    ASSERT_TRUE(ca_div_si(ctx, &a, &pi_v, 6) == 1ULL && ca_cos(ctx, &b, &a) == 1ULL);
    ASSERT_TRUE(ca_div_si(ctx, &c, &s3, 2) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &b, &c) == T_TRUE);

    ASSERT_TRUE(ca_div_si(ctx, &a, &pi_v, 5) == 1ULL && ca_cos(ctx, &b, &a) == 1ULL);
    ASSERT_TRUE(ca_sqr(ctx, &c, &b) == 1ULL && ca_mul_si(ctx, &c, &c, 4) == 1ULL &&
                ca_mul_si(ctx, &d, &b, 2) == 1ULL && ca_sub(ctx, &c, &c, &d) == 1ULL &&
                ca_sub_si(ctx, &c, &c, 1) == 1ULL && ca_check_is_zero(ctx, &c) == T_TRUE);

    ASSERT_TRUE(ca_div_si(ctx, &a, &pi_v, 3) == 1ULL && ca_add(ctx, &a, &a, &s2) == 1ULL);
    ASSERT_TRUE(ca_cos(ctx, &b, &a) == 1ULL && ca_sin(ctx, &c, &a) == 1ULL);
    ASSERT_TRUE(ca_sqr(ctx, &b, &b) == 1ULL && ca_sqr(ctx, &c, &c) == 1ULL);
    ASSERT_TRUE(ca_add(ctx, &d, &b, &c) == 1ULL && ca_sub_si(ctx, &d, &d, 1) == 1ULL);
    ASSERT_TRUE(ca_check_is_zero(ctx, &d) == T_TRUE);
  }
  return 0;
}

/* ============================================================================
 * APP 5: Exact Algebraic Spectral Graph Theory with Repeated Eigenvalues
 * ============================================================================ */

static int poly_deriv(ca_ctx_t *ctx, ca_poly_t *dp, const ca_poly_t *p) {
  if (p->length <= 1ULL) {
    dp->length = 0ULL;
    return 1;
  }
  ulong dlen = p->length - 1ULL;
  if (ca_poly_fit_length(ctx, dp, dlen) == 0ULL) return 0;
  for (ulong i = 0ULL; i < dlen; i++) {
    if (ca_mul_si(ctx, &dp->coeffs[i], &p->coeffs[i + 1ULL], (slong)(i + 1ULL)) == 0ULL) return 0;
  }
  dp->length = dlen;
  return 1;
}

static int root_multiplicity(ca_ctx_t *ctx, const ca_poly_t *cp, const ca_t *r, ulong *mult_out) {
  ca_poly_t cur = { NULL, 0ULL, 0ULL };
  ca_poly_t nxt = { NULL, 0ULL, 0ULL };
  if (ca_poly_fit_length(ctx, &cur, cp->length) == 0ULL) return 0;
  for (ulong i = 0ULL; i < cp->length; i++) {
    if (ca_set(ctx, &cur.coeffs[i], &cp->coeffs[i]) == 0ULL) return 0;
  }
  cur.length = cp->length;

  ulong m = 0ULL;
  while (cur.length > 0ULL) {
    ca_t val;
    ca_init(&val);
    if (ca_poly_evaluate(ctx, &val, &cur, r) == 0ULL) return 0;
    truth_t z = ca_check_is_zero(ctx, &val);
    if (z == T_TRUE) {
      m++;
      if (!poly_deriv(ctx, &nxt, &cur)) return 0;
      ca_poly_t sw = cur;
      cur = nxt;
      nxt = sw;
    } else if (z == T_FALSE) {
      break;
    } else {
      return 0;
    }
  }
  *mult_out = m;
  return 1;
}

/* Verify Cayley-Hamilton: p_A(A) = 0 in ca_mat using Horner's method */
static int verify_cayley_hamilton(ca_ctx_t *ctx, const ca_poly_t *cp, const ca_mat_t *A) {
  ulong n = A->r;
  ulong nn = n * n;
  ca_t acc_buf[144], tmp_buf[144];
  ca_mat_t Acc, Tmp;
  init_mat(ctx, &Acc, acc_buf, n, n);
  init_mat(ctx, &Tmp, tmp_buf, n, n);

  /* Start with Acc = cp[n] * I */
  for (ulong i = 0ULL; i < n; i++) {
    if (ca_set(ctx, &Acc.entries[i * n + i], &cp->coeffs[n]) == 0ULL) return 0;
  }
  for (ulong k = n; k > 0ULL; k--) {
    if (ca_mat_mul(ctx, &Tmp, &Acc, A) == 0ULL) return 0;
    for (ulong i = 0ULL; i < n; i++) {
      if (ca_add(ctx, &Tmp.entries[i * n + i],
                 &Tmp.entries[i * n + i], &cp->coeffs[k - 1ULL]) == 0ULL) return 0;
    }
    if (ca_mat_set(ctx, &Acc, &Tmp) == 0ULL) return 0;
  }
  for (ulong i = 0ULL; i < nn; i++) {
    if (ca_check_is_zero(ctx, &Acc.entries[i]) != T_TRUE) return 0;
  }
  return 1;
}

static void add_edge(ca_ctx_t *ctx, ca_mat_t *A, ulong u, ulong v) {
  ulong n = A->r;
  ca_one(ctx, &A->entries[u * n + v]);
  ca_one(ctx, &A->entries[v * n + u]);
}

static int app5_spectral_graph(CaEnv *env) {
  /* 1. Petersen graph (10x10): {3^(1), 1^(5), (-2)^(4)} => E = 16 */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t a_buf[100];
    ca_mat_t A;
    init_mat(ctx, &A, a_buf, 10ULL, 10ULL);
    for (ulong i = 0ULL; i < 5ULL; i++) {
      add_edge(ctx, &A, i, (i + 1ULL) % 5ULL);
      add_edge(ctx, &A, 5ULL + i, 5ULL + ((i + 2ULL) % 5ULL));
      add_edge(ctx, &A, i, 5ULL + i);
    }
    ca_poly_t cp = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(ca_mat_charpoly(ctx, &cp, &A) == 1ULL);
    ASSERT_TRUE(cp.length == 11ULL);

    ca_t eigs[12];
    ulong cnt = 0ULL;
    for (ulong i = 0ULL; i < 12ULL; i++) ca_init(&eigs[i]);
    ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs, &cnt, &A) == 1ULL);
    ASSERT_TRUE(cnt == 3ULL);

    ulong m_sum = 0ULL;
    ca_t energy, ab, term, exp_e;
    ca_init(&energy); ca_init(&ab); ca_init(&term); ca_init(&exp_e);
    ca_zero(ctx, &energy);
    for (ulong i = 0ULL; i < cnt; i++) {
      ulong m = 0ULL;
      ASSERT_TRUE(root_multiplicity(ctx, &cp, &eigs[i], &m));
      m_sum += m;
      ASSERT_TRUE(ca_abs(ctx, &ab, &eigs[i]) == 1ULL);
      ASSERT_TRUE(ca_mul_si(ctx, &term, &ab, (slong)m) == 1ULL);
      ASSERT_TRUE(ca_add(ctx, &energy, &energy, &term) == 1ULL);
    }
    ASSERT_TRUE(m_sum == 10ULL);
    ASSERT_TRUE(ca_set_si(ctx, &exp_e, 16) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &energy, &exp_e) == T_TRUE);
    ASSERT_TRUE(verify_cayley_hamilton(ctx, &cp, &A));
  }

  /* 2. Cycle C_5 (5x5): {2^(1), ((-1+-sqrt(5))/2)^(2)} => E = 2 + 2*sqrt(5) */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t a_buf[25];
    ca_mat_t A;
    init_mat(ctx, &A, a_buf, 5ULL, 5ULL);
    for (ulong i = 0ULL; i < 5ULL; i++) add_edge(ctx, &A, i, (i + 1ULL) % 5ULL);

    ca_poly_t cp = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(ca_mat_charpoly(ctx, &cp, &A) == 1ULL);
    ASSERT_TRUE(cp.length == 6ULL);

    ca_t eigs[8];
    ulong cnt = 0ULL;
    for (ulong i = 0ULL; i < 8ULL; i++) ca_init(&eigs[i]);
    ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs, &cnt, &A) == 1ULL);
    ASSERT_TRUE(cnt == 3ULL);

    /* Exact squarefree multiplicity decomposition of cp(x) = (x - 2) * (x^2 + x - 1)^2 */
    fmpz_poly_t f = { NULL, 0ULL, 0ULL };
    f.coeffs = (u64 *)drv_alloc(env->pctx.arena, cp.length * sizeof(u64));
    f.alloc = cp.length;
    f.length = cp.length;
    for (ulong i = 0ULL; i < cp.length; i++) {
      BigRat cr;
      ASSERT_TRUE(ca_get_fmpq(ctx, &cr, &cp.coeffs[i]) == 1ULL && cr.den == BI_ONE);
      f.coeffs[i] = cr.num;
    }
    fmpz_poly_t df = { NULL, 0ULL, 0ULL }, g = { NULL, 0ULL, 0ULL };
    fmpz_poly_t w = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(fmpz_poly_derivative(&env->pctx, &df, &f) == 1ULL);
    ASSERT_TRUE(fmpz_poly_gcd(&env->pctx, &g, &f, &df) == 1ULL);
    ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &w, &f, &g) == 1ULL);

    ulong m_sum = 0ULL;
    ca_t energy, ab, term, diff, sq_val, c20;
    ca_init(&energy); ca_init(&ab); ca_init(&term);
    ca_init(&diff); ca_init(&sq_val); ca_init(&c20);
    ca_zero(ctx, &energy);

    for (ulong k = 1ULL; w.length > 1ULL; k++) {
      fmpz_poly_t yn = { NULL, 0ULL, 0ULL };
      fmpz_poly_t qk = { NULL, 0ULL, 0ULL };
      ASSERT_TRUE(fmpz_poly_gcd(&env->pctx, &yn, &w, &g) == 1ULL);
      ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &qk, &w, &yn) == 1ULL);
      if (qk.length > 1ULL) {
        ulong deg = qk.length - 1ULL;
        if (bi_cmp(&env->pool, qk.coeffs[deg], BI_ZERO) < 0) {
          for (ulong r = 0ULL; r <= deg; r++) {
            qk.coeffs[r] = bi_neg(&env->pool, qk.coeffs[r]);
          }
        }
        ASSERT_TRUE(bi_cmp(&env->pool, qk.coeffs[deg], BI_ONE) == 0);
        /* Lift roots of irreducible factor qk via its companion matrix (shared Vieta field!) */
        ca_t comp_buf[16];
        ca_mat_t Comp;
        init_mat(ctx, &Comp, comp_buf, deg, deg);
        for (ulong r = 1ULL; r < deg; r++) ca_one(ctx, &Comp.entries[r * deg + (r - 1ULL)]);
        for (ulong r = 0ULL; r < deg; r++) {
          ca_t neg_c;
          ca_init(&neg_c);
          ASSERT_TRUE(ca_set_fmpz(ctx, &neg_c, qk.coeffs[r]) == 1ULL);
          ASSERT_TRUE(ca_neg(ctx, &Comp.entries[r * deg + (deg - 1ULL)], &neg_c) == 1ULL);
        }
        ca_t fac_eigs[4];
        ulong fcnt = 0ULL;
        for (ulong j = 0ULL; j < deg; j++) ca_init(&fac_eigs[j]);
        ASSERT_TRUE(ca_mat_eigenvalues(ctx, fac_eigs, &fcnt, &Comp) == 1ULL && fcnt == deg);
        for (ulong j = 0ULL; j < fcnt; j++) {
          m_sum += k;
          int lsgn = 0;
          ASSERT_TRUE(ca_real_sign_cert(ctx, &fac_eigs[j], &lsgn));
          if (lsgn < 0) {
            ASSERT_TRUE(ca_neg(ctx, &ab, &fac_eigs[j]) == 1ULL);
          } else {
            ASSERT_TRUE(ca_set(ctx, &ab, &fac_eigs[j]) == 1ULL);
          }
          ASSERT_TRUE(ca_mul_si(ctx, &term, &ab, (slong)k) == 1ULL);
          ASSERT_TRUE(ca_add(ctx, &energy, &energy, &term) == 1ULL);
        }
      }
      w = yn;
      fmpz_poly_t gn = { NULL, 0ULL, 0ULL };
      ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &gn, &g, &yn) == 1ULL);
      g = gn;
    }
    ASSERT_TRUE(m_sum == 5ULL);
    /* Certify E(C_5) = 2 + 2*sqrt(5) via (E - 2)^2 == 20 and E - 2 > 0 */
    ASSERT_TRUE(ca_sub_si(ctx, &diff, &energy, 2) == 1ULL);
    int sgn_c5 = 0;
    ASSERT_TRUE(ca_real_sign_cert(ctx, &diff, &sgn_c5) && sgn_c5 == 1);
    ASSERT_TRUE(ca_sqr(ctx, &sq_val, &diff) == 1ULL && ca_set_si(ctx, &c20, 20) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &sq_val, &c20) == T_TRUE);
    ASSERT_TRUE(verify_cayley_hamilton(ctx, &cp, &A));
  }

  /* 3. Icosahedron graph (12x12): {5^(1), sqrt(5)^(3), (-1)^(5), (-sqrt(5))^(3)}
        => E = 10 + 6*sqrt(5), full 12x12 Cayley-Hamilton p_A(A) = 0 */
  ca_env_reset(env);
  {
    ca_ctx_t *ctx = &env->ctx;
    ca_t a_buf[144];
    ca_mat_t A;
    init_mat(ctx, &A, a_buf, 12ULL, 12ULL);
    for (ulong k = 0ULL; k < 5ULL; k++) {
      add_edge(ctx, &A, 0ULL, 1ULL + k);
      add_edge(ctx, &A, 1ULL + k, 1ULL + ((k + 1ULL) % 5ULL));
      add_edge(ctx, &A, 6ULL + k, 6ULL + ((k + 1ULL) % 5ULL));
      add_edge(ctx, &A, 1ULL + k, 6ULL + k);
      add_edge(ctx, &A, 1ULL + k, 6ULL + ((k + 4ULL) % 5ULL));
      add_edge(ctx, &A, 11ULL, 6ULL + k);
    }

    ca_poly_t cp = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(ca_mat_charpoly(ctx, &cp, &A) == 1ULL);
    ASSERT_TRUE(cp.length == 13ULL);

    ca_t eigs[16];
    ulong cnt = 0ULL;
    for (ulong i = 0ULL; i < 16ULL; i++) ca_init(&eigs[i]);
    ASSERT_TRUE(ca_mat_eigenvalues(ctx, eigs, &cnt, &A) == 1ULL);
    ASSERT_TRUE(cnt == 4ULL);

    /* Exact squarefree multiplicity decomposition of cp(x) = prod_k q_k(x)^k via fmpz_poly_gcd
       (cleanly separates multiplicity-1, multiplicity-3 over Q(sqrt(5)), and multiplicity-5 factors) */
    fmpz_poly_t f = { NULL, 0ULL, 0ULL };
    f.coeffs = (u64 *)drv_alloc(env->pctx.arena, cp.length * sizeof(u64));
    f.alloc = cp.length;
    f.length = cp.length;
    for (ulong i = 0ULL; i < cp.length; i++) {
      BigRat cr;
      ASSERT_TRUE(ca_get_fmpq(ctx, &cr, &cp.coeffs[i]) == 1ULL && cr.den == BI_ONE);
      f.coeffs[i] = cr.num;
    }
    fmpz_poly_t df = { NULL, 0ULL, 0ULL }, g = { NULL, 0ULL, 0ULL };
    fmpz_poly_t w = { NULL, 0ULL, 0ULL };
    ASSERT_TRUE(fmpz_poly_derivative(&env->pctx, &df, &f) == 1ULL);
    ASSERT_TRUE(fmpz_poly_gcd(&env->pctx, &g, &f, &df) == 1ULL);
    ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &w, &f, &g) == 1ULL);

    ulong m_sum = 0ULL;
    ulong distinct_cnt = 0ULL;
    ulong mults[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
    ca_t energy, ab, term, c5, s5, exp_e;
    ca_init(&energy); ca_init(&ab); ca_init(&term);
    ca_init(&c5); ca_init(&s5); ca_init(&exp_e);
    ca_zero(ctx, &energy);

    for (ulong k = 1ULL; w.length > 1ULL; k++) {
      fmpz_poly_t yn = { NULL, 0ULL, 0ULL };
      fmpz_poly_t qk = { NULL, 0ULL, 0ULL };
      ASSERT_TRUE(fmpz_poly_gcd(&env->pctx, &yn, &w, &g) == 1ULL);
      ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &qk, &w, &yn) == 1ULL);
      if (qk.length > 1ULL) {
        fmpq_poly_t qp;
        qp.coeffs = qk.coeffs;
        qp.den = BI_ONE;
        qp.length = qk.length;
        qp.alloc = qk.alloc;
        qqbar_t qrs[8];
        QqbarIsoInterval qivs[8];
        for (ulong j = 0ULL; j < qk.length - 1ULL; j++) qqbar_init(&qrs[j]);
        ulong nr = qqbar_roots_fmpq_poly_real_cert(&env->qctx, qrs, qivs, &qp);
        ASSERT_TRUE(nr == qk.length - 1ULL);
        for (ulong j = 0ULL; j < nr; j++) {
          ca_t lam;
          ca_init(&lam);
          ASSERT_TRUE(ca_set_qqbar(ctx, &lam, &qrs[j]) == 1ULL);
          ASSERT_TRUE(distinct_cnt < 4ULL);
          mults[distinct_cnt++] = k;
          m_sum += k;
          ASSERT_TRUE(ca_abs(ctx, &ab, &lam) == 1ULL);
          ASSERT_TRUE(ca_mul_si(ctx, &term, &ab, (slong)k) == 1ULL);
          ASSERT_TRUE(ca_add(ctx, &energy, &energy, &term) == 1ULL);
        }
      }
      w = yn;
      fmpz_poly_t gn = { NULL, 0ULL, 0ULL };
      ASSERT_TRUE(fmpz_poly_divexact(&env->pctx, &gn, &g, &yn) == 1ULL);
      g = gn;
    }
    ASSERT_TRUE(distinct_cnt == 4ULL && m_sum == 12ULL);
    /* Verify multiplicity multiset is {1, 3, 3, 5} */
    ulong c1 = 0ULL, c3 = 0ULL, c5m = 0ULL;
    for (ulong i = 0ULL; i < 4ULL; i++) {
      if (mults[i] == 1ULL) c1++;
      else if (mults[i] == 3ULL) c3++;
      else if (mults[i] == 5ULL) c5m++;
    }
    ASSERT_TRUE(c1 == 1ULL && c3 == 2ULL && c5m == 1ULL);

    ASSERT_TRUE(ca_set_si(ctx, &c5, 5) == 1ULL && ca_sqrt(ctx, &s5, &c5) == 1ULL);
    ASSERT_TRUE(ca_mul_si(ctx, &exp_e, &s5, 6) == 1ULL && ca_add_si(ctx, &exp_e, &exp_e, 10) == 1ULL);
    ASSERT_TRUE(ca_check_equal(ctx, &energy, &exp_e) == T_TRUE);
    ASSERT_TRUE(verify_cayley_hamilton(ctx, &cp, &A));
  }
  return 0;
}

int main(void) {
  static CaEnv env;
  double t0, dt, total = 0.0;
  setvbuf(stdout, NULL, _IONBF, 0);

  t0 = now_ms();
  if (app1_quantum(&env) != 0) return 1;
  dt = now_ms() - t0;
  total += dt;
  printf("APP 1_quantum_toffoli_sicpovm_chsh %.3f\n", dt);

  t0 = now_ms();
  if (app2_geometry(&env) != 0) return 1;
  dt = now_ms() - t0;
  total += dt;
  printf("APP 2_exact_compgeom_predicates %.3f\n", dt);

  t0 = now_ms();
  if (app3_clustered_roots(&env) != 0) return 1;
  dt = now_ms() - t0;
  total += dt;
  printf("APP 3_mignotte_wilkinson_roots %.3f\n", dt);

  t0 = now_ms();
  if (app4_gauss_ramanujan_wester(&env) != 0) return 1;
  dt = now_ms() - t0;
  total += dt;
  printf("APP 4_gauss17_ramanujan_wester %.3f\n", dt);

  t0 = now_ms();
  if (app5_spectral_graph(&env) != 0) return 1;
  dt = now_ms() - t0;
  total += dt;
  printf("APP 5_spectral_graph_cayley_ham %.3f\n", dt);

  printf("APP TOTAL %.3f\n", total);
  printf("ALL 5 CAS REAL-WORLD APPLICATIONS PASSED!\n");
  return 0;
}
"""

EMIT_LEAN_TMPL = r"""import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Flint.Src.CalciumModule

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Flint.Src.CalciumModule

def main (args : List String) : IO Unit := do
  let [outPath, mode] := args
    | throw (IO.userError "usage: emit_cas_apps_x64.lean <out.s> <inline|no-inline>")
  let fns :=
    if mode == "no-inline" then flintCalciumModule.fns
    else (flintCalciumModule.optInlinePolicy InlinePolicy.generic).fns
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns x86_64/Calcium: {e}")
  let asm := Driver.emitAsm (fun c => toATTAligned c ++ "\n") fns dirs
  IO.FS.writeFile outPath asm
  IO.println s!"emitted x86_64/Calcium ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"
"""

FLINT_UNITS = [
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
]


def write_headers(td: Path) -> None:
    headers = [
        ("c0_std_bignum.h", BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
        ("flint_types.h", FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
        ("flint_poly_types.h", FLINT_SRC / "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
        ("flint_arb_types.h", FLINT_SRC / "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
        ("flint_qqbar_types.h", FLINT_SRC / "QqbarHeader.lean",
         'c0_header! "flint_qqbar_types.h" '),
        ("flint_ca_types.h", FLINT_SRC / "CaHeader.lean", 'c0_header! "flint_ca_types.h" '),
    ]
    for hname, path, marker in headers:
        (td / hname).write_text(extract_c0_str(path, marker), encoding="utf-8")


def write_bignum_c(td: Path) -> Path:
    bn_c = td / "bignum.c"
    bn_c.write_text(
        '#include "c0.h"\n#include "c0_std_bignum.h"\n'
        + extract_bn_prims(LCNF_BN) + "\n"
        + extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biLimbOps ") + "\n"
        + extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n"
        + extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n",
        encoding="utf-8",
    )
    return bn_c


def build_gcc_binary(td: Path, sanitize: bool) -> tuple[Path, Path]:
    write_headers(td)
    bn_c = write_bignum_c(td)
    hf = td / "harness.c"
    hf.write_text(HARNESS_C, encoding="utf-8")

    opt = "-O2" if sanitize else "-O3"
    san_flags = (
        ["-fsanitize=undefined,address,signed-integer-overflow,shift",
         "-fno-sanitize-recover=all"]
        if sanitize
        else ["-fno-pie"]
    )
    strict_flags = [
        "-std=c11", opt, *san_flags,
        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
        f"-I{C0_H}", f"-I{td}",
    ]
    objs: list[str] = []
    for unit, marker in FLINT_UNITS:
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
        ["gcc", "-std=c11", opt, *san_flags, f"-I{C0_H}", f"-I{td}",
         "-c", str(bn_c), "-o", str(bn_obj)],
        check=True,
    )
    objs.append(str(bn_obj))

    h_obj = td / "harness.o"
    subprocess.run(["gcc", *strict_flags, "-c", str(hf), "-o", str(h_obj)], check=True)
    objs.append(str(h_obj))

    exe = td / ("cas_apps_san" if sanitize else "cas_apps_gcc_o3")
    link_flags = [*san_flags] if sanitize else ["-no-pie"]
    subprocess.run(["gcc", *link_flags, *objs, "-lm", "-o", str(exe)], check=True)
    return exe, h_obj


def build_leanqbe_binary(td: Path, harness_obj: Path, no_inline: bool) -> tuple[Path, float, int]:
    emit_lean = td / "emit_cas_apps_x64.lean"
    emit_lean.write_text(EMIT_LEAN_TMPL, encoding="utf-8")
    asm_path = td / "calcium_qbe.s"
    mode = "no-inline" if no_inline else "inline"

    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--run", str(emit_lean), str(asm_path), mode],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    emit_ms = (time.monotonic() - t0) * 1000.0
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise RuntimeError(f"LeanQbe x86-64 emission failed (rc={res.returncode})")
    if res.stdout.strip():
        print(f"[LeanQbe emit] {res.stdout.strip()}")

    asm_bytes = asm_path.stat().st_size
    qbe_obj = td / "calcium_qbe.o"
    subprocess.run(["gcc", "-c", str(asm_path), "-o", str(qbe_obj)], check=True)
    exe = td / "cas_apps_leanqbe_x64"
    subprocess.run(["gcc", "-no-pie", str(qbe_obj), str(harness_obj), "-lm", "-o", str(exe)],
                   check=True)
    return exe, emit_ms, asm_bytes


def run_suite(label: str, exe: Path, runs: int) -> list[tuple[str, float]]:
    samples: list[list[tuple[str, float]]] = []
    for _ in range(runs):
        res = subprocess.run([str(exe)], capture_output=True, text=True)
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            sys.stderr.write(res.stderr)
            raise RuntimeError(f"{label} failed with rc={res.returncode}")
        if "ALL 5 CAS REAL-WORLD APPLICATIONS PASSED!" not in res.stdout:
            raise AssertionError(f"{label}: missing PASS sentinel!\n{res.stdout}")
        rows: list[tuple[str, float]] = []
        for line in res.stdout.splitlines():
            m = re.match(r"^APP\s+(\S+)\s+([0-9.]+)$", line)
            if m:
                rows.append((m.group(1), float(m.group(2))))
        if len(rows) != 6:
            raise RuntimeError(f"{label}: expected 6 APP rows, got {len(rows)}\n{res.stdout}")
        samples.append(rows)
    names = [nm for nm, _ in samples[0]]
    return [(nm, statistics.median(r[i][1] for r in samples)) for i, nm in enumerate(names)]


def main() -> int:
    ap = argparse.ArgumentParser(description="5 Flagship CAS Real-World Applications Suite.")
    ap.add_argument("--gcc-only", action="store_true",
                    help="Run strict C11 UBSan+ASan+LSan verification only")
    ap.add_argument("--runs", type=int, default=3,
                    help="Number of timed runs in benchmark mode (median reported)")
    ap.add_argument("--no-inline", action="store_true", help="Skip InlinePolicy.generic")
    args = ap.parse_args()

    if args.runs < 1:
        raise ValueError("--runs must be >= 1")

    with tempfile.TemporaryDirectory(prefix="flint_cas_apps_") as tmp:
        td = Path(tmp)
        if args.gcc_only:
            san_exe, _ = build_gcc_binary(td, sanitize=True)
            rows = run_suite("gcc -O2 UBSan+ASan+LSan", san_exe, 1)
            print("=== 5 Flagship CAS Applications (GCC -O2 + UBSan + ASan + LSan) ===")
            for nm, ms in rows:
                print(f"  {nm:<34s}: {ms:10.3f} ms")
            print("ALL 5 CAS REAL-WORLD APPLICATIONS PASSED (UBSan+ASan+LSan CLEAN)!")
            return 0

        gcc_exe, h_obj = build_gcc_binary(td, sanitize=False)
        qbe_exe, emit_ms, asm_bytes = build_leanqbe_binary(td, h_obj, args.no_inline)
        gcc_rows = run_suite("gcc -O3", gcc_exe, args.runs)
        qbe_rows = run_suite("LeanQbe x86-64", qbe_exe, args.runs)

    print(
        f"\n=== 5 Flagship CAS Applications: LeanQbe x86-64 vs GCC -O3 "
        f"(median of {args.runs} run(s), asm={asm_bytes:,} B, emit={emit_ms:.0f} ms) ==="
    )
    print(f"  {'Application':<34s} | {'GCC -O3 (ms)':>12s} | {'LeanQbe (ms)':>12s} | {'Ratio':>8s}")
    print(f"  {'-' * 34}-+-{'-' * 12}-+-{'-' * 12}-+-{'-' * 8}")
    for (nm, g_ms), (_, q_ms) in zip(gcc_rows, qbe_rows):
        ratio = (q_ms / g_ms) if g_ms > 0.0 else 0.0
        print(f"  {nm:<34s} | {g_ms:12.2f} | {q_ms:12.2f} | {ratio:7.2f}x")
    print("\nBOTH GCC -O3 AND LEANQBE X86-64 PASSED ALL 5 CAS REAL-WORLD APPLICATIONS!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
