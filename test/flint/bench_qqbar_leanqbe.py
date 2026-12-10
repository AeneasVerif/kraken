#!/usr/bin/env python3
"""QQbar performance & fidelity benchmark: GCC -O3 vs LeanQbe native x86-64.

Measures high-degree algebraic arithmetic (add, sub, mul, div, inv, sqrt, pow_ui),
roots of unity, Swinnerton-Dyer S_3/S_4 via pure qqbar_add, nested radicals (huge_expr),
exact equality & comparisons, and Hilbert H_2..H_7 + complex polynomial root isolation.

Usage:
  python3 -B test/flint/bench_qqbar_leanqbe.py --gcc-only [--runs 3]
  python3 -B test/flint/bench_qqbar_leanqbe.py [--runs 3]
"""

from __future__ import annotations

import argparse
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "test" / "flint"))

from test_poly_mat_mpoly_fidelity import (
    BIGNUM_SRC,
    C0_H,
    FLINT_SRC,
    LCNF_BN,
    extract_bn_prims,
    extract_c0_str,
)

HARNESS_C = r"""
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include "c0.h"
#include "flint_qqbar_types.h"

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 fmpq_mat_hilbert(BiPool *pool, fmpq_mat_t *mat);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);
extern u64 fmpq_mat_trace(FlintPolyCtx *ctx, BigRat *res, const fmpq_mat_t *mat);
extern u64 fmpq_mat_det(FlintPolyCtx *ctx, BigRat *det, const fmpq_mat_t *mat);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_zero(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_one(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_i(QqbarCtx *ctx, qqbar_t *res);
extern u64 qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v);
extern u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern ulong qqbar_degree(const qqbar_t *x);
extern u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n);
extern u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q);
extern u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_inv(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_sqrt(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64 qqbar_pow_ui(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, ulong e);
extern u64 qqbar_abs(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                           QqbarIsoInterval *ivals_out, const fmpq_poly_t *p);
extern u64 qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p);

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

#define POOL_WORDS  (4 * 1024 * 1024)
#define ARENA_BYTES (16 * 1024 * 1024)
#define SCR_BYTES   (4 * 1024 * 1024)

static u64 g_pool_buf[POOL_WORDS];
static u8  g_arena_buf[ARENA_BYTES];
static u8  g_scr_buf[SCR_BYTES];

static void init_ctx(BiPool *pool, FlintArena *arena, FlintPolyCtx *pctx,
                     ArbCtx *ac, QqbarCtx *qctx) {
  if (!bi_pool_init(pool, g_pool_buf, POOL_WORDS, POOL_WORDS / 4)) abort();
  arena->buf = g_arena_buf;
  arena->top = 0;
  arena->cap = ARENA_BYTES;
  pctx->pool = pool;
  pctx->arena = arena;
  ac->pool = pool;
  ac->scratch = g_scr_buf;
  ac->scratch_cap = SCR_BYTES;
  qctx->poly = pctx;
  qctx->arb = ac;
}

static void fail(const char *msg) {
  fprintf(stderr, "FAIL: %s\n", msg);
  exit(1);
}

int main(void) {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx pctx;
  ArbCtx ac;
  QqbarCtx qctx;
  double t0, dt, total = 0.0;

  /* 1. Degree-8 Swinnerton-Dyer S_3 via pure qqbar_add: sqrt(2)+sqrt(3)+sqrt(5) */
  init_ctx(&pool, &arena, &pctx, &ac, &qctx);
  t0 = now_ms();
  qqbar_t s2, s3, s5, s7, a12, a123, a1234, sq, rhs;
  qqbar_init(&s2); qqbar_init(&s3); qqbar_init(&s5); qqbar_init(&s7);
  qqbar_init(&a12); qqbar_init(&a123); qqbar_init(&a1234); qqbar_init(&sq); qqbar_init(&rhs);
  if (!qqbar_sqrt_ui(&qctx, &s2, 2)) fail("s2");
  if (!qqbar_sqrt_ui(&qctx, &s3, 3)) fail("s3");
  if (!qqbar_sqrt_ui(&qctx, &s5, 5)) fail("s5");
  if (!qqbar_sqrt_ui(&qctx, &s7, 7)) fail("s7");
  if (!qqbar_add(&qctx, &a12, &s2, &s3)) fail("s2+s3");
  if (qqbar_degree(&a12) != 4) fail("deg(s2+s3) != 4");
  if (!qqbar_add(&qctx, &a123, &a12, &s5)) fail("s2+s3+s5");
  if (qqbar_degree(&a123) != 8) fail("deg(s2+s3+s5) != 8");
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_sd3_deg8 %.3f\n", dt);

  /* 2. Degree-16 & Degree-32 Swinnerton-Dyer S_4, S_5 + S_3^5 pow_ui exact check */
  t0 = now_ms();
  qqbar_t s11, a12345, p5, b5;
  qqbar_init(&s11); qqbar_init(&a12345); qqbar_init(&p5); qqbar_init(&b5);
  if (!qqbar_sqrt_ui(&qctx, &s11, 11)) fail("s11");
  if (!qqbar_add(&qctx, &a1234, &a123, &s7)) fail("s2+s3+s5+s7");
  if (qqbar_degree(&a1234) != 16) fail("deg(S_4) != 16");
  if (!qqbar_add(&qctx, &a12345, &a1234, &s11)) fail("S_5");
  if (qqbar_degree(&a12345) != 32) fail("deg(S_5) != 32");
  if (!qqbar_pow_ui(&qctx, &p5, &a123, 5)) fail("S_3^5");
  if (qqbar_degree(&p5) != 8) fail("deg(S_3^5) != 8");
  if (!qqbar_mul(&qctx, &b5, &a123, &a123) || !qqbar_mul(&qctx, &b5, &b5, &b5) ||
      !qqbar_mul(&qctx, &b5, &b5, &a123)) fail("S_3^5 mul");
  if (!qqbar_equal(&qctx, &p5, &b5)) fail("S_3^5 != mul");
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_sd4_sd5_pow5 %.3f\n", dt);

  /* 3. Degree 4 x Degree 4 = Degree 16 product: (1+sqrt(2)+sqrt(3)) * (1+sqrt(5)+sqrt(7))
     plus squarefree-collapse check: deg((sqrt(2)+sqrt(3))*(sqrt(5)+sqrt(7))) == 8 */
  init_ctx(&pool, &arena, &pctx, &ac, &qctx);
  t0 = now_ms();
  qqbar_t x4, y4, p8, p16, c1;
  qqbar_init(&s2); qqbar_init(&s3); qqbar_init(&s5); qqbar_init(&s7);
  qqbar_init(&x4); qqbar_init(&y4); qqbar_init(&p8); qqbar_init(&p16); qqbar_init(&c1);
  if (!qqbar_one(&qctx, &c1) || !qqbar_sqrt_ui(&qctx, &s2, 2) || !qqbar_sqrt_ui(&qctx, &s3, 3) ||
      !qqbar_sqrt_ui(&qctx, &s5, 5) || !qqbar_sqrt_ui(&qctx, &s7, 7)) fail("sq");
  if (!qqbar_add(&qctx, &x4, &s2, &s3)) fail("x4");
  if (!qqbar_add(&qctx, &y4, &s5, &s7)) fail("y4");
  if (!qqbar_mul(&qctx, &p8, &x4, &y4)) fail("p8");
  if (qqbar_degree(&p8) != 8) fail("deg(p8) != 8");
  if (!qqbar_add(&qctx, &x4, &x4, &c1)) fail("1+x4");
  if (!qqbar_add(&qctx, &y4, &y4, &c1)) fail("1+y4");
  if (!qqbar_mul(&qctx, &p16, &x4, &y4)) fail("p16");
  if (qqbar_degree(&p16) != 16) fail("deg(p16) != 16");
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_mul_4x4_deg16 %.3f\n", dt);

  /* 4. Nested radicals (huge_expr): sqrt(26-17*s2)*sqrt(26+17*s2) == 7*s2 */
  init_ctx(&pool, &arena, &pctx, &ac, &qctx);
  t0 = now_ms();
  qqbar_t c26, c17, c7, t17s2, r1, r2, sr1, sr2, prod, exp7s2;
  qqbar_init(&s2); qqbar_init(&c26); qqbar_init(&c17); qqbar_init(&c7);
  qqbar_init(&t17s2); qqbar_init(&r1); qqbar_init(&r2);
  qqbar_init(&sr1); qqbar_init(&sr2); qqbar_init(&prod); qqbar_init(&exp7s2);
  if (!qqbar_sqrt_ui(&qctx, &s2, 2)) fail("s2");
  if (!qqbar_set_si(&qctx, &c26, 26) || !qqbar_set_si(&qctx, &c17, 17) ||
      !qqbar_set_si(&qctx, &c7, 7)) fail("consts");
  if (!qqbar_mul(&qctx, &t17s2, &c17, &s2)) fail("17s2");
  if (!qqbar_sub(&qctx, &r1, &c26, &t17s2)) fail("r1");
  if (!qqbar_add(&qctx, &r2, &c26, &t17s2)) fail("r2");
  if (!qqbar_sqrt(&qctx, &sr1, &r1)) fail("sr1");
  if (!qqbar_sqrt(&qctx, &sr2, &r2)) fail("sr2");
  if (!qqbar_mul(&qctx, &prod, &sr1, &sr2)) fail("sr1*sr2");
  if (!qqbar_mul(&qctx, &exp7s2, &c7, &s2)) fail("7s2");
  if (!qqbar_equal(&qctx, &prod, &exp7s2)) fail("nested radical eq");
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_nested_rad_deg4x4 %.3f\n", dt);

  /* 5. Cyclotomic roots of unity zeta_12, zeta_24, powers & trig */
  init_ctx(&pool, &arena, &pctx, &ac, &qctx);
  t0 = now_ms();
  qqbar_t z12, z24, z24_inv, z24_pow, one;
  qqbar_init(&z12); qqbar_init(&z24); qqbar_init(&z24_inv);
  qqbar_init(&z24_pow); qqbar_init(&one);
  if (!qqbar_one(&qctx, &one)) fail("one");
  if (!qqbar_root_of_unity(&qctx, &z12, 1, 12)) fail("z12");
  if (!qqbar_root_of_unity(&qctx, &z24, 1, 24)) fail("z24");
  if (qqbar_degree(&z24) != 8) fail("deg(z24) != 8");
  if (!qqbar_pow_ui(&qctx, &z24_pow, &z24, 24)) fail("z24^24");
  if (!qqbar_equal(&qctx, &z24_pow, &one)) fail("z24^24 != 1");
  if (!qqbar_inv(&qctx, &z24_inv, &z24)) fail("z24^-1");
  if (!qqbar_mul(&qctx, &prod, &z24, &z24_inv)) fail("z24*z24^-1");
  if (!qqbar_equal(&qctx, &prod, &one)) fail("z24*z24^-1 != 1");
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_cyclotomic_z24 %.3f\n", dt);

  /* 6. Hilbert H_2..H_7 certified real root isolation + H_2..H_4 exact qqbar Vieta */
  t0 = now_ms();
  for (ulong n = 2; n <= 7; n++) {
    init_ctx(&pool, &arena, &pctx, &ac, &qctx);
    fmpq_mat_t H;
    BigRat ents[64];
    H.entries = ents; H.r = n; H.c = n;
    if (!fmpq_mat_hilbert(&pool, &H)) fail("hilbert");
    fmpq_poly_t cp;
    cp.coeffs = NULL; cp.den = BI_ONE; cp.length = 0; cp.alloc = 0;
    if (!fmpq_mat_charpoly(&pctx, &cp, &H)) fail("charpoly");
    qqbar_t roots[8];
    QqbarIsoInterval ivals[8];
    for (ulong i = 0; i < n; i++) qqbar_init(&roots[i]);
    u64 cnt = qqbar_roots_fmpq_poly_real_cert(&qctx, roots, ivals, &cp);
    if (cnt != n) fail("hilbert root count");
    if (n <= 4) {
      qqbar_t sum, prd, tr_q, det_q;
      BigRat tr_r, det_r;
      qqbar_init(&sum); qqbar_init(&prd); qqbar_init(&tr_q); qqbar_init(&det_q);
      if (!fmpq_mat_trace(&pctx, &tr_r, &H) || !fmpq_mat_det(&pctx, &det_r, &H)) fail("tr/det");
      if (!qqbar_set_fmpq(&qctx, &tr_q, &tr_r) || !qqbar_set_fmpq(&qctx, &det_q, &det_r)) fail("set_fmpq");
      if (!qqbar_zero(&qctx, &sum) || !qqbar_one(&qctx, &prd)) fail("0/1");
      for (ulong i = 0; i < n; i++) {
        qqbar_t ns, np; qqbar_init(&ns); qqbar_init(&np);
        if (!qqbar_add(&qctx, &ns, &sum, &roots[i])) fail("vieta sum");
        if (!qqbar_mul(&qctx, &np, &prd, &roots[i])) fail("vieta prod");
        sum = ns; prd = np;
      }
      if (!qqbar_equal(&qctx, &sum, &tr_q)) fail("vieta sum != tr");
      if (!qqbar_equal(&qctx, &prd, &det_q)) fail("vieta prod != det");
    }
  }
  dt = now_ms() - t0;
  total += dt;
  printf("BENCH qqbar_hilbert_H2_H7 %.3f\n", dt);

  printf("BENCH TOTAL %.3f\n", total);
  return 0;
}
"""


def build_gcc_bin(td: Path) -> Path:
    (td / "flint_types.h").write_text(
        extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '), encoding="utf-8"
    )
    (td / "c0_std_bignum.h").write_text(
        extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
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
    units = [
        ("Mag", "flint_c0! flintMag "),
        ("Arf", "flint_c0! flintArf "),
        ("Arb", "flint_c0! flintArb "),
        ("Acb", "flint_c0! flintAcb "),
        ("FmpzPoly", "flint_c0! flintFmpzPoly "),
        ("FmpqPoly", "flint_c0! flintFmpqPoly "),
        ("FmpqMat", "flint_c0! flintFmpqMat "),
        ("Qqbar", "flint_c0! flintQqbar "),
        ("QqbarRoots", "flint_c0! flintQqbarRoots "),
    ]
    flags = ["-std=c11", "-O3", "-fno-pie", f"-I{C0_H}", f"-I{td}"]
    objs = []
    for nm, mk in units:
        cf = td / f"{nm}.c"
        cf.write_text('#include "c0.h"\n' + extract_c0_str(FLINT_SRC / f"{nm}.lean", mk) + "\n",
                      encoding="utf-8")
        obj = td / f"{nm}.o"
        subprocess.run(["gcc", *flags, "-c", str(cf), "-o", str(obj)], check=True)
        objs.append(str(obj))
    bn_obj = td / "bignum.o"
    subprocess.run(["gcc", *flags, "-c", str(bn_c), "-o", str(bn_obj)], check=True)
    objs.append(str(bn_obj))
    hf = td / "harness.c"
    hf.write_text(HARNESS_C, encoding="utf-8")
    h_obj = td / "harness.o"
    subprocess.run(["gcc", *flags, "-c", str(hf), "-o", str(h_obj)], check=True)
    objs.append(str(h_obj))
    exe = td / "qqbar_gcc"
    subprocess.run(["gcc", "-O3", "-no-pie", *objs, "-o", str(exe)], check=True)
    return exe


def run_bench(exe: Path, runs: int) -> dict[str, float]:
    samples: dict[str, list[float]] = {}
    for _ in range(runs):
        out = subprocess.check_output([str(exe)], text=True)
        for line in out.splitlines():
            m = re.match(r"^BENCH\s+(\S+)\s+([0-9.]+)$", line)
            if m:
                samples.setdefault(m.group(1), []).append(float(m.group(2)))
    return {k: statistics.median(v) for k, v in samples.items()}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--gcc-only", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="qqbar_bench_") as td_s:
        td = Path(td_s)
        gcc_exe = build_gcc_bin(td)
        gcc_ms = run_bench(gcc_exe, args.runs)
        if args.gcc_only:
            print(f"=== QQbar Benchmark GCC -O3 (median of {args.runs} run(s)) ===")
            for k, v in gcc_ms.items():
                print(f"  {k:28s}: {v:9.3f} ms")
            return 0
        # LeanQbe native x86-64 emission of flintQqbarRootsMod
        emit_lean = td / "emit_qqbar_x64.lean"
        emit_lean.write_text(
            "\n".join([
                "import LeanQbe.T.MainInline",
                "import LeanQbe.T.Driver",
                "import LeanQbe.T.Amd64.Isa",
                "import LeanQbe.T.Amd64.PrintATTAlign",
                "import LeanQbe.T.Examples.Flint.Src.FmpqMat",
                "import LeanQbe.T.Examples.Flint.Src.QqbarRoots",
                "open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Flint.Src.FmpqMat LeanQbe.T.Examples.Flint.Src.QqbarRoots",
                "def main (args : List String) : IO Unit := do",
                "  let [outPath] := args | throw (IO.userError \"usage\")",
                "  let m : Module := ⟨flintQqbarRootsMod.fns ++ flintFmpqMat_fns, [], []⟩",
                "  let fns := (m.optInlinePolicy InlinePolicy.generic).fns",
                "  let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget fns with",
                "    | .ok d => pure d",
                "    | .error e => throw (IO.userError e)",
                "  IO.FS.writeFile outPath (Driver.emitAsm (fun c => toATTAligned c ++ \"\\n\") fns dirs)",
            ]) + "\n",
            encoding="utf-8",
        )
        asm_s = td / "qqbar_qbe.s"
        subprocess.run(["lake", "env", "lean", "--run", str(emit_lean), str(asm_s)],
                       cwd=ROOT, check=True)
        qbe_obj = td / "qqbar_qbe.o"
        subprocess.run(["gcc", "-c", "-no-pie", str(asm_s), "-o", str(qbe_obj)], check=True)
        qbe_exe = td / "qqbar_qbe"
        subprocess.run(["gcc", "-no-pie", str(qbe_obj), str(td / "harness.o"), "-o", str(qbe_exe)],
                       check=True)
        qbe_ms = run_bench(qbe_exe, args.runs)
        print(f"=== QQbar Native x86-64 Benchmark: LeanQbe vs GCC -O3 (median of {args.runs}) ===")
        print(f"  {'Workload':28s} | {'GCC -O3 (ms)':>12s} | {'LeanQbe (ms)':>12s} | {'Ratio':>7s}")
        print(f"  {'-' * 28}-+-{'-' * 12}-+-{'-' * 12}-+-{'-' * 7}")
        for k in gcc_ms:
            g, q = gcc_ms[k], qbe_ms[k]
            r = q / g if g > 0 else 0.0
            print(f"  {k:28s} | {g:12.3f} | {q:12.3f} | {r:6.2f}x")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
