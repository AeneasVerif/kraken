#!/usr/bin/env python3
"""Strict C11 GCC UBSan+ASan+LSan fidelity test for verified Flint/Src/CaCert.lean."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "test" / "flint"))


HARNESS_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "c0.h"
#include "flint_types.h"
#ifndef BI_ZERO
#include "c0_std_bignum.h"
#endif

extern u64 flint_ca_cert_exec(u8 *in_ptr, u64 in_len, u8 *aux_ptr, u64 aux_len,
                              u8 *out_ptr, u64 out_len);

static size_t push_bi_u64(u64 *buf, size_t pos, int neg, const u64 *limbs, size_t k) {
  buf[pos++] = ((u64)k << 1ULL) | (u64)(neg ? 1 : 0);
  for (size_t i = 0; i < k; i++) buf[pos++] = limbs[i];
  return pos;
}

static size_t push_bi_i64(u64 *buf, size_t pos, int64_t v) {
  if (v == 0) return push_bi_u64(buf, pos, 0, NULL, 0);
  u64 mag = (v < 0) ? (u64)(-(v + 1)) + 1ULL : (u64)v;
  return push_bi_u64(buf, pos, v < 0 ? 1 : 0, &mag, 1);
}

static u64 run_cert(const u64 *in_w, size_t n_in) {
  static u64 out_w[131072];
  u64 aux_w[4] = {0, 0, 0, 0};
  memset(out_w, 0, sizeof(out_w));
  return flint_ca_cert_exec((u8 *)in_w, (u64)(n_in * 8), (u8 *)aux_w, 32ULL,
                            (u8 *)out_w, (u64)sizeof(out_w));
}

int main(void) {
  u64 buf[4096];
  size_t p;

  /* 1. Binet F_50 = 12586269025, F_100 = 354224848179261915075 (2 limbs!) */
  p = 0; buf[p++] = 0ULL; buf[p++] = 50ULL;
  p = push_bi_i64(buf, p, 12586269025LL);
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL binet F_50\n"); return 1; }

  /* F_100 = 19 * 2^64 + 3736710778780434371 */
  u64 f100[2] = {3736710778780434371ULL, 19ULL};
  p = 0; buf[p++] = 0ULL; buf[p++] = 100ULL;
  p = push_bi_u64(buf, p, 0, f100, 2);
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL binet F_100\n"); return 1; }

  /* Negative tamper test: F_100 + 1 must fail */
  u64 f100_bad[2] = {3736710778780434372ULL, 19ULL};
  p = 0; buf[p++] = 0ULL; buf[p++] = 100ULL;
  p = push_bi_u64(buf, p, 0, f100_bad, 2);
  if (run_cert(buf, p) != 0ULL) { fprintf(stderr, "FAIL binet tamper\n"); return 1; }

  /* 2. Machin-like pi formulas: Machin, Euler, Stormer, Takano */
  /* Machin: 4 atan(1/5) - atan(1/239) = pi/4 */
  p = 0; buf[p++] = 1ULL; buf[p++] = 2ULL;
  buf[p++] = (u64)(i64)4; buf[p++] = 1ULL; buf[p++] = 5ULL;
  buf[p++] = (u64)(i64)(-1); buf[p++] = 1ULL; buf[p++] = 239ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL machin\n"); return 1; }

  /* Euler: atan(1/2) + atan(1/3) = pi/4 */
  p = 0; buf[p++] = 1ULL; buf[p++] = 2ULL;
  buf[p++] = 1ULL; buf[p++] = 1ULL; buf[p++] = 2ULL;
  buf[p++] = 1ULL; buf[p++] = 1ULL; buf[p++] = 3ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL euler\n"); return 1; }

  /* Stormer: 6 atan(1/8) + 2 atan(1/57) + atan(1/239) = pi/4 */
  p = 0; buf[p++] = 1ULL; buf[p++] = 3ULL;
  buf[p++] = 6ULL; buf[p++] = 1ULL; buf[p++] = 8ULL;
  buf[p++] = 2ULL; buf[p++] = 1ULL; buf[p++] = 57ULL;
  buf[p++] = 1ULL; buf[p++] = 1ULL; buf[p++] = 239ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL stormer\n"); return 1; }

  /* Takano: 12 atan(1/49) + 32 atan(1/57) - 5 atan(1/239) + 12 atan(1/110443) = pi/4 */
  p = 0; buf[p++] = 1ULL; buf[p++] = 4ULL;
  buf[p++] = 12ULL; buf[p++] = 1ULL; buf[p++] = 49ULL;
  buf[p++] = 32ULL; buf[p++] = 1ULL; buf[p++] = 57ULL;
  buf[p++] = (u64)(i64)(-5); buf[p++] = 1ULL; buf[p++] = 239ULL;
  buf[p++] = 12ULL; buf[p++] = 1ULL; buf[p++] = 110443ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL takano\n"); return 1; }

  /* Tamper Takano -> must reject */
  buf[2] = 11ULL;
  if (run_cert(buf, p) != 0ULL) { fprintf(stderr, "FAIL takano tamper\n"); return 1; }

  /* 3. Machin-like log(2) formulas */
  /* log(2) = 2 atanh(1/3) */
  p = 0; buf[p++] = 2ULL; buf[p++] = 1ULL;
  buf[p++] = 2ULL; buf[p++] = 1ULL; buf[p++] = 3ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL log2 simple\n"); return 1; }

  /* log(2) = 18 atanh(1/26) - 2 atanh(1/4801) + 8 atanh(1/8749) */
  p = 0; buf[p++] = 2ULL; buf[p++] = 3ULL;
  buf[p++] = 18ULL; buf[p++] = 1ULL; buf[p++] = 26ULL;
  buf[p++] = (u64)(i64)(-2); buf[p++] = 1ULL; buf[p++] = 4801ULL;
  buf[p++] = 8ULL; buf[p++] = 1ULL; buf[p++] = 8749ULL;
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL log2 3-term\n"); return 1; }

  /* 4. Hilbert H_3 IVT sign-change cert:
     charpoly(H_3) = x^3 - (23/15) x^2 + (127/720) x - 1/2160
     cleared (x 2160): 2160 x^3 - 3312 x^2 + 381 x - 1
     roots approx: 0.002687, 0.122327, 1.408319 */
  p = 0; buf[p++] = 3ULL; buf[p++] = 3ULL;
  p = push_bi_i64(buf, p, -1);
  p = push_bi_i64(buf, p, 381);
  p = push_bi_i64(buf, p, -3312);
  p = push_bi_i64(buf, p, 2160);
  /* (0, 1/100), (1/10, 1/5), (1, 2) */
  p = push_bi_i64(buf, p, 0); p = push_bi_i64(buf, p, 1);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 100);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 10);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 5);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 1);
  p = push_bi_i64(buf, p, 2); p = push_bi_i64(buf, p, 1);
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL hilbert H_3 IVT\n"); return 1; }

  /* 5. Poly divisibility: Phi_6(x) = x^2 - x + 1 divides x^6 - 1
     (x^2 - x + 1) * (x^4 + x^3 - x - 1) = x^6 - 1 */
  p = 0; buf[p++] = 4ULL; buf[p++] = 3ULL; buf[p++] = 5ULL;
  /* B = [1, -1, 1] */
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, -1); p = push_bi_i64(buf, p, 1);
  /* Q = [-1, -1, 0, 1, 1] */
  p = push_bi_i64(buf, p, -1); p = push_bi_i64(buf, p, -1); p = push_bi_i64(buf, p, 0);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 1);
  /* A = [-1, 0, 0, 0, 0, 0, 1] */
  p = push_bi_i64(buf, p, -1); p = push_bi_i64(buf, p, 0); p = push_bi_i64(buf, p, 0);
  p = push_bi_i64(buf, p, 0); p = push_bi_i64(buf, p, 0); p = push_bi_i64(buf, p, 0);
  p = push_bi_i64(buf, p, 1);
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL poly_div Phi_6\n"); return 1; }

  /* 6. Ball nonzero: (pi - 3)^2 in [2004848/10^8 +- 1/10^8] -> 0 notin ball */
  p = 0; buf[p++] = 5ULL;
  p = push_bi_i64(buf, p, 2004848); p = push_bi_i64(buf, p, 100000000);
  p = push_bi_i64(buf, p, 1); p = push_bi_i64(buf, p, 100000000);
  if (run_cert(buf, p) != 1ULL) { fprintf(stderr, "FAIL ball_nonzero\n"); return 1; }

  /* Tamper ball to contain 0 -> must reject */
  p = 0; buf[p++] = 5ULL;
  p = push_bi_i64(buf, p, 100); p = push_bi_i64(buf, p, 1000);
  p = push_bi_i64(buf, p, 100); p = push_bi_i64(buf, p, 1000);
  if (run_cert(buf, p) != 0ULL) { fprintf(stderr, "FAIL ball_nonzero tamper\n"); return 1; }

  printf("FLINT CaCert C0 fidelity suite: PASS (Binet F_50/F_100, Machin/Euler/Stormer/Takano pi, log2 1+3-term, Hilbert H_3 IVT, Phi_6 poly_div, Quickstart ball_nonzero + tampers; UBSan+ASan+LSan clean)\n");
  return 0;
}
"""


from test_poly_mat_mpoly_fidelity import (
    BIGNUM_SRC,
    C0_H,
    FLINT_SRC,
    LCNF_BN,
    extract_bn_prims,
    extract_c0_str,
)


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="flint_cacert_") as td:
        tmp = Path(td)
        (tmp / "flint_types.h").write_text(
            extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h"'),
            encoding="utf-8",
        )
        (tmp / "c0_std_bignum.h").write_text(
            extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h"'),
            encoding="utf-8",
        )
        bn_prims = extract_bn_prims(LCNF_BN)
        bi_limb = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biLimbOps ")
        bi_core = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ")
        (tmp / "bignum.c").write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + bn_prims + "\n" + bi_limb + "\n"
            + bi_core.replace('#include "c0_std_bignum.h"', "") + "\n",
            encoding="utf-8",
        )
        (tmp / "cacert.c").write_text(
            '#include "c0.h"\n' + extract_c0_str(FLINT_SRC / "CaCert.lean", "flint_c0! flintCaCert "),
            encoding="utf-8",
        )
        (tmp / "main.c").write_text(HARNESS_C, encoding="utf-8")

        strict_flags = [
            "gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-Wno-unused-but-set-variable", "-Wno-unused-parameter",
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
            f"-I{C0_H}", f"-I{tmp}",
        ]
        objs = []
        for name in ["cacert.c", "main.c"]:
            obj = tmp / f"{name}.o"
            subprocess.run([*strict_flags, "-c", str(tmp / name), "-o", str(obj)], check=True)
            objs.append(str(obj))
        bn_obj = tmp / "bignum.o"
        subprocess.run(
            ["gcc", "-std=c11", "-O2", "-fsanitize=undefined,address",
             "-fno-sanitize-recover=all", f"-I{C0_H}", f"-I{tmp}",
             "-c", str(tmp / "bignum.c"), "-o", str(bn_obj)],
            check=True,
        )
        objs.append(str(bn_obj))
        exe = tmp / "test_cacert"
        subprocess.run(
            ["gcc", "-fsanitize=undefined,address,signed-integer-overflow,shift",
             "-fno-sanitize-recover=all", *objs, "-o", str(exe)],
            check=True,
        )
        subprocess.run([str(exe)], check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
