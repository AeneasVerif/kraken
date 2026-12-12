#!/usr/bin/env python3
"""Differential fidelity & strict UBSan/ASan test harness for LeanQbe FLINT nmod C0 modules.

Extracts verbatim C0 sources from `LeanQbe/T/Examples/Flint/Src/{Header,UlongExtras,Nmod,NmodVec}.lean`,
compiles with strict C11 GCC + UBSan + ASan (`-Wall -Wextra -Werror -Wpedantic
-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all`), and runs
exhaustive boundary + randomized differential fidelity tests against exact `__uint128_t` arithmetic.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC_DIR = ROOT / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
C0_H = ROOT / "LeanQbe" / "T" / "Frontend" / "C0"


def _unescape_lean_str(raw: str) -> str:
    return raw.replace('\\"', '"').replace("\\\\", "\\")


def extract_c0_header(path: Path) -> str:
    txt = path.read_text()
    m = re.search(r'c0_header!\s+"[^"]+"\s+"((?:[^"\\]|\\.)*)"', txt, re.S)
    if not m:
        raise RuntimeError(f"No c0_header! found in {path}")
    return _unescape_lean_str(m.group(1))


def extract_flint_c0(path: Path) -> str:
    txt = path.read_text()
    m = re.search(r'flint_c0!\s+\w+\s+"((?:[^"\\]|\\.)*)"', txt, re.S)
    if not m:
        raise RuntimeError(f"No flint_c0! found in {path}")
    return _unescape_lean_str(m.group(1))


HARNESS_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>
#include "c0.h"
#include "flint_types.h"

extern ulong n_preinvert_limb_prenorm(ulong d);
extern flint_u64_u64 flint_udiv_qrnnd_preinv(ulong nh, ulong nl, ulong d, ulong di);
extern ulong n_mod2_preinv_norm(ulong a, ulong n, ulong ninv, ulong norm);
extern ulong n_ll_mod_preinv(ulong a_hi, ulong a_lo, ulong n, ulong ninv);
extern ulong n_mulmod2_preinv(ulong a, ulong b, ulong n, ulong ninv);
extern ulong n_mulmod_precomp_shoup(ulong w, ulong n);
extern ulong n_mulmod_shoup(ulong w, ulong t, ulong w_precomp, ulong n);
extern ulong n_powmod2_ui_preinv(ulong a, ulong exp, ulong n, ulong ninv);
extern ulong n_gcd(ulong x, ulong y);
extern ulong n_gcdinv(ulong *s, ulong x, ulong y);
extern void nmod_init(nmod_t *mod, ulong n);
extern ulong nmod_add(ulong a, ulong b, const nmod_t *mod);
extern ulong nmod_sub(ulong a, ulong b, const nmod_t *mod);
extern ulong nmod_neg(ulong a, const nmod_t *mod);
extern ulong nmod_mul(ulong a, ulong b, const nmod_t *mod);
extern ulong nmod_pow_ui(ulong a, ulong exp, const nmod_t *mod);
extern ulong nmod_inv_checked(ulong *inv_out, ulong a, const nmod_t *mod);
extern void _nmod_vec_add(ulong *res, const ulong *v1, const ulong *v2, ulong len, const nmod_t *mod);
extern void _nmod_vec_sub(ulong *res, const ulong *v1, const ulong *v2, ulong len, const nmod_t *mod);
extern void _nmod_vec_neg(ulong *res, const ulong *v, ulong len, const nmod_t *mod);
extern void _nmod_vec_scalar_mul_nmod(ulong *res, const ulong *v, ulong len, ulong c, const nmod_t *mod);
extern void _nmod_vec_scalar_mul_nmod_shoup(ulong *res, const ulong *v, ulong len, ulong c, const nmod_t *mod);
extern ulong _nmod_vec_dot(const ulong *v1, const ulong *v2, ulong len, const nmod_t *mod);
extern ulong flint_nmod_exec(const u8 *in_buf, ulong in_len, const u8 *aux_buf, ulong aux_len, u8 *out_buf, ulong out_len);

static uint64_t rng_state = 0x123456789ABCDEF0ULL;
static uint64_t xorshift64(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

static void fail(const char *msg) {
  fprintf(stderr, "FIDELITY FAIL: %s\n", msg);
  exit(1);
}

int main(void) {
  static const ulong edge_mods[] = {
    1ULL, 2ULL, 3ULL, 5ULL, 17ULL, 257ULL, 65537ULL, 998244353ULL, 1000000007ULL,
    0x7FFFFFFFULL, 0x80000000ULL, 0xFFFFFFFFULL, 0x100000000ULL,
    0x7FFFFFFFFFFFFFFFULL, 0x8000000000000000ULL, 0x8000000000000001ULL,
    0xFFFFFFFF00000000ULL, 0xFFFFFFFF00000001ULL, 0xFFFFFFFFFFFFFFC5ULL,
    0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
  };
  size_t n_edges = sizeof(edge_mods) / sizeof(edge_mods[0]);

  /* 1. Edge + randomized moduli across all 1..2^64-1 */
  for (size_t mi = 0; mi < n_edges + 5000; mi++) {
    ulong n = (mi < n_edges) ? edge_mods[mi] : (xorshift64() | 1ULL);
    if (mi >= n_edges && (mi % 3 == 0)) n = (xorshift64() >> (mi % 63)) | 1ULL;
    if (n == 0ULL) n = 1ULL;
    nmod_t mod;
    nmod_init(&mod, n);
    if (mod.n != n || mod.norm != c0_clz64(n)) fail("nmod_init fields");
    ulong d = n << mod.norm;
    __uint128_t ref_inv = (((__uint128_t)-1) / d) - ((__uint128_t)1 << 64);
    if (mod.ninv != (ulong)ref_inv) fail("n_preinvert_limb_prenorm mismatch");

    for (int t = 0; t < 20; t++) {
      ulong a = (t == 0) ? 0ULL : (t == 1) ? (n - 1ULL) : (xorshift64() % n);
      ulong b = (t == 0) ? 0ULL : (t == 1) ? (n - 1ULL) : (xorshift64() % n);
      ulong add_r = nmod_add(a, b, &mod);
      ulong ref_add = (ulong)(((__uint128_t)a + b) % n);
      if (add_r != ref_add) fail("nmod_add");

      ulong sub_r = nmod_sub(a, b, &mod);
      ulong ref_sub = (ulong)(((__uint128_t)a + n - b) % n);
      if (sub_r != ref_sub) fail("nmod_sub");

      ulong neg_r = nmod_neg(a, &mod);
      ulong ref_neg = (a == 0ULL) ? 0ULL : (n - a);
      if (neg_r != ref_neg) fail("nmod_neg");

      ulong mul_r = nmod_mul(a, b, &mod);
      ulong ref_mul = (ulong)(((__uint128_t)a * b) % n);
      if (mul_r != ref_mul) fail("nmod_mul");

      ulong hi = xorshift64();
      ulong lo = xorshift64();
      ulong ll_r = n_ll_mod_preinv(hi, lo, n, mod.ninv);
      ulong ref_ll = (ulong)((((__uint128_t)hi << 64) | lo) % n);
      if (ll_r != ref_ll) fail("n_ll_mod_preinv");

      ulong s = 0ULL;
      ulong g = n_gcdinv(&s, a, n);
      if (g != n_gcd(a, n)) fail("n_gcdinv vs n_gcd");
      if (s >= n) fail("n_gcdinv s >= n");
      if ((ulong)(((__uint128_t)s * a) % n) != (g % n)) fail("n_gcdinv Bezout");

      ulong inv_out = 99ULL;
      ulong ok = nmod_inv_checked(&inv_out, a, &mod);
      if ((ok == 1ULL) != (g == 1ULL)) fail("nmod_inv_checked ok");
      if (ok == 1ULL && (ulong)(((__uint128_t)inv_out * a) % n) != (1ULL % n)) fail("nmod_inv_checked");
      if (ok == 0ULL && inv_out != 0ULL) fail("nmod_inv_checked zero on fail");

      if (n <= 0x8000000000000000ULL) {
        ulong w_pre = n_mulmod_precomp_shoup(a, n);
        ulong tv = xorshift64();
        ulong sr = n_mulmod_shoup(a, tv, w_pre, n);
        ulong ref_s = (ulong)(((__uint128_t)a * tv) % n);
        if (sr != ref_s) fail("n_mulmod_shoup");
      }
    }
  }

  /* 2. Vector operations & 3-limb delayed-reduction _nmod_vec_dot */
  enum { VLEN = 256 };
  ulong v1[VLEN], v2[VLEN], out[VLEN];
  for (size_t mi = 0; mi < n_edges; mi++) {
    ulong n = edge_mods[mi];
    nmod_t mod;
    nmod_init(&mod, n);
    __uint128_t dot_mod = 0;
    for (int i = 0; i < VLEN; i++) {
      v1[i] = (i < 10) ? (n - 1ULL) : (xorshift64() % n);
      v2[i] = (i < 10) ? (n - 1ULL) : (xorshift64() % n);
      dot_mod = (dot_mod + ((__uint128_t)v1[i] * v2[i]) % n) % n;
    }
    ulong d_res = _nmod_vec_dot(v1, v2, VLEN, &mod);
    if (d_res != (ulong)dot_mod) fail("_nmod_vec_dot");

    _nmod_vec_add(out, v1, v2, VLEN, &mod);
    for (int i = 0; i < VLEN; i++) {
      if (out[i] != (ulong)(((__uint128_t)v1[i] + v2[i]) % n)) fail("_nmod_vec_add");
    }
    _nmod_vec_sub(out, v1, v2, VLEN, &mod);
    for (int i = 0; i < VLEN; i++) {
      if (out[i] != (ulong)(((__uint128_t)v1[i] + n - v2[i]) % n)) fail("_nmod_vec_sub");
    }
    _nmod_vec_neg(out, v1, VLEN, &mod);
    for (int i = 0; i < VLEN; i++) {
      if (out[i] != ((v1[i] == 0ULL) ? 0ULL : (n - v1[i]))) fail("_nmod_vec_neg");
    }
    ulong c = (n > 1ULL) ? (n - 1ULL) : 0ULL;
    _nmod_vec_scalar_mul_nmod(out, v1, VLEN, c, &mod);
    for (int i = 0; i < VLEN; i++) {
      if (out[i] != (ulong)(((__uint128_t)v1[i] * c) % n)) fail("_nmod_vec_scalar_mul_nmod");
    }
    if (n <= 0x8000000000000000ULL) {
      _nmod_vec_scalar_mul_nmod_shoup(out, v1, VLEN, c, &mod);
      for (int i = 0; i < VLEN; i++) {
        if (out[i] != (ulong)(((__uint128_t)v1[i] * c) % n)) fail("_nmod_vec_scalar_mul_nmod_shoup");
      }
    }
  }

  /* 3. Driver flint_nmod_exec end-to-end check */
  ulong in_pow[4] = { FLINT_NMOD_OP_POW, 1000000007ULL, 5ULL, 123456ULL };
  ulong out_buf[8];
  memset(out_buf, 0, sizeof(out_buf));
  if (flint_nmod_exec((const u8 *)in_pow, sizeof(in_pow), (const u8 *)in_pow, 0,
                      (u8 *)out_buf, sizeof(out_buf)) != 1ULL) fail("exec POW");
  ulong ref_p = 1ULL, base = 5ULL, e = 123456ULL;
  while (e) {
    if (e & 1ULL) ref_p = (ulong)(((__uint128_t)ref_p * base) % 1000000007ULL);
    base = (ulong)(((__uint128_t)base * base) % 1000000007ULL);
    e >>= 1;
  }
  if (out_buf[0] != ref_p) fail("exec POW value");

  printf("FLINT nmod differential fidelity suite: PASS (5021 moduli x 20 ops + 21x256 vec ops, UBSan+ASan clean)\n");
  return 0;
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="flint_nmod_fid_") as tmp:
        td = Path(tmp)
        (td / "flint_types.h").write_text(extract_c0_header(SRC_DIR / "Header.lean"))
        units = ["UlongExtras", "Nmod", "NmodVec"]
        c_files = []
        for u in units:
            src = '#include "c0.h"\n' + extract_flint_c0(SRC_DIR / f"{u}.lean")
            cf = td / f"{u}.c"
            cf.write_text(src)
            c_files.append(str(cf))
        hf = td / "harness.c"
        hf.write_text(HARNESS_C)
        exe = td / "test_nmod_fidelity"
        cmd = [
            "gcc", "-std=c11", "-O2",
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
            f"-I{C0_H}", f"-I{td}",
            *c_files, str(hf), "-o", str(exe),
        ]
        subprocess.run(cmd, check=True)
        subprocess.run([str(exe)], check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
