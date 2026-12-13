#!/usr/bin/env python3
"""Strict UBSan+ASan+LSan verification & benchmark harness for FLINT/Groebner C0.

Extracts verbatim C0 sources from:
  - `LeanQbe/T/Examples/Flint/Src/{Header,PolyHeader,FmpzMpoly,Groebner}.lean`
  - `LeanQbe/T/Std/BigNum/Src/{BigInt,BigRat}.lean`
  - `LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean` (limb primitives)

Compiles with strict C11 GCC + UBSan + ASan + LSan (`-Wall -Wextra -Werror -Wpedantic`) and
exercises all 11 Groebner C0 functions:
  1. Unit tests: `mpoly_exp_lcm`, `mpoly_exp_disjoint`, `fmpz_mpoly_scalar_mul_fmpz` (aliasing),
     `gb_linear_comb`, `gb_check_ideal_mem` (pass + negative scale / tampered cert reject),
     `fmpz_mpoly_lift_var`, `gb_build_rabinowitsch`, `gb_check_nullstellensatz` (pass + tamper).
  2. Non-monic pseudo-division `fmpz_mpoly_divrem_ideal_q` (with `scale_out` and `NULL` mode).
  3. Twisted cubic `<y - x^2, z - x^3>` ideal membership + live certificate check.
  4. Non-monic ellipse-hyperbola elimination `<2*x^2 + 3*y^2 - 5, 3*x*y - 2>`.
  5. Katsura-3 complete lex Groebner basis + Buchberger S-poly zero-reduction check.
  6. Cyclic-4 complete lex Groebner basis + Buchberger S-poly zero-reduction check.
  7. Hilbert Nullstellensatz radical membership (`x + y in sqrt(<x^2, y^2>)`) & geometry proof.
"""

from __future__ import annotations

import argparse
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
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include "c0.h"
#include "flint_poly_types.h"

/* BigNum externs */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);

/* FmpzMpoly externs */
extern void fmpz_mpoly_zero(fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp);
extern u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 mpoly_exp_divides(const u32 *a, const u32 *b, ulong nvars);

/* Groebner externs (all 11 C0 functions) */
extern void mpoly_exp_lcm(u32 *dst, const u32 *a, const u32 *b, ulong nvars);
extern u64 mpoly_exp_disjoint(const u32 *a, const u32 *b, ulong nvars);
extern u64 fmpz_mpoly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                                      const fmpz_mpoly_t *a, u64 c);
extern u64 gb_linear_comb(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *qs, const fmpz_mpoly_t *gs, ulong ngens);
extern u64 gb_check_ideal_mem(FlintPolyCtx *ctx, const fmpz_mpoly_t *f,
                              const fmpz_mpoly_t *gens, const fmpz_mpoly_t *qs,
                              ulong ngens, u64 scale);
extern u64 fmpz_mpoly_lift_var(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 gb_build_rabinowitsch(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *f);
extern u64 gb_check_nullstellensatz(FlintPolyCtx *ctx, const fmpz_mpoly_t *f,
                                    const fmpz_mpoly_t *gens, const fmpz_mpoly_t *qs_all,
                                    ulong ngens, u64 scale);
extern u64 fmpz_mpoly_spoly(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                            const fmpz_mpoly_t *g, const fmpz_mpoly_t *h);
extern u64 fmpz_mpoly_divrem_ideal_q(FlintPolyCtx *ctx, u64 *scale_out, fmpz_mpoly_t *r,
                                     const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens, ulong ngens);
extern u64 fmpz_mpoly_buchberger(FlintPolyCtx *ctx, fmpz_mpoly_t *out_gens, ulong *out_len,
                                 const fmpz_mpoly_t *in_gens, ulong in_len, ulong max_gens);

#define ASSERT_TRUE(cond) do { \
  if (!(cond)) { \
    fprintf(stderr, "FAIL at line %d: %s\n", __LINE__, #cond); \
    return 1; \
  } \
} while (0)

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx ctx;
  u8 *pool_mem;
  u8 *arena_mem;
  size_t pool_words;
} GbEnv;

static void env_init(GbEnv *e, size_t pool_words, size_t arena_bytes) {
  e->pool_mem = (u8 *)calloc(pool_words, 8);
  e->arena_mem = (u8 *)calloc(arena_bytes, 1);
  e->pool_words = pool_words;
  bi_pool_init(&e->pool, (u64 *)e->pool_mem, (u64)pool_words, 65536ULL);
  e->arena.buf = e->arena_mem;
  e->arena.top = 0ULL;
  e->arena.cap = (u64)arena_bytes;
  e->ctx.pool = &e->pool;
  e->ctx.arena = &e->arena;
}

static void env_reset(GbEnv *e) {
  bi_pool_init(&e->pool, (u64 *)e->pool_mem, (u64)e->pool_words, 65536ULL);
  e->arena.top = 0ULL;
}

static void env_free(GbEnv *e) {
  free(e->pool_mem);
  free(e->arena_mem);
}

static void mp_init(fmpz_mpoly_t *p, ulong nv) {
  p->coeffs = (u64 *)0ULL;
  p->exps = (u32 *)0ULL;
  p->length = 0ULL;
  p->alloc = 0ULL;
  p->nvars = nv;
}

static int mp_add_term(GbEnv *e, fmpz_mpoly_t *p, i64 c, const u32 *exp) {
  u64 ch = bi_from_i64(&e->pool, c);
  if (ch == 0ULL) return 0;
  return fmpz_mpoly_push_term(&e->arena, p, ch, exp) == 1ULL;
}

static int mp_finish(GbEnv *e, fmpz_mpoly_t *p) {
  return fmpz_mpoly_sort_combine(&e->ctx, p) == 1ULL;
}

/* Verify Buchberger's criterion: every S-poly(G[i], G[j]) reduces to 0 mod G, and every
   original generator in_gens[k] reduces to 0 mod G. */
static int verify_gb_criterion(GbEnv *e, const fmpz_mpoly_t *in_gens, ulong in_len,
                               const fmpz_mpoly_t *gb, ulong gb_len, ulong nv) {
  fmpz_mpoly_t sp, rem;
  mp_init(&sp, nv);
  mp_init(&rem, nv);
  for (ulong k = 0; k < in_len; k++) {
    if (fmpz_mpoly_divrem_ideal_q(&e->ctx, (u64 *)0ULL, &rem, &in_gens[k], gb, gb_len) != 1ULL) {
      return 0;
    }
    if (rem.length != 0ULL) return 0;
  }
  for (ulong i = 0; i < gb_len; i++) {
    for (ulong j = i + 1; j < gb_len; j++) {
      if (mpoly_exp_disjoint(gb[i].exps, gb[j].exps, nv) != 0ULL) continue;
      if (fmpz_mpoly_spoly(&e->ctx, &sp, &gb[i], &gb[j]) != 1ULL) return 0;
      if (sp.length == 0ULL) continue;
      if (fmpz_mpoly_divrem_ideal_q(&e->ctx, (u64 *)0ULL, &rem, &sp, gb, gb_len) != 1ULL) {
        return 0;
      }
      if (rem.length != 0ULL) return 0;
    }
  }
  return 1;
}

int main(void) {
  GbEnv env;
  env_init(&env, 4 * 1024 * 1024, 64 * 1024 * 1024);

  /* === Test 1: Exponent helpers + scalar mul (aliasing) + ideal-mem checker === */
  double t0 = now_ms();
  {
    u32 a[3] = {2, 0, 1};
    u32 b[3] = {0, 3, 2};
    u32 c[3] = {0, 3, 0};
    u32 lcm[3] = {0, 0, 0};
    mpoly_exp_lcm(lcm, a, b, 3ULL);
    ASSERT_TRUE(lcm[0] == 2 && lcm[1] == 3 && lcm[2] == 2);
    ASSERT_TRUE(mpoly_exp_disjoint(a, b, 3ULL) == 0ULL);
    ASSERT_TRUE(mpoly_exp_disjoint(a, c, 3ULL) == 1ULL);

    /* Aliasing scalar mul: 5 * (2*x - 3*y) = 10*x - 15*y */
    fmpz_mpoly_t p, exp_p;
    mp_init(&p, 2ULL); mp_init(&exp_p, 2ULL);
    u32 e10[2] = {1, 0}, e01[2] = {0, 1};
    ASSERT_TRUE(mp_add_term(&env, &p, 2, e10) && mp_add_term(&env, &p, -3, e01) &&
                mp_finish(&env, &p));
    ASSERT_TRUE(mp_add_term(&env, &exp_p, 10, e10) && mp_add_term(&env, &exp_p, -15, e01) &&
                mp_finish(&env, &exp_p));
    u64 five = bi_from_i64(&env.pool, 5);
    ASSERT_TRUE(fmpz_mpoly_scalar_mul_fmpz(&env.ctx, &p, &p, five) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_equal(&env.pool, &p, &exp_p) == 1ULL);

    /* Twisted cubic ideal membership certificate:
       g0 = x^2 - y, g1 = x^3 - z; f = x*z - y^2.
       Note: 1 * (x*z - y^2) = (x^2 + y) * (x^2 - y) + (-x) * (x^3 - z)
       Wait: (x^2 + y)*(x^2 - y) - x*(x^3 - z) = x^4 - y^2 - x^4 + x*z = x*z - y^2! */
    fmpz_mpoly_t gens[2], qs[2], f;
    mp_init(&gens[0], 3ULL); mp_init(&gens[1], 3ULL);
    mp_init(&qs[0], 3ULL);   mp_init(&qs[1], 3ULL);
    mp_init(&f, 3ULL);
    u32 ex2[3]={2,0,0}, ey[3]={0,1,0}, ex3[3]={3,0,0}, ez[3]={0,0,1};
    u32 exz[3]={1,0,1}, ey2[3]={0,2,0}, ex1[3]={1,0,0};
    ASSERT_TRUE(mp_add_term(&env, &gens[0], 1, ex2) && mp_add_term(&env, &gens[0], -1, ey) &&
                mp_finish(&env, &gens[0]));
    ASSERT_TRUE(mp_add_term(&env, &gens[1], 1, ex3) && mp_add_term(&env, &gens[1], -1, ez) &&
                mp_finish(&env, &gens[1]));
    ASSERT_TRUE(mp_add_term(&env, &qs[0], 1, ex2) && mp_add_term(&env, &qs[0], 1, ey) &&
                mp_finish(&env, &qs[0]));
    ASSERT_TRUE(mp_add_term(&env, &qs[1], -1, ex1) && mp_finish(&env, &qs[1]));
    ASSERT_TRUE(mp_add_term(&env, &f, 1, exz) && mp_add_term(&env, &f, -1, ey2) &&
                mp_finish(&env, &f));

    ASSERT_TRUE(gb_check_ideal_mem(&env.ctx, &f, gens, qs, 2ULL, BI_ONE) == 1ULL);
    /* Reject non-positive scale */
    u64 neg1 = bi_from_i64(&env.pool, -1);
    ASSERT_TRUE(gb_check_ideal_mem(&env.ctx, &f, gens, qs, 2ULL, BI_ZERO) == 0ULL);
    ASSERT_TRUE(gb_check_ideal_mem(&env.ctx, &f, gens, qs, 2ULL, neg1) == 0ULL);
    /* Reject tampered scale = 2 */
    u64 two = bi_from_i64(&env.pool, 2);
    ASSERT_TRUE(gb_check_ideal_mem(&env.ctx, &f, gens, qs, 2ULL, two) == 0ULL);
  }
  printf("[PASS 1/7] Unit tests + twisted cubic ideal-mem cert (%.3f ms)\n", now_ms() - t0);

  /* === Test 2: Non-monic pseudo-division (negative & non-unit LCs + scale_out) === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* g0 = -3*x^2 + 2*y, g1 = 5*y^2 - 1; f = 7*x^2*y^2 + x*y + 1 */
    fmpz_mpoly_t gens[2], f, r;
    mp_init(&gens[0], 2ULL); mp_init(&gens[1], 2ULL);
    mp_init(&f, 2ULL); mp_init(&r, 2ULL);
    u32 ex2[2]={2,0}, ey[2]={0,1}, ey2[2]={0,2}, e00[2]={0,0}, ex2y2[2]={2,2}, exy[2]={1,1};
    ASSERT_TRUE(mp_add_term(&env, &gens[0], -3, ex2) && mp_add_term(&env, &gens[0], 2, ey) &&
                mp_finish(&env, &gens[0]));
    ASSERT_TRUE(mp_add_term(&env, &gens[1], 5, ey2) && mp_add_term(&env, &gens[1], -1, e00) &&
                mp_finish(&env, &gens[1]));
    ASSERT_TRUE(mp_add_term(&env, &f, 7, ex2y2) && mp_add_term(&env, &f, 1, exy) &&
                mp_add_term(&env, &f, 1, e00) && mp_finish(&env, &f));

    u64 scale_out = 0ULL;
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, &scale_out, &r, &f, gens, 2ULL) == 1ULL);
    ASSERT_TRUE(bi_cmp(&env.pool, scale_out, BI_ZERO) > 0);
    /* Verify no term of r is divisible by lt(g0) or lt(g1) */
    for (ulong i = 0; i < r.length; i++) {
      ASSERT_TRUE(mpoly_exp_divides(&r.exps[i * 2ULL], gens[0].exps, 2ULL) == 0ULL);
      ASSERT_TRUE(mpoly_exp_divides(&r.exps[i * 2ULL], gens[1].exps, 2ULL) == 0ULL);
    }
    /* Verify remainder matches exact algebraic substitution x^2 = (2/3)y, y^2 = 1/5:
       f = 7*(2/3)*y*(1/5) + x*y + 1 = x*y + (14/15)*y + 1 => 15*x*y + 14*y + 15
       Check scale_out * f - r is reduced to 0 mod gens! */
    fmpz_mpoly_t sf, diff, r2;
    mp_init(&sf, 2ULL); mp_init(&diff, 2ULL); mp_init(&r2, 2ULL);
    ASSERT_TRUE(fmpz_mpoly_scalar_mul_fmpz(&env.ctx, &sf, &f, scale_out) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_sub(&env.ctx, &diff, &sf, &r) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &r2, &diff, gens, 2ULL) == 1ULL);
    ASSERT_TRUE(r2.length == 0ULL);
  }
  printf("[PASS 2/7] Non-monic pseudo-division with scale_out (%.3f ms)\n", now_ms() - t0);

  /* === Test 3: Non-monic ellipse-hyperbola elimination === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* g0 = 2*x^2 + 3*y^2 - 5, g1 = 3*x*y - 2 (lex x > y) */
    fmpz_mpoly_t in_g[2], out_g[32];
    mp_init(&in_g[0], 2ULL); mp_init(&in_g[1], 2ULL);
    u32 ex2[2]={2,0}, ey2[2]={0,2}, e00[2]={0,0}, exy[2]={1,1}, ey4[2]={0,4};
    ASSERT_TRUE(mp_add_term(&env, &in_g[0], 2, ex2) && mp_add_term(&env, &in_g[0], 3, ey2) &&
                mp_add_term(&env, &in_g[0], -5, e00) && mp_finish(&env, &in_g[0]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[1], 3, exy) && mp_add_term(&env, &in_g[1], -2, e00) &&
                mp_finish(&env, &in_g[1]));
    ulong out_len = 0ULL;
    ASSERT_TRUE(fmpz_mpoly_buchberger(&env.ctx, out_g, &out_len, in_g, 2ULL, 32ULL) == 1ULL);
    ASSERT_TRUE(out_len >= 2ULL);
    ASSERT_TRUE(verify_gb_criterion(&env, in_g, 2ULL, out_g, out_len, 2ULL));
    /* Check elimination poly 27*y^4 - 45*y^2 + 8 is in ideal (rem == 0) */
    fmpz_mpoly_t elim, rem;
    mp_init(&elim, 2ULL); mp_init(&rem, 2ULL);
    ASSERT_TRUE(mp_add_term(&env, &elim, 27, ey4) && mp_add_term(&env, &elim, -45, ey2) &&
                mp_add_term(&env, &elim, 8, e00) && mp_finish(&env, &elim));
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &rem, &elim, out_g, out_len) == 1ULL);
    ASSERT_TRUE(rem.length == 0ULL);
  }
  printf("[PASS 3/7] Non-monic ellipse-hyperbola elimination GB (%.3f ms)\n", now_ms() - t0);

  /* === Test 4: Katsura-3 lex Groebner basis === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* x + 2y + 2z - 1, x^2 + 2y^2 + 2z^2 - x, 2xy + 2yz - y (vars x, y, z) */
    fmpz_mpoly_t in_g[3], out_g[64];
    for (int k = 0; k < 3; k++) mp_init(&in_g[k], 3ULL);
    u32 ex[3]={1,0,0}, ey[3]={0,1,0}, ez[3]={0,0,1}, e0[3]={0,0,0};
    u32 ex2[3]={2,0,0}, ey2[3]={0,2,0}, ez2[3]={0,0,2}, exy[3]={1,1,0}, eyz[3]={0,1,1};
    ASSERT_TRUE(mp_add_term(&env, &in_g[0], 1, ex) && mp_add_term(&env, &in_g[0], 2, ey) &&
                mp_add_term(&env, &in_g[0], 2, ez) && mp_add_term(&env, &in_g[0], -1, e0) &&
                mp_finish(&env, &in_g[0]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[1], 1, ex2) && mp_add_term(&env, &in_g[1], 2, ey2) &&
                mp_add_term(&env, &in_g[1], 2, ez2) && mp_add_term(&env, &in_g[1], -1, ex) &&
                mp_finish(&env, &in_g[1]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[2], 2, exy) && mp_add_term(&env, &in_g[2], 2, eyz) &&
                mp_add_term(&env, &in_g[2], -1, ey) && mp_finish(&env, &in_g[2]));
    ulong out_len = 0ULL;
    u64 rc = fmpz_mpoly_buchberger(&env.ctx, out_g, &out_len, in_g, 3ULL, 64ULL);
    ASSERT_TRUE(rc == 1ULL && out_len >= 3ULL);
    ASSERT_TRUE(verify_gb_criterion(&env, in_g, 3ULL, out_g, out_len, 3ULL));
    /* Check univariate elimination polynomial z*(3z-1)*(7z^2 - 4z + 1) = 21z^4 - 19z^3 + 7z^2 - z?
       Wait: Katsura-3 roots in z: (1,0,0)->z=0; (1/3,1/3,0)->z=0; (1/3,0,1/3)->z=1/3;
       plus quadratic 28z^2 - 14z + ...; let's check known factor (3z-1) at (1/3, 0, 1/3):
       Verify x+2y+2z-1=0, x^2+2y^2+2z^2-x=0, 2xy+2yz-y=0 => exact check that (1-2y-2z)^2+...
       has 4 roots counting mult => deg 4 univariate in z exists in GB! */
    int found_univ_z = 0;
    for (ulong k = 0; k < out_len; k++) {
      if (out_g[k].length > 0ULL && out_g[k].exps[0] == 0u && out_g[k].exps[1] == 0u &&
          out_g[k].exps[2] > 0u) {
        found_univ_z = 1;
      }
    }
    ASSERT_TRUE(found_univ_z);
    printf("[PASS 4/7] Katsura-3 complete lex GB (%llu gens, univ elim found, %.3f ms)\n",
           (unsigned long long)out_len, now_ms() - t0);
  }

  /* === Test 5: Cyclic-4 lex Groebner basis === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* a+b+c+d, ab+bc+cd+da, abc+bcd+cda+dab, abcd-1 */
    fmpz_mpoly_t in_g[4], out_g[128];
    for (int k = 0; k < 4; k++) mp_init(&in_g[k], 4ULL);
    u32 ea[4]={1,0,0,0}, eb[4]={0,1,0,0}, ec[4]={0,0,1,0}, ed[4]={0,0,0,1};
    u32 eab[4]={1,1,0,0}, ebc[4]={0,1,1,0}, ecd[4]={0,0,1,1}, eda[4]={1,0,0,1};
    u32 eabc[4]={1,1,1,0}, ebcd[4]={0,1,1,1}, ecda[4]={1,0,1,1}, edab[4]={1,1,0,1};
    u32 eabcd[4]={1,1,1,1}, e0[4]={0,0,0,0};
    ASSERT_TRUE(mp_add_term(&env, &in_g[0], 1, ea) && mp_add_term(&env, &in_g[0], 1, eb) &&
                mp_add_term(&env, &in_g[0], 1, ec) && mp_add_term(&env, &in_g[0], 1, ed) &&
                mp_finish(&env, &in_g[0]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[1], 1, eab) && mp_add_term(&env, &in_g[1], 1, ebc) &&
                mp_add_term(&env, &in_g[1], 1, ecd) && mp_add_term(&env, &in_g[1], 1, eda) &&
                mp_finish(&env, &in_g[1]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[2], 1, eabc) && mp_add_term(&env, &in_g[2], 1, ebcd) &&
                mp_add_term(&env, &in_g[2], 1, ecda) && mp_add_term(&env, &in_g[2], 1, edab) &&
                mp_finish(&env, &in_g[2]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[3], 1, eabcd) && mp_add_term(&env, &in_g[3], -1, e0) &&
                mp_finish(&env, &in_g[3]));
    ulong out_len = 0ULL;
    u64 rc = fmpz_mpoly_buchberger(&env.ctx, out_g, &out_len, in_g, 4ULL, 128ULL);
    ASSERT_TRUE(rc == 1ULL && out_len >= 4ULL);
    ASSERT_TRUE(verify_gb_criterion(&env, in_g, 4ULL, out_g, out_len, 4ULL));
    /* Cyclic-4 has positive-dimensional component b+d = 0, a+c = 0, etc.; check (c^2 - d^2)*(c*d^2 + ...):
       Actually check known Cyclic-4 consequence: (b + d) * (c + d) * ... -> check (a+c)*(b+d) in I!
       Wait: a+b+c+d=0 => a+c = -(b+d); ab+bc+cd+da = (a+c)(b+d) = -(b+d)^2 = 0 => (b+d)^2 in I! */
    fmpz_mpoly_t bd2, rem;
    mp_init(&bd2, 4ULL); mp_init(&rem, 4ULL);
    u32 eb2[4]={0,2,0,0}, ebd[4]={0,1,0,1}, ed2[4]={0,0,0,2};
    ASSERT_TRUE(mp_add_term(&env, &bd2, 1, eb2) && mp_add_term(&env, &bd2, 2, ebd) &&
                mp_add_term(&env, &bd2, 1, ed2) && mp_finish(&env, &bd2));
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &rem, &bd2, out_g, out_len) == 1ULL);
    ASSERT_TRUE(rem.length == 0ULL);
    printf("[PASS 5/7] Cyclic-4 complete lex GB (%llu gens, (b+d)^2 in I, %.3f ms)\n",
           (unsigned long long)out_len, now_ms() - t0);
  }

  /* === Test 6: Hilbert Nullstellensatz radical membership & geometry cert === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* I = <x^2, y^2>, f = x + y. Notice f NOT in I, but f^3 = x^3 + 3x^2y + 3xy^2 + y^3 in I!
       Rabinowitsch trick (vars x, y, t):
         1 - t*(x+y) = rab, x^2, y^2.
         1 = (1 + t*(x+y) + t^2*(x+y)^2) * (1 - t*(x+y))
             + t^3*(x + 3y) * x^2 + t^3*(3x + y) * y^2 !
       Verify BOTH via gb_check_nullstellensatz AND via Buchberger proving 1 in <rab, x^2, y^2>! */
    fmpz_mpoly_t f, gens[2], qs_all[3];
    mp_init(&f, 2ULL); mp_init(&gens[0], 2ULL); mp_init(&gens[1], 2ULL);
    for (int k = 0; k < 3; k++) mp_init(&qs_all[k], 3ULL);
    u32 ex2[2]={2,0}, ey2[2]={0,2}, ex[2]={1,0}, ey[2]={0,1};
    ASSERT_TRUE(mp_add_term(&env, &gens[0], 1, ex2) && mp_finish(&env, &gens[0]));
    ASSERT_TRUE(mp_add_term(&env, &gens[1], 1, ey2) && mp_finish(&env, &gens[1]));
    ASSERT_TRUE(mp_add_term(&env, &f, 1, ex) && mp_add_term(&env, &f, 1, ey) &&
                mp_finish(&env, &f));

    /* qRab = 1 + t*x + t*y + t^2*x^2 + 2*t^2*x*y + t^2*y^2 (vars: x, y, t) */
    u32 e000[3]={0,0,0}, e101[3]={1,0,1}, e011[3]={0,1,1};
    u32 e202[3]={2,0,2}, e112[3]={1,1,2}, e022[3]={0,2,2};
    u32 e103[3]={1,0,3}, e013[3]={0,1,3};
    ASSERT_TRUE(mp_add_term(&env, &qs_all[0], 1, e000) &&
                mp_add_term(&env, &qs_all[0], 1, e101) &&
                mp_add_term(&env, &qs_all[0], 1, e011) &&
                mp_add_term(&env, &qs_all[0], 1, e202) &&
                mp_add_term(&env, &qs_all[0], 2, e112) &&
                mp_add_term(&env, &qs_all[0], 1, e022) &&
                mp_finish(&env, &qs_all[0]));
    /* q0 = t^3*(x + 3y), q1 = t^3*(3x + y) */
    ASSERT_TRUE(mp_add_term(&env, &qs_all[1], 1, e103) &&
                mp_add_term(&env, &qs_all[1], 3, e013) &&
                mp_finish(&env, &qs_all[1]));
    ASSERT_TRUE(mp_add_term(&env, &qs_all[2], 3, e103) &&
                mp_add_term(&env, &qs_all[2], 1, e013) &&
                mp_finish(&env, &qs_all[2]));

    ASSERT_TRUE(gb_check_nullstellensatz(&env.ctx, &f, gens, qs_all, 2ULL, BI_ONE) == 1ULL);
    /* Tamper check: wrong scale = 2 must reject */
    u64 two = bi_from_i64(&env.pool, 2);
    ASSERT_TRUE(gb_check_nullstellensatz(&env.ctx, &f, gens, qs_all, 2ULL, two) == 0ULL);
    /* Tamper check: f_bad = x + y + 1 does NOT vanish on V(<x^2, y^2>) = {(0,0)} -> reject! */
    fmpz_mpoly_t f_bad;
    mp_init(&f_bad, 2ULL);
    u32 e00[2]={0,0};
    ASSERT_TRUE(mp_add_term(&env, &f_bad, 1, ex) && mp_add_term(&env, &f_bad, 1, ey) &&
                mp_add_term(&env, &f_bad, 1, e00) && mp_finish(&env, &f_bad));
    ASSERT_TRUE(gb_check_nullstellensatz(&env.ctx, &f_bad, gens, qs_all, 2ULL, BI_ONE) == 0ULL);

    /* Also confirm Buchberger on Rabinowitsch ideal <1 - t*f, x^2, y^2> produces unit ideal <1>! */
    fmpz_mpoly_t rab_gens[3], rab_gb[32];
    for (int k = 0; k < 3; k++) mp_init(&rab_gens[k], 3ULL);
    ASSERT_TRUE(gb_build_rabinowitsch(&env.ctx, &rab_gens[0], &f) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_lift_var(&env.arena, &rab_gens[1], &gens[0]) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_lift_var(&env.arena, &rab_gens[2], &gens[1]) == 1ULL);
    ulong rab_len = 0ULL;
    ASSERT_TRUE(fmpz_mpoly_buchberger(&env.ctx, rab_gb, &rab_len, rab_gens, 3ULL, 32ULL) == 1ULL);
    fmpz_mpoly_t one3, rem3;
    mp_init(&one3, 3ULL); mp_init(&rem3, 3ULL);
    ASSERT_TRUE(fmpz_mpoly_one(&env.arena, &one3) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &rem3, &one3, rab_gb, rab_len) == 1ULL);
    ASSERT_TRUE(rem3.length == 0ULL);
  }
  printf("[PASS 6/7] Hilbert Nullstellensatz cert + Rabinowitsch Buchberger (%.3f ms)\n",
         now_ms() - t0);

  /* === Test 7: Automated Geometric Theorem Proving (Thales + Varignon Parallelogram) === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* 7a. Varignon's Theorem (x-coordinate): arbitrary quadrilateral (0,0), (a,0), (b,c), (d,e)
       Midpoint constraints (vars: m1, m2, m3, m4, a, b, d; nv = 7):
         h0 = 2*m1 - a, h1 = 2*m2 - a - b, h2 = 2*m3 - b - d, h3 = 2*m4 - d
       Conclusion: f = (m2 - m1) - (m3 - m4) = m2 - m1 - m3 + m4 = 0.
       Certificate: 2 * f = (-1)*h0 + (1)*h1 + (-1)*h2 + (1)*h3! */
    fmpz_mpoly_t hs[4], qs[4], f, gb[32], rem;
    for (int k = 0; k < 4; k++) { mp_init(&hs[k], 7ULL); mp_init(&qs[k], 7ULL); }
    mp_init(&f, 7ULL); mp_init(&rem, 7ULL);
    u32 em1[7]={1,0,0,0,0,0,0}, em2[7]={0,1,0,0,0,0,0}, em3[7]={0,0,1,0,0,0,0};
    u32 em4[7]={0,0,0,1,0,0,0}, ea[7]={0,0,0,0,1,0,0}, eb[7]={0,0,0,0,0,1,0};
    u32 ed[7]={0,0,0,0,0,0,1}, e0[7]={0,0,0,0,0,0,0};
    ASSERT_TRUE(mp_add_term(&env, &hs[0], 2, em1) && mp_add_term(&env, &hs[0], -1, ea) &&
                mp_finish(&env, &hs[0]));
    ASSERT_TRUE(mp_add_term(&env, &hs[1], 2, em2) && mp_add_term(&env, &hs[1], -1, ea) &&
                mp_add_term(&env, &hs[1], -1, eb) && mp_finish(&env, &hs[1]));
    ASSERT_TRUE(mp_add_term(&env, &hs[2], 2, em3) && mp_add_term(&env, &hs[2], -1, eb) &&
                mp_add_term(&env, &hs[2], -1, ed) && mp_finish(&env, &hs[2]));
    ASSERT_TRUE(mp_add_term(&env, &hs[3], 2, em4) && mp_add_term(&env, &hs[3], -1, ed) &&
                mp_finish(&env, &hs[3]));
    ASSERT_TRUE(mp_add_term(&env, &f, -1, em1) && mp_add_term(&env, &f, 1, em2) &&
                mp_add_term(&env, &f, -1, em3) && mp_add_term(&env, &f, 1, em4) &&
                mp_finish(&env, &f));
    ASSERT_TRUE(mp_add_term(&env, &qs[0], -1, e0) && mp_finish(&env, &qs[0]));
    ASSERT_TRUE(mp_add_term(&env, &qs[1], 1, e0) && mp_finish(&env, &qs[1]));
    ASSERT_TRUE(mp_add_term(&env, &qs[2], -1, e0) && mp_finish(&env, &qs[2]));
    ASSERT_TRUE(mp_add_term(&env, &qs[3], 1, e0) && mp_finish(&env, &qs[3]));
    u64 two = bi_from_i64(&env.pool, 2);
    ASSERT_TRUE(gb_check_ideal_mem(&env.ctx, &f, hs, qs, 4ULL, two) == 1ULL);
    ulong gb_len = 0ULL;
    ASSERT_TRUE(fmpz_mpoly_buchberger(&env.ctx, gb, &gb_len, hs, 4ULL, 32ULL) == 1ULL);
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &rem, &f, gb, gb_len) == 1ULL);
    ASSERT_TRUE(rem.length == 0ULL);

    /* 7b. Thales' Theorem via Hilbert Nullstellensatz (vars: x, y, r, t; nv = 3 -> 4):
       Hypothesis: g0 = x^2 + y^2 - r^2 = 0 (point (x,y) on circle of radius r).
       Conclusion: c = (x - r)*(x + r) + y^2 = x^2 + y^2 - r^2 (dot product of chords = 0).
       Cert in 4 vars (x,y,r,t): 1 = 1 * (1 - t*c) + t * g0! */
    fmpz_mpoly_t g_th[1], c_th, q_th[2];
    mp_init(&g_th[0], 3ULL); mp_init(&c_th, 3ULL);
    mp_init(&q_th[0], 4ULL); mp_init(&q_th[1], 4ULL);
    u32 tx2[3]={2,0,0}, ty2[3]={0,2,0}, tr2[3]={0,0,2};
    u32 q0[4]={0,0,0,0}, qt[4]={0,0,0,1};
    ASSERT_TRUE(mp_add_term(&env, &g_th[0], 1, tx2) && mp_add_term(&env, &g_th[0], 1, ty2) &&
                mp_add_term(&env, &g_th[0], -1, tr2) && mp_finish(&env, &g_th[0]));
    ASSERT_TRUE(mp_add_term(&env, &c_th, 1, tx2) && mp_add_term(&env, &c_th, 1, ty2) &&
                mp_add_term(&env, &c_th, -1, tr2) && mp_finish(&env, &c_th));
    ASSERT_TRUE(mp_add_term(&env, &q_th[0], 1, q0) && mp_finish(&env, &q_th[0]));
    ASSERT_TRUE(mp_add_term(&env, &q_th[1], 1, qt) && mp_finish(&env, &q_th[1]));
    ASSERT_TRUE(gb_check_nullstellensatz(&env.ctx, &c_th, g_th, q_th, 1ULL, BI_ONE) == 1ULL);
  }
  printf("[PASS 7/7] Automated geometry proving: Varignon + Thales Nullstellensatz (%.3f ms)\n",
         now_ms() - t0);

  /* === Test 8: Neon P0-1 Buchberger critical-pair completeness [yz-1, wx-y, w^2-z] === */
  t0 = now_ms();
  env_reset(&env);
  {
    /* Vars order: (w, x, y, z) -> indices (0, 1, 2, 3), lex w > x > y > z.
       g0 = yz - 1, g1 = wx - y, g2 = w^2 - z.
       Note: S(g1, g2) yields x*z - w*y -> w*y - x*z (idx 3), then S(g0, g3) yields w - x*z^2!
       Old i-outer loop skipped pair (0, 3) when i=1 had already passed 0! */
    fmpz_mpoly_t in_g[3], out_g[64], target, rem;
    for (int k = 0; k < 3; k++) mp_init(&in_g[k], 4ULL);
    mp_init(&target, 4ULL); mp_init(&rem, 4ULL);
    u32 eyz[4]={0,0,1,1}, e0[4]={0,0,0,0}, ewx[4]={1,1,0,0}, ey[4]={0,0,1,0};
    u32 ew2[4]={2,0,0,0}, ez[4]={0,0,0,1}, ew[4]={1,0,0,0}, exz2[4]={0,1,0,2};
    ASSERT_TRUE(mp_add_term(&env, &in_g[0], 1, eyz) && mp_add_term(&env, &in_g[0], -1, e0) &&
                mp_finish(&env, &in_g[0]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[1], 1, ewx) && mp_add_term(&env, &in_g[1], -1, ey) &&
                mp_finish(&env, &in_g[1]));
    ASSERT_TRUE(mp_add_term(&env, &in_g[2], 1, ew2) && mp_add_term(&env, &in_g[2], -1, ez) &&
                mp_finish(&env, &in_g[2]));
    ulong out_len = 0ULL;
    u64 rc = fmpz_mpoly_buchberger(&env.ctx, out_g, &out_len, in_g, 3ULL, 64ULL);
    ASSERT_TRUE(rc == 1ULL && out_len >= 4ULL);
    ASSERT_TRUE(verify_gb_criterion(&env, in_g, 3ULL, out_g, out_len, 4ULL));
    /* w - x*z^2 MUST reduce to 0 modulo the computed Groebner basis! */
    ASSERT_TRUE(mp_add_term(&env, &target, 1, ew) && mp_add_term(&env, &target, -1, exz2) &&
                mp_finish(&env, &target));
    ASSERT_TRUE(fmpz_mpoly_divrem_ideal_q(&env.ctx, (u64 *)0ULL, &rem, &target, out_g, out_len) == 1ULL);
    ASSERT_TRUE(rem.length == 0ULL);
    printf("[PASS 8/8] Neon P0-1 Buchberger [yz-1, wx-y, w^2-z] complete GB (%llu gens, %.3f ms)\n",
           (unsigned long long)out_len, now_ms() - t0);
  }

  env_free(&env);
  printf("ALL 8 GROEBNER / NULLSTELLENSATZ TESTS PASSED!\n");
  return 0;
}
"""

EMIT_GROEBNER_LEAN = r"""import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Flint.Src.Groebner

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Flint.Src.Groebner

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_gb_x64.lean <out.s>")
  let fns := (flintGroebnerMod.optInlinePolicy InlinePolicy.generic).fns
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns x86_64/Groebner: {e}")
  let asm := Driver.emitAsm (fun c => toATTAligned c ++ "\n") fns dirs
  IO.FS.writeFile outPath asm
  IO.println s!"emitted x86_64/Groebner ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--opt", default="-O2", help="Optimization flag (default: -O2)")
    ap.add_argument("--no-san", action="store_true", help="Disable sanitizers (for -O3 timing)")
    ap.add_argument("--bench-leanqbe", action="store_true",
                    help="Also compile flintGroebnerMod via LeanQbe x86-64 and compare vs GCC -O3")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="flint_gb_") as td:
        tdir = Path(td)
        (tdir / "c0_std_bignum.h").write_text(
            extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
            encoding="utf-8",
        )
        (tdir / "flint_types.h").write_text(
            extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
            encoding="utf-8",
        )
        (tdir / "flint_poly_types.h").write_text(
            extract_c0_str(FLINT_SRC / "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
            encoding="utf-8",
        )
        bn_prims = extract_bn_prims(LCNF_BN)
        bi_c = extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ")
        br_c = extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ")
        bn_c = (
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + bn_prims + "\n"
            + bi_c.replace('#include "c0_std_bignum.h"', "") + "\n"
            + br_c.replace('#include "c0_std_bignum.h"', "") + "\n"
        )
        mp_c = '#include "c0.h"\n' + extract_c0_str(
            FLINT_SRC / "FmpzMpoly.lean", "flint_c0! flintFmpzMpoly "
        ) + "\n"
        gb_c = '#include "c0.h"\n' + extract_c0_str(
            FLINT_SRC / "Groebner.lean", "flint_c0! flintGroebner "
        ) + "\n"

        flags = [
            "-std=c11",
            args.opt,
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wno-unused-but-set-variable",
            f"-I{C0_H}",
            f"-I{tdir}",
        ]
        bn_flags = ["-std=c11", args.opt, f"-I{C0_H}", f"-I{tdir}"]
        if not args.no_san:
            san = [
                "-fsanitize=undefined,address,signed-integer-overflow,shift",
                "-fno-sanitize-recover=all",
            ]
            flags += san
            bn_flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]

        objs = []
        bn_f = tdir / "bignum.c"
        bn_o = tdir / "bignum.o"
        bn_f.write_text(bn_c, encoding="utf-8")
        subprocess.run(["gcc", *bn_flags, "-c", str(bn_f), "-o", str(bn_o)], check=True)
        objs.append(str(bn_o))

        for name, content in [
            ("fmpz_mpoly.c", mp_c),
            ("groebner.c", gb_c),
            ("harness.c", HARNESS_C),
        ]:
            src_f = tdir / name
            obj_f = tdir / (name[:-2] + ".o")
            src_f.write_text(content, encoding="utf-8")
            subprocess.run(["gcc", *flags, "-c", str(src_f), "-o", str(obj_f)], check=True)
            objs.append(str(obj_f))
        exe = tdir / "test_groebner"
        link_flags = [] if args.no_san else ["-fsanitize=undefined,address"]
        subprocess.run(["gcc", *link_flags, *objs, "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)

        if args.bench_leanqbe:
            print("\n=== LeanQbe Native x86-64 vs GCC -O3 Benchmark ===")
            emit_lean = tdir / "emit_gb_x64.lean"
            asm_s = tdir / "groebner_x64.s"
            emit_lean.write_text(EMIT_GROEBNER_LEAN, encoding="utf-8")
            subprocess.run(
                ["lake", "env", "lean", "--run", str(emit_lean), str(asm_s)],
                cwd=str(ROOT), check=True,
            )
            h_o3 = tdir / "harness_o3.o"
            subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                 "-Wno-unused-but-set-variable", f"-I{C0_H}", f"-I{tdir}",
                 "-c", str(tdir / "harness.c"), "-o", str(h_o3)],
                check=True,
            )
            asm_o = tdir / "groebner_x64.o"
            subprocess.run(["gcc", "-c", str(asm_s), "-o", str(asm_o)], check=True)
            lq_exe = tdir / "test_groebner_leanqbe"
            subprocess.run(["gcc", str(asm_o), str(h_o3), "-o", str(lq_exe)], check=True)
            print("-- LeanQbe x86-64 --")
            subprocess.run([str(lq_exe)], check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
