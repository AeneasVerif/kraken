#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build & test a symbol-isolated static archive `libflint_valid_range.a` from
LeanQbe-verified FLINT C0 sources (`QqbarCert` + `Groebner`) plus the
`flint_valid_range` and `flint_solve` C11 runtimes.

Uses `ld -r` + `objcopy --keep-global-symbols` so ONLY the 10 public
`flint_vr_*` + `flint_solve_*` + `flint_nf_*` API entrypoints are globally
visible — guaranteeing ZERO symbol collision with
`BRep/runtime/brep_exact_core.c`'s own `br_*`/`bi_*` helpers!
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent


def detect_repo_root() -> Path:
    r = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        cwd=str(SCRIPT_DIR),
        capture_output=True,
        text=True,
    )
    if r.returncode == 0 and r.stdout.strip():
        return Path(r.stdout.strip())
    for p in SCRIPT_DIR.parents:
        if (p / "LeanQbe" / "T" / "Examples" / "Flint" / "Src").is_dir():
            return p
    return Path.cwd()

EXPORTED_SYMS = [
    "flint_vr_isolate_factors_i64",
    "flint_vr_isolate_poly_i64",
    "flint_vr_check_ideal_mem_i64",
    "flint_vr_buchberger_elim_i64",
    "flint_solve_system",
    "flint_solve_result_free",
    "flint_nf_join_primitive",
    "flint_nf_join_free",
    "flint_nf_eval_sign",
    "flint_solve_check_rur_cert",
]

SOLVE_C_SOURCES = [
    "flint_solve_nf.c",
    "flint_solve_gb.c",
    "flint_solve_rur.c",
    "flint_solve.c",
]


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


TEST_C = r"""
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include "flint_valid_range.h"

/* Deliberately define colliding symbols matching brep_exact_core.h to prove ZERO linker clash! */
int br_cmp(const void *a, const void *b) { return (a < b) ? -1 : (a > b); }
void br_add(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_sub(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_mul(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_div(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
int br_is_zero(const void *a) { return a == NULL; }

int main(void) {
  /* Use colliding stubs so linker retains them */
  assert(br_cmp((const void *)1, (const void *)2) == -1);
  assert(br_is_zero(NULL) == 1);
  br_add(NULL, NULL, NULL);
  br_sub(NULL, NULL, NULL);
  br_mul(NULL, NULL, NULL);
  br_div(NULL, NULL, NULL);

  /* Test 1: Multi-factor merge + dedup + close irrational roots:
   *   B0(p) = (p^2 - 2)           -> +-sqrt(2) ~= +-1.41421356
   *   B1(p) = (p^2 - 3)           -> +-sqrt(3) ~= +-1.73205081
   *   B2(p) = (2p - 3) * (p^2-2)  -> 3/2 = 1.5 AND duplicate +-sqrt(2)
   *   B3(p) = 1000000*p - 1500001 -> 1.500001 (1e-6 close to 1.5!)
   * Expected 6 strictly ascending roots:
   *   -sqrt(3) < -sqrt(2) < sqrt(2) < 3/2 < 1.500001 < sqrt(3)
   * and 7 strictly interleaving exact rational samples! */
  const int64_t f0[] = {-2, 0, 1};
  const int64_t f1[] = {-3, 0, 1};
  const int64_t f2[] = {6, -4, -3, 2}; /* (2p - 3)(p^2 - 2) = 2p^3 - 3p^2 - 4p + 6 */
  const int64_t f3[] = {-1500001, 1000000};
  const FlintVrPolyI64 facs[4] = {
    {f0, 2}, {f1, 2}, {f2, 3}, {f3, 1}
  };
  FlintVrRoot roots[16];
  FlintVrRat samples[17];
  FlintVrResult res = { roots, 16, 0, samples, 0 };
  int rc = flint_vr_isolate_factors_i64(facs, 4, &res);
  assert(rc == FLINT_VR_OK);
  assert(res.n_roots == 6);
  assert(res.n_samples == 7);

  /* Verify duplicate root factor masks: +-sqrt(2) hit BOTH f0 (bit 0) and f2 (bit 2) => 0x5 */
  assert(roots[0].factor_mask == (1ULL << 1)); /* -sqrt(3) */
  assert(roots[1].factor_mask == ((1ULL << 0) | (1ULL << 2))); /* -sqrt(2) */
  assert(roots[2].factor_mask == ((1ULL << 0) | (1ULL << 2))); /* +sqrt(2) */
  assert(roots[3].factor_mask == (1ULL << 2) && roots[3].is_exact_rat == 1);
  assert(roots[3].lo.exact_i64 == 1 && roots[3].lo.num == 3 && roots[3].lo.den == 2);
  assert(roots[4].factor_mask == (1ULL << 3) && roots[4].is_exact_rat == 1);
  assert(roots[4].lo.exact_i64 == 1 && roots[4].lo.num == 1500001 && roots[4].lo.den == 1000000);
  assert(roots[5].factor_mask == (1ULL << 1)); /* +sqrt(3) */

  /* Verify strict interleaving: samples[0] < lo_0 <= hi_0 < samples[1] < ... < samples[6] */
  for (size_t i = 0; i < res.n_roots; i++) {
    assert(samples[i].exact_i64 == 1);
    assert(samples[i].approx < roots[i].lo.approx);
    assert(roots[i].lo.approx <= roots[i].hi.approx);
    assert(roots[i].hi.approx < samples[i + 1].approx);
  }
  assert(samples[res.n_roots].exact_i64 == 1);
  printf("PASS Test 1 (multi-factor merge + dedup + 1e-6 separation): 6 roots, 7 exact samples\n");

  /* Test 2: Zero-root positive polynomial p^2 + 1 -> 0 roots, 1 sample (0/1) */
  const int64_t pos_p[] = {1, 0, 1};
  rc = flint_vr_isolate_poly_i64(pos_p, 2, &res);
  assert(rc == FLINT_VR_OK && res.n_roots == 0 && res.n_samples == 1);
  assert(samples[0].exact_i64 == 1 && samples[0].num == 0 && samples[0].den == 1);
  printf("PASS Test 2 (positive poly p^2+1): 0 roots, sample=0/1\n");

  /* Test 3: Buchberger elimination for 1D tangency border polynomial:
   * Circle x^2 + y^2 - 25 = 0 vs line x - p = 0 vs tangency Jacobian y = 0 -> B(p) = p^2 - 25! */
  const FlintVrTerm circ_t[] = {{1,{2,0,0,0}}, {1,{0,2,0,0}}, {-25,{0,0,0,0}}};
  const FlintVrTerm line_t[] = {{1,{1,0,0,0}}, {-1,{0,0,1,0}}};
  const FlintVrTerm tang_t[] = {{1,{0,1,0,0}}};
  const FlintVrMpolyI64 in_g[3] = {{circ_t, 3}, {line_t, 2}, {tang_t, 1}};
  int64_t uni[8] = {0};
  FlintVrGbInfo info;
  rc = flint_vr_buchberger_elim_i64(3, in_g, 3, NULL, uni, 7, &info);
  assert(rc == FLINT_VR_OK && info.is_unit_ideal == 0 && info.has_uni_poly == 1 && info.uni_deg == 2);
  /* Isolate extracted B(p) = p^2 - 25 -> exact roots {-5, +5} */
  rc = flint_vr_isolate_poly_i64(uni, info.uni_deg, &res);
  assert(rc == FLINT_VR_OK && res.n_roots == 2);
  assert(roots[0].lo.num == -5 && roots[0].lo.den == 1);
  assert(roots[1].lo.num ==  5 && roots[1].lo.den == 1);
  printf("PASS Test 3 (Buchberger lex elimination -> QqbarCert): B(p)=p^2-25 -> roots={-5,+5}\n");

  /* Test 4: L3 ideal disjointness certificate via flint_vr_check_ideal_mem_i64 */
  const FlintVrTerm s1_t[] = {{1,{2,0,0,0}}, {1,{0,2,0,0}}, {-9,{0,0,0,0}}};
  const FlintVrTerm s2_t[] = {{1,{2,0,0,0}}, {1,{0,2,0,0}}, {-25,{0,0,0,0}}};
  const FlintVrTerm one_t[] = {{1,{0,0,0,0}}};
  const FlintVrTerm m1_t[] = {{-1,{0,0,0,0}}};
  const FlintVrMpolyI64 gens4[2] = {{s1_t, 3}, {s2_t, 3}};
  const FlintVrMpolyI64 qs4[2] = {{one_t, 1}, {m1_t, 1}};
  const FlintVrMpolyI64 tgt4 = {one_t, 1};
  assert(flint_vr_check_ideal_mem_i64(3, &tgt4, gens4, qs4, 2, 16) == FLINT_VR_OK);
  assert(flint_vr_check_ideal_mem_i64(3, &tgt4, gens4, qs4, 2, 15) == FLINT_VR_REJECT);
  printf("PASS Test 4 (L3 ideal disjointness cert + tamper reject)\n");

  printf("=== ALL 4/4 FLINT_VR SYMBOL-ISOLATED TESTS PASSED (0 LINKER CLASHES) ===\n");
  return 0;
}
"""


TEST_RUR_NFP_DIRECT_C = r"""
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "c0.h"
#include "flint_qqbar_types.h"
#include "flint_solve.h"
#include "flint_solve_internal.h"

extern u64 leanqbe_brep_nfp_check_deg(const BrepNumFieldPrim *nf);
extern u64 leanqbe_brep_nfp_mul(FlintPolyCtx *ctx, const BrepNumFieldPrim *nf,
                                fmpq_poly_t *res, const fmpq_poly_t *a,
                                const fmpq_poly_t *b);
extern u64 leanqbe_brep_rur_check_ivt(FlintPolyCtx *ctx, const BrepRurField *nf);

static void init_env(FsEnv *e) {
  memset(e, 0, sizeof(*e));
  size_t pw = 256u * 1024u, ab = 2u * 1024u * 1024u, arbb = 1u * 1024u * 1024u;
  e->pool_mem = (u8 *)calloc(pw, 8u);
  e->arena_mem = (u8 *)calloc(ab, 1u);
  e->arb_mem = (u8 *)calloc(arbb, 1u);
  assert(e->pool_mem && e->arena_mem && e->arb_mem);
  assert(bi_pool_init(&e->pool, (u64 *)e->pool_mem, (u64)pw, 4096ULL) == 1ULL);
  e->arena.buf = e->arena_mem;
  e->arena.top = 0ULL;
  e->arena.cap = (u64)ab;
  e->poly.pool = &e->pool;
  e->poly.arena = &e->arena;
  e->arb.pool = &e->pool;
  e->arb.scratch = e->arb_mem;
  e->arb.scratch_cap = (u64)arbb;
  e->qctx.poly = &e->poly;
  e->qctx.arb = &e->arb;
}

static void free_env(FsEnv *e) {
  free(e->pool_mem);
  free(e->arena_mem);
  free(e->arb_mem);
  memset(e, 0, sizeof(*e));
}

static void mk_qpoly(FsEnv *e, fmpq_poly_t *p, const int64_t *cs, size_t len) {
  memset(p, 0, sizeof(*p));
  p->den = BI_ONE;
  assert(fmpq_poly_fit_length(&e->arena, p, (u64)len) == 1ULL);
  for (size_t i = 0; i < len; i++) {
    p->coeffs[i] = bi_from_i64(&e->pool, cs[i]);
    assert(p->coeffs[i] != BI_OOM);
  }
  p->length = (u64)len;
  assert(fmpq_poly_canonicalise(&e->pool, p) == 1ULL);
}

static void mk_zpoly(FsEnv *e, fmpz_poly_t *p, const int64_t *cs, size_t len) {
  memset(p, 0, sizeof(*p));
  assert(fmpz_poly_fit_length(&e->arena, p, (u64)len) == 1ULL);
  for (size_t i = 0; i < len; i++) {
    p->coeffs[i] = bi_from_i64(&e->pool, cs[i]);
    assert(p->coeffs[i] != BI_OOM);
  }
  p->length = (u64)len;
  fmpz_poly_normalise(p);
}

static void init_sqrt2_enc(FsEnv *e, acb_t *enc, const fmpz_poly_t *zmin) {
  BigRat lo, hi;
  assert(br_from_i64_pair(&e->pool, &lo, 7, 5) == 1ULL);
  assert(br_from_i64_pair(&e->pool, &hi, 3, 2) == 1ULL);
  arb_t alo, ahi;
  acb_zero(enc);
  assert(arb_set_fmpq(&e->arb, &alo, &lo, 128ULL) == 1ULL);
  assert(arb_set_fmpq(&e->arb, &ahi, &hi, 128ULL) == 1ULL);
  assert(qqbar_arb_hull(&e->arb, &enc->real, &alo, &ahi, 128ULL) == 1ULL);
  arb_zero(&enc->imag);
  assert(qqbar_refine_enclosure(&e->arb, enc, zmin, 128ULL) == 1ULL);
}

int main(void) {
  FsEnv env;
  init_env(&env);

  /* 1. Direct live verified calls to leanqbe_brep_nfp_d5_inv & leanqbe_brep_nfp_d5_sgn
   *    on REDUCIBLE field M(z) = (z^2 - 2)(z^2 - 3) = z^4 - 5z^2 + 6 at theta = +sqrt(2)! */
  const int64_t m_red[] = {6, 0, -5, 0, 1};
  BrepNumFieldPrim nfp;
  memset(&nfp, 0, sizeof(nfp));
  mk_qpoly(&env, &nfp.min_poly, m_red, 5u);
  mk_zpoly(&env, &nfp.theta.poly, m_red, 5u);
  init_sqrt2_enc(&env, &nfp.theta.enclosure, &nfp.theta.poly);
  nfp.deg = 4ULL;
  assert(leanqbe_brep_nfp_check_deg(&nfp) == 1ULL);

  /* a0(z) = z^2 - 2 vanishes at theta = sqrt(2): D5 sgn == 0, D5 inv == ZERO_DIV (3)! */
  const int64_t p_m2[] = {-2, 0, 1};
  const int64_t p_m3[] = {-3, 0, 1};
  const int64_t p_m1[] = {-1, 0, 1};
  fmpq_poly_t a0, a1, a2, inv_res, prod_res;
  mk_qpoly(&env, &a0, p_m2, 3u);
  mk_qpoly(&env, &a1, p_m3, 3u);
  mk_qpoly(&env, &a2, p_m1, 3u);
  memset(&inv_res, 0, sizeof(inv_res)); inv_res.den = BI_ONE;
  memset(&prod_res, 0, sizeof(prod_res)); prod_res.den = BI_ONE;

  i64 sgn = 99;
  assert(leanqbe_brep_nfp_d5_sgn(&env.qctx, &nfp, &sgn, &a0, 512ULL) == BREP_NFP_OK);
  assert(sgn == 0);
  assert(leanqbe_brep_nfp_d5_sgn(&env.qctx, &nfp, &sgn, &a1, 512ULL) == BREP_NFP_OK);
  assert(sgn == -1);
  assert(leanqbe_brep_nfp_d5_sgn(&env.qctx, &nfp, &sgn, &a2, 512ULL) == BREP_NFP_OK);
  assert(sgn == 1);

  /* D5 dynamic-splitting inverse: inv(z^2 - 2) -> ZERO_DIV; inv(z^2 - 3) -> -1! */
  assert(leanqbe_brep_nfp_d5_inv(&env.qctx, &nfp, &inv_res, &a0, 512ULL) == BREP_NFP_ERR_ZERO_DIV);
  assert(leanqbe_brep_nfp_d5_inv(&env.qctx, &nfp, &inv_res, &a1, 512ULL) == BREP_NFP_OK);
  /* Verify (z^2 - 3) * inv_res - 1 == 0 at theta via verified mul + D5 sgn! */
  assert(leanqbe_brep_nfp_mul(&env.poly, &nfp, &prod_res, &a1, &inv_res) == BREP_NFP_OK);
  const int64_t p_one[] = {1};
  fmpq_poly_t one_p, diff_p;
  mk_qpoly(&env, &one_p, p_one, 1u);
  memset(&diff_p, 0, sizeof(diff_p)); diff_p.den = BI_ONE;
  assert(fmpq_poly_sub(&env.poly, &diff_p, &prod_res, &one_p) == 1ULL);
  assert(leanqbe_brep_nfp_d5_sgn(&env.qctx, &nfp, &sgn, &diff_p, 512ULL) == BREP_NFP_OK);
  assert(sgn == 0);

  /* 2. Irreducible Q(sqrt(2)): inv(z + 1) == z - 1, verified (z+1)*inv == 1 mod (z^2-2)! */
  BrepNumFieldPrim nfp2;
  memset(&nfp2, 0, sizeof(nfp2));
  mk_qpoly(&env, &nfp2.min_poly, p_m2, 3u);
  mk_zpoly(&env, &nfp2.theta.poly, p_m2, 3u);
  init_sqrt2_enc(&env, &nfp2.theta.enclosure, &nfp2.theta.poly);
  nfp2.deg = 2ULL;
  const int64_t p_zp1[] = {1, 1};
  fmpq_poly_t zp1;
  mk_qpoly(&env, &zp1, p_zp1, 2u);
  memset(&inv_res, 0, sizeof(inv_res)); inv_res.den = BI_ONE;
  assert(leanqbe_brep_nfp_d5_inv(&env.qctx, &nfp2, &inv_res, &zp1, 512ULL) == BREP_NFP_OK);
  memset(&prod_res, 0, sizeof(prod_res)); prod_res.den = BI_ONE;
  assert(leanqbe_brep_nfp_mul(&env.poly, &nfp2, &prod_res, &zp1, &inv_res) == BREP_NFP_OK);
  assert(prod_res.length == 1ULL && bi_cmp(&env.pool, prod_res.coeffs[0], BI_ONE) == 0 &&
         bi_cmp(&env.pool, prod_res.den, BI_ONE) == 0);

  /* 3. Direct live verified call to leanqbe_brep_rur_check_root:
   *    System: x^2 - 2 = 0, x > 0 over Q(theta) with M(z) = z^2 - 2, [7/5, 3/2], h_0(z) = z! */
  BrepRurField rnf;
  memset(&rnf, 0, sizeof(rnf));
  rnf.min_poly = nfp2.min_poly;
  rnf.theta = nfp2.theta;
  assert(br_from_i64_pair(&env.pool, &rnf.lo, 7, 5) == 1ULL);
  assert(br_from_i64_pair(&env.pool, &rnf.hi, 3, 2) == 1ULL);
  rnf.deg = 2ULL;
  assert(leanqbe_brep_rur_check_ivt(&env.poly, &rnf) == BREP_RUR_OK);

  const int64_t p_z[] = {0, 1};
  fmpq_poly_t coord_x;
  mk_qpoly(&env, &coord_x, p_z, 2u);
  BrepRurVarPow vp_x2 = {0ULL, 2ULL};
  BrepRurVarPow vp_x1 = {0ULL, 1ULL};
  BigRat c_pos1, c_neg2, c_neg1;
  assert(br_from_i64(&env.pool, &c_pos1, 1) == 1ULL);
  assert(br_from_i64(&env.pool, &c_neg2, -2) == 1ULL);
  assert(br_from_i64(&env.pool, &c_neg1, -1) == 1ULL);

  BrepRurTerm eq_terms[2] = {{c_pos1, &vp_x2, 1ULL}, {c_neg2, NULL, 0ULL}};
  BrepRurPoly eqs[1] = {{eq_terms, 2ULL}};
  BrepRurTerm iq_pos[1] = {{c_pos1, &vp_x1, 1ULL}};
  BrepRurTerm iq_neg[1] = {{c_neg1, &vp_x1, 1ULL}};
  BrepRurIneq ineq_ok[1] = {{{iq_pos, 1ULL}, BREP_RUR_INEQ_GT}};
  BrepRurIneq ineq_bad[1] = {{{iq_neg, 1ULL}, BREP_RUR_INEQ_GT}};

  BrepRurCert cert_ok = {eqs, 1ULL, ineq_ok, 1ULL, &coord_x, 1ULL};
  assert(leanqbe_brep_rur_check_root(&env.qctx, &rnf, &cert_ok, 512ULL) == BREP_RUR_OK);

  /* Tamper 1: violated inequality (-x > 0) -> BREP_RUR_REJECT */
  BrepRurCert cert_bad_iq = {eqs, 1ULL, ineq_bad, 1ULL, &coord_x, 1ULL};
  assert(leanqbe_brep_rur_check_root(&env.qctx, &rnf, &cert_bad_iq, 512ULL) == BREP_RUR_REJECT);

  /* Tamper 2: tampered equation x^2 - 1 = 0 -> BREP_RUR_REJECT */
  BrepRurTerm eq_bad_terms[2] = {{c_pos1, &vp_x2, 1ULL}, {c_neg1, NULL, 0ULL}};
  BrepRurPoly eq_bad[1] = {{eq_bad_terms, 2ULL}};
  BrepRurCert cert_bad_eq = {eq_bad, 1ULL, ineq_ok, 1ULL, &coord_x, 1ULL};
  assert(leanqbe_brep_rur_check_root(&env.qctx, &rnf, &cert_bad_eq, 512ULL) == BREP_RUR_REJECT);

  /* Tamper 3: broken IVT bracket [2, 3] -> BREP_RUR_REJECT */
  BrepRurField rnf_bad = rnf;
  assert(br_from_i64(&env.pool, &rnf_bad.lo, 2) == 1ULL);
  assert(br_from_i64(&env.pool, &rnf_bad.hi, 3) == 1ULL);
  assert(leanqbe_brep_rur_check_root(&env.qctx, &rnf_bad, &cert_ok, 512ULL) == BREP_RUR_REJECT);

  /* Also call libflint_valid_range.a entrypoint in same binary to prove ZERO clash! */
  const int64_t poly2[] = {-2, 0, 1};
  FlintVrRoot vro[4];
  FlintVrRat vsa[5];
  FlintVrResult vres = {vro, 4, 0, vsa, 0};
  assert(flint_vr_isolate_poly_i64(poly2, 2, &vres) == FLINT_VR_OK && vres.n_roots == 2);

  free_env(&env);
  printf("PASS Direct Verified x86-64 NativeBRepRurNfp "
         "(brep_nfp_d5_inv/sgn D5 split + brep_rur_check_root accept & 3/3 tamper rejects)\n");
  return 0;
}
"""


def resolve_rur_nfp_obj(explicit: Path | None) -> Path | None:
    if explicit is not None:
        if not explicit.is_file():
            raise RuntimeError(f"Missing --rur-nfp-obj file: {explicit}")
        if platform.machine().lower() not in ("x86_64", "amd64"):
            raise RuntimeError(
                f"--rur-nfp-obj requires x86_64 host, got {platform.machine()}"
            )
        return explicit
    env_p = os.environ.get("BREP_RUR_NFP_OBJ", "").strip()
    if env_p:
        p = Path(env_p)
        if not p.is_file():
            raise RuntimeError(f"BREP_RUR_NFP_OBJ points to nonexistent file: {p}")
        if platform.machine().lower() not in ("x86_64", "amd64"):
            raise RuntimeError(
                f"BREP_RUR_NFP_OBJ requires x86_64 host, got {platform.machine()}"
            )
        return p
    return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", type=Path, default=None)
    ap.add_argument("--out-archive", type=Path, default=Path("/tmp/libflint_valid_range.a"))
    ap.add_argument("--opt-level", default="2", choices=["0", "1", "2", "3"])
    ap.add_argument("--rur-nfp-obj", type=Path, default=None,
                    help="Explicit kernel-verified NativeBRepRurNfp x86-64 .o to link into archive")
    ap.add_argument("--san", action="store_true", help="Build and run with UBSan+ASan+LSan")
    ap.add_argument("--test", action="store_true", help="Compile & run symbol-collision + solve tests")
    ap.add_argument("--test-solve", action="store_true", help="Compile & run test_flint_solve.c")
    args = ap.parse_args()

    repo_root = args.repo_root if args.repo_root is not None else detect_repo_root()
    rur_nfp_obj = resolve_rur_nfp_obj(args.rur_nfp_obj)
    opt_flag = f"-O{args.opt_level}"
    flint_src = repo_root / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
    bignum_src = repo_root / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
    lcnf_bn = repo_root / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
    c0_h = repo_root / "LeanQbe" / "T" / "Frontend" / "C0"

    with tempfile.TemporaryDirectory(prefix="flint_vr_") as tmp:
        td = Path(tmp)
        headers = [
            ("c0_std_bignum.h", bignum_src / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
            ("flint_types.h", flint_src / "Header.lean", 'c0_header! "flint_types.h" '),
            ("flint_poly_types.h", flint_src / "PolyHeader.lean",
             'c0_header! "flint_poly_types.h" '),
            ("flint_arb_types.h", flint_src / "ArbHeader.lean",
             'c0_header! "flint_arb_types.h" '),
            ("flint_qqbar_types.h", flint_src / "QqbarHeader.lean",
             'c0_header! "flint_qqbar_types.h" '),
        ]
        for hname, path, marker in headers:
            (td / hname).write_text(extract_c0_str(path, marker), encoding="utf-8")

        bn_c = td / "bignum.c"
        bn_c.write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + extract_bn_prims(lcnf_bn) + "\n"
            + extract_c0_str(bignum_src / "BigInt.lean", "bi_c0! biCore ").replace(
                '#include "c0_std_bignum.h"', ""
            ) + "\n"
            + extract_c0_str(bignum_src / "BigRat.lean", "br_c0! brCore ").replace(
                '#include "c0_std_bignum.h"', ""
            ) + "\n",
            encoding="utf-8",
        )

        san_flags = [
            "-fsanitize=undefined,address,signed-integer-overflow,shift",
            "-fno-sanitize-recover=all",
        ] if args.san else []
        strict_flags = [
            "-std=c11", opt_flag,
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            *san_flags,
            f"-I{c0_h}", f"-I{td}", f"-I{SCRIPT_DIR}",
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
            ("Groebner", "flint_c0! flintGroebner "),
            ("Qqbar", "flint_c0! flintQqbar "),
            ("QqbarRoots", "flint_c0! flintQqbarRoots "),
            ("QqbarCert", "flint_c0! flintQqbarCert "),
        ]
        objs: list[str] = []
        for unit, marker in flint_units:
            cf = td / f"{unit}.c"
            obj = td / f"{unit}.o"
            cf.write_text(
                '#include "c0.h"\n' + extract_c0_str(flint_src / f"{unit}.lean", marker) + "\n",
                encoding="utf-8",
            )
            subprocess.run(["gcc", *strict_flags, "-c", str(cf), "-o", str(obj)], check=True)
            objs.append(str(obj))

        bn_obj = td / "bignum.o"
        bn_san = ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"] if args.san else []
        subprocess.run(
            ["gcc", "-std=c11", opt_flag, *bn_san, f"-I{c0_h}", f"-I{td}",
             "-c", str(bn_c), "-o", str(bn_obj)],
            check=True,
        )
        objs.append(str(bn_obj))

        vr_obj = td / "flint_valid_range.o"
        subprocess.run(
            ["gcc", *strict_flags, "-c", str(SCRIPT_DIR / "flint_valid_range.c"), "-o", str(vr_obj)],
            check=True,
        )
        objs.append(str(vr_obj))

        solve_flags = [
            "-std=c11", opt_flag,
            "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            *(["-DFLINT_SOLVE_LINK_VERIFIED_RUR_X64"] if rur_nfp_obj is not None else []),
            *san_flags,
            f"-I{c0_h}", f"-I{td}", f"-I{SCRIPT_DIR}",
        ]
        for src_name in SOLVE_C_SOURCES:
            sobj = td / f"{Path(src_name).stem}.o"
            subprocess.run(
                ["gcc", *solve_flags, "-c", str(SCRIPT_DIR / src_name), "-o", str(sobj)],
                check=True,
            )
            objs.append(str(sobj))
        if rur_nfp_obj is not None:
            objs.append(str(rur_nfp_obj))
            print(f"Linking kernel-verified NativeBRepRurNfp x86-64 object: {rur_nfp_obj}")

        # Relocatable link + hide every internal symbol except the 10 public entrypoints!
        merged_o = td / "flint_vr_merged.o"
        isolated_o = td / "flint_vr_isolated.o"
        keep_file = td / "keep_syms.txt"
        keep_file.write_text("\n".join(EXPORTED_SYMS) + "\n", encoding="utf-8")
        subprocess.run(["ld", "-r", *objs, "-o", str(merged_o)], check=True)
        subprocess.run(
            ["objcopy", f"--keep-global-symbols={keep_file}", str(merged_o), str(isolated_o)],
            check=True,
        )

        # Verify exported defined symbols are STRICTLY the 10 expected entrypoints
        nm_out = subprocess.run(
            ["nm", "--defined-only", "-g", str(isolated_o)],
            capture_output=True, text=True, check=True,
        ).stdout
        exported = [line.split()[-1] for line in nm_out.splitlines() if line.strip()]
        print(f"Exported defined symbols ({len(exported)}): {exported}")
        bad = [s for s in exported if s not in EXPORTED_SYMS and not s.startswith("__asan") and not s.startswith("__ubsan")]
        missing = [s for s in EXPORTED_SYMS if s not in exported]
        if bad or missing:
            raise RuntimeError(f"Exported symbol mismatch: leaked={bad}, missing={missing}")

        if args.out_archive.exists():
            args.out_archive.unlink()
        subprocess.run(["ar", "rcs", str(args.out_archive), str(isolated_o)], check=True)
        print(f"Built symbol-isolated archive: {args.out_archive}")

        if args.test:
            tf = td / "test_vr.c"
            tf.write_text(TEST_C, encoding="utf-8")
            texe = td / "test_vr"
            subprocess.run(
                ["gcc", "-std=c11", opt_flag, "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                 *san_flags, f"-I{SCRIPT_DIR}", str(tf), str(args.out_archive), "-lm",
                 "-o", str(texe)],
                check=True,
            )
            subprocess.run([str(texe)], check=True)

        solve_test_src = SCRIPT_DIR.parent / "test" / "test_flint_solve.c"
        if args.test_solve or (args.test and solve_test_src.is_file()):
            if not solve_test_src.is_file():
                raise RuntimeError(f"Missing solve test file: {solve_test_src}")
            sexe = td / "test_flint_solve"
            subprocess.run(
                ["gcc", "-std=c11", opt_flag, "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                 *san_flags, f"-I{SCRIPT_DIR}", str(solve_test_src), str(args.out_archive), "-lm",
                 "-o", str(sexe)],
                check=True,
            )
            subprocess.run([str(sexe)], check=True)

        if rur_nfp_obj is not None and (args.test or args.test_solve):
            df = td / "test_rur_nfp_direct.c"
            df.write_text(TEST_RUR_NFP_DIRECT_C, encoding="utf-8")
            dexe = td / "test_rur_nfp_direct"
            helper_objs = [
                str(td / f"{u}.o")
                for u in ("Mag", "Arf", "Arb", "Acb", "FmpzPoly", "FmpqPoly", "Qqbar")
            ] + [str(bn_obj)]
            subprocess.run(
                ["gcc", "-std=c11", opt_flag, "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                 "-DFLINT_SOLVE_LINK_VERIFIED_RUR_X64", *san_flags,
                 f"-I{c0_h}", f"-I{td}", f"-I{SCRIPT_DIR}",
                 str(df), *helper_objs, str(rur_nfp_obj), str(args.out_archive), "-lm",
                 "-o", str(dexe)],
                check=True,
            )
            subprocess.run([str(dexe)], check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
