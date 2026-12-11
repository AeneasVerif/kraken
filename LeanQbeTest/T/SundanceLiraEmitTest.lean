/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Legal
import LeanQbe.T.PrintC
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Examples.Sundance.Src.LiraTableau
import LeanQbe.T.Examples.Sundance.Src.LraSimplex
import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
import LeanQbe.T.Examples.Sundance.Src.Driver
import LeanQbe.T.Examples.Sundance.Tactic.Encode
import LeanQbe.T.Examples.Sundance.Tactic.Extends
import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import Lean.Elab.Command
meta import LeanQbe.T.Legal
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbe.T.Examples.Sundance.Src.Driver
meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
meta import LeanQbe.T.Examples.Sundance.Tactic.Extends
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `SundanceLiraEmitTest`: `LiraSmt2` & `NopCombine` Certified Emitter Parity (`CheckCoreExt` + ASan)

M6 leaf test (`rdeps == 0`, private imports only, `0` Hub imports, `0` X64/Arm64 imports)
verifying end-to-end `LiraSmt2` and `NopCombine` certified UNSAT
(`cpc_check_sundance_core_bytes == 1` with ZERO solver-injected `PROB.ASSERTS`) and validated SAT
(`sundance_validate_model_bytes == 1` on unmodified `PROB`) across `InterpVM` and `PrintC`
(`-fsanitize=address,undefined`) with bit-exact `"SUND"` output parity:
1. Verified `CheckCoreExt` rules: `SUB_ART` (`BOOL_TRUE`/`NOT(BOOL_FALSE)`), `SUB_CC` reflexivity &
   binary UF congruence, 2-ary `DISTINCT` (`SUB_CC` + `PUSH`/`SUB_CC`/`POP`/`CNF_IMP_POS`),
   `SUB_LFK` constant comparisons & `¬(x=y)∨¬(x<y)` exclusion, duplicate hash-consed `>= 2^52`
   bignum cancellation (`lira_bignum_dup_unsat`), and `NopCombine` `QF_AUFLIA` certified UNSAT.
2. Validated SAT models (`LRMD` & `UFMD` `kind = 5` on exact unmodified `PROB`): bignum scalar
   multiplication, `3`-ary UF, `usort` `ite`, and arithmetic `ite`/`abs`/`is_int`.
3. Fail-closed `UNKNOWN (0)` on UNSAT formulas requiring rules not yet in `CheckCoreExt`
   (non-Bool `ite`/`abs`, `is_int`/`to_int`, `>= 2^52` bignum arithmetic sums, `arity > 2` UF
   congruence, `usort` `ite`): ZERO forged `PROB.ASSERTS` permitted!
4. `by sundance` `Goal.addIntTri` invariant: binary UF goals preserve `probExtends p q == true`
   with zero added assertions, while ternary UF goals fail closed to `UNKNOWN (0)`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceLiraEmitTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2
open LeanQbe.T.Examples.Sundance.Src.Driver

-- 1. Architecture-isolation guard: leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceLiraEmitTest leaked arch imports: {arch.toList}"

-- 2. Structural, ABI, Multi-Target IL Legality & PrintC Guards
#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceSolverMod.checkAcyclic == true
#guard sundanceSolverMod.externs.isEmpty
#guard sundanceSolverMod.exits.isEmpty
#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  (liraTableauFns ++ lraSimplexFns ++ liraBbFns ++ farkasEmitFns ++ liraSmt2Fns).all fun f =>
    f.body.isLegal t
#guard (PrintC.ppTModule sundanceSolverMod).isOk
#guard (PrintC.ppTHeader sundanceSolverMod).isOk

-- 3. Strict `<= std3` Axiom Audit
meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``liraTableauFns_wf
    , ``lraSimplexFns_wf
    , ``liraBbFns_wf
    , ``farkasEmitFns_wf
    , ``sundanceLiraCoreMod_wf
    , ``liraSmt2Fns_wf
    , ``sundanceLiraFullMod_wf
    , ``sundanceDriverFns_wf
    , ``sundanceSolverMod_wf
    ]

private def rdU32Le (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private def mkSrts : List LeanQbe.T.Examples.Sundance.Tactic.Srt → Nat →
    Lean.RArray LeanQbe.T.Examples.Sundance.Tactic.Srt
  | [], _ => .leaf .bool
  | [s], _ => .leaf s
  | s :: ss, i => .branch (i + 1) (.leaf s) (mkSrts ss (i + 1))

private def asanDriverMainC : String := "
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include \"sundance_solver_c0.h\"

static uint32_t rd32(const uint8_t *p, size_t off) {
  return (uint32_t)p[off] | ((uint32_t)p[off + 1] << 8) |
         ((uint32_t)p[off + 2] << 16) | ((uint32_t)p[off + 3] << 24);
}

static int run_r66_bounds(void) {
  size_t psz = 4u * 1024u * 1024u;
  uint8_t *pool = (uint8_t *)calloc(1, psz);
  if (!pool) return 2;
  /* P1-1: >= 65 shared/vmap vars hitting a 2-edge ORD1 conflict */
  uint64_t ctx = sundance_lira_ctx_new(
    (uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 1024u, 10000u);
  if (ctx == 0ULL) { free(pool); return 3; }
  for (uint32_t i = 0u; i < 72u; i++) {
    uint32_t v = sundance_lira_add_var(ctx, 1u, 100u + i, 0u);
    if (v != i) { free(pool); return 4; }
    if (i >= 2u) sundance_lira_mark_var_vmap(ctx, v);
  }
  uint32_t vs0[2] = {0u, 1u}; int64_t cs0[2] = {1, -1};
  uint32_t vs1[2] = {1u, 0u}; int64_t cs1[2] = {1, -1};
  uint32_t h0 = sundance_lira_add_hyp_i64(ctx, 0u, 1ULL,
    (uint64_t)(uintptr_t)vs0, (uint64_t)(uintptr_t)cs0, 2u);
  uint32_t h1 = sundance_lira_add_hyp_i64(ctx, 0u, 0ULL,
    (uint64_t)(uintptr_t)vs1, (uint64_t)(uintptr_t)cs1, 2u);
  sundance_lira_set_hyp_meta(ctx, h0, 1, 500u);
  sundance_lira_set_hyp_meta(ctx, h1, 2, 501u);
  sundance_lira_assert_hyp(ctx, h0);
  sundance_lira_assert_hyp(ctx, h1);
  if (sundance_lira_check_lra(ctx) != 20ULL) { free(pool); return 5; }
  uint8_t wbuf[8192];
  uint64_t wlen = sundance_lira_emit_witness(ctx, (uint64_t)(uintptr_t)wbuf, sizeof(wbuf), 1u);
  if (wlen < 40ULL || rd32(wbuf, 0) != 1u ||
      rd32(wbuf, 24) != 0x3144524Fu || rd32(wbuf, 28) != 72u) {
    free(pool); return 6;
  }
  /* P2-1: 64-entry conflict (== cap_conf) with cap_hyps == 128 must fail closed */
  memset(pool, 0, psz);
  ctx = sundance_lira_ctx_new((uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 1024u, 20000u);
  if (ctx == 0ULL) { free(pool); return 7; }
  for (uint32_t i = 0u; i < 64u; i++) {
    if (sundance_lira_add_var(ctx, 1u, 10u + i, 0u) != i) { free(pool); return 8; }
  }
  for (uint32_t i = 0u; i < 64u; i++) {
    uint32_t vs[2] = {i, (i + 1u) & 63u};
    int64_t cs[2] = {1, -1};
    uint64_t c0 = (i == 63u) ? 1ULL : 0ULL;
    uint32_t h = sundance_lira_add_hyp_i64(ctx, 0u, c0,
      (uint64_t)(uintptr_t)vs, (uint64_t)(uintptr_t)cs, 2u);
    sundance_lira_set_hyp_meta(ctx, h, (int32_t)(i + 1u), 300u + i);
    sundance_lira_assert_hyp(ctx, h);
  }
  uint32_t vst[1] = {0u}; int64_t cst[1] = {1};
  uint32_t ht = sundance_lira_add_hyp_i64(ctx, 0u, 0ULL,
    (uint64_t)(uintptr_t)vst, (uint64_t)(uintptr_t)cst, 1u);
  sundance_lira_set_hyp_meta(ctx, ht, 65, 400u);
  if (sundance_lira_check_lra(ctx) != 20ULL) { free(pool); return 9; }
  if (sundance_lira_subst_conf_taut(ctx, ht) != 0u) { free(pool); return 10; }
  /* P2-2: u32-wrapping cl_len sum in sundance_lira_close_cpcp_lrat fails closed */
  memset(pool, 0, psz);
  uint64_t heap = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)psz);
  if (heap == 0ULL) { free(pool); return 11; }
  uint32_t cl_off[2] = {0u, 0u}, cl_len[2] = {0x80000000u, 0x80000000u};
  struct {
    const uint32_t *a, *b, *c; const int32_t *d; const uint32_t *e; const uint8_t *f;
    uint32_t g, h, i, j, k, l;
  } req;
  memset(&req, 0, sizeof(req));
  req.b = cl_off; req.c = cl_len; req.h = 2u; req.i = 2u;
  uint8_t obuf[128];
  if (sundance_lira_close_cpcp_lrat(heap, (uint64_t)(uintptr_t)&req,
        (uint64_t)(uintptr_t)obuf, sizeof(obuf)) != 0ULL) {
    free(pool); return 12;
  }
  free(pool);
  return 0;
}

static int64_t rd64s(const uint8_t *p, size_t off) {
  uint64_t lo = (uint64_t)rd32(p, off);
  uint64_t hi = (uint64_t)rd32(p, off + 4);
  return (int64_t)(lo | (hi << 32));
}

static int run_idl_fast_bounds(void) {
  size_t psz = 8u * 1024u * 1024u;
  uint8_t *pool = (uint8_t *)calloc(1, psz);
  if (!pool) return 20;
  /* 1. Elementary cycle extraction + unit-weight LFK1 + push/backtrack + NO eq discovery */
  uint64_t ctx = sundance_lira_ctx_new(
    (uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 1024u, 20000u);
  if (ctx == 0ULL) { free(pool); return 21; }
  uint32_t x[6];
  for (uint32_t i = 0u; i < 6u; i++) {
    x[i] = sundance_lira_add_var(ctx, 1u, 200u + i, 1u);
    if (x[i] != i) { free(pool); return 22; }
  }
  /* Unary x0 <= -3, binary x1 - x0 <= 2, equality x2 - x1 = 0, stem x4 - x2 <= 50,
     branch x5 >= 10 (-x5 + 10 <= 0), chord x3 - x2 <= 4 */
  uint32_t u0[1] = {x[0]}; int64_t c_pos[1] = {1}; int64_t c_neg[1] = {-1};
  uint32_t p10[2] = {x[1], x[0]}; int64_t d2[2] = {1, -1};
  uint32_t p21[2] = {x[2], x[1]};
  uint32_t p42[2] = {x[4], x[2]};
  uint32_t u5[1]  = {x[5]};
  uint32_t p32[2] = {x[3], x[2]};
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, 3ULL, (uint64_t)(uintptr_t)u0, (uint64_t)(uintptr_t)c_pos, 1u));
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-2LL), (uint64_t)(uintptr_t)p10, (uint64_t)(uintptr_t)d2, 2u));
  sundance_lira_push(ctx);
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 2u, 0ULL, (uint64_t)(uintptr_t)p21, (uint64_t)(uintptr_t)d2, 2u));
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-50LL), (uint64_t)(uintptr_t)p42, (uint64_t)(uintptr_t)d2, 2u));
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, 10ULL, (uint64_t)(uintptr_t)u5, (uint64_t)(uintptr_t)c_neg, 1u));
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-4LL), (uint64_t)(uintptr_t)p32, (uint64_t)(uintptr_t)d2, 2u));
  if (sundance_lira_check_lira(ctx) != 10ULL) { free(pool); return 23; }
  int64_t nd[6][2];
  for (uint32_t i = 0u; i < 6u; i++) {
    if (sundance_lira_get_model_i64(ctx, x[i], (uint64_t)(uintptr_t)nd[i]) != 1u ||
        nd[i][1] != 1) { free(pool); return 24; }
  }
  if (!(nd[0][0] <= -3 && nd[1][0] - nd[0][0] <= 2 && nd[2][0] == nd[1][0] &&
        nd[4][0] - nd[2][0] <= 50 && nd[5][0] >= 10 && nd[3][0] - nd[2][0] <= 4)) {
    free(pool); return 25;
  }
  if (sundance_lira_no_implied_eq(ctx, x[1], x[2]) != 1u) { free(pool); return 26; }
  /* Push cycle-closing unary bound -x3 + 0 <= 0 (x3 >= 0 vs x3 <= x2+4 = x1+4 <= x0+6 <= 3: SAT,
     then -x3 + 4 <= 0 => x3 >= 4: UNSAT elementary 4-edge cycle excluding x4 & x5!) */
  sundance_lira_push(ctx);
  uint32_t u3[1] = {x[3]};
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, 4ULL, (uint64_t)(uintptr_t)u3, (uint64_t)(uintptr_t)c_neg, 1u));
  if (sundance_lira_check_lira(ctx) != 20ULL) { free(pool); return 27; }
  uint8_t wbuf[8192];
  uint64_t wlen = sundance_lira_emit_witness(ctx, (uint64_t)(uintptr_t)wbuf, sizeof(wbuf), 0u);
  if (wlen < 48ULL || rd32(wbuf, 0) != 2u || rd32(wbuf, 12) != 1u ||
      rd32(wbuf, 24) != 0x314B464Cu) { free(pool); return 28; }
  uint32_t plen = rd32(wbuf, 16);
  uint32_t n_out = rd32(wbuf, 32);
  /* Elementary cycle has 5 constraints (x0<=-3, x1-x0<=2, x2-x1=0, x3-x2<=4, -x3<=-4) + 1 homog */
  if (n_out != 6u) { free(pool); return 29; }
  for (uint32_t k = 0u; k + 1u < n_out; k++) {
    int64_t wk = rd64s(wbuf, 24u + plen + 16u + k * 8u);
    if (wk != 1LL && wk != -1LL) { free(pool); return 30; }
  }
  sundance_lira_backtrack(ctx, 1u);
  if (sundance_lira_check_lira(ctx) != 10ULL) { free(pool); return 31; }

  /* 2. Mid-SPFA >10^17 cumulative distance chain -> level-preserving LiraTableau fallback */
  memset(pool, 0, psz);
  ctx = sundance_lira_ctx_new((uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 1024u, 30000u);
  if (ctx == 0ULL) { free(pool); return 32; }
  for (uint32_t i = 0u; i <= 105u; i++) {
    if (sundance_lira_add_var(ctx, 1u, 300u + i, 0u) != i) { free(pool); return 33; }
  }
  uint32_t z0[1] = {0u};
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 2u, 0ULL, (uint64_t)(uintptr_t)z0, (uint64_t)(uintptr_t)c_pos, 1u));
  for (uint32_t i = 0u; i < 105u; i++) {
    if (i == 40u || i == 80u) sundance_lira_push(ctx);
    uint32_t pi[2] = {i + 1u, i};
    sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
      ctx, 0u, 1000000000000000ULL, (uint64_t)(uintptr_t)pi, (uint64_t)(uintptr_t)d2, 2u));
  }
  if (sundance_lira_check_lira(ctx) != 10ULL) { free(pool); return 34; }
  int64_t end_nd[2] = {0, 0};
  if (sundance_lira_get_model_i64(ctx, 105u, (uint64_t)(uintptr_t)end_nd) != 1u ||
      end_nd[1] != 1LL || end_nd[0] > -105000000000000000LL) { free(pool); return 35; }
  sundance_lira_push(ctx);
  uint32_t z105[1] = {105u};
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, 104999999999999999ULL, (uint64_t)(uintptr_t)z105, (uint64_t)(uintptr_t)c_neg, 1u));
  if (sundance_lira_check_lira(ctx) != 20ULL) { free(pool); return 36; }
  sundance_lira_backtrack(ctx, 1u);
  if (sundance_lira_check_lira(ctx) != 10ULL) { free(pool); return 37; }

  /* 3. Mixed IDL assertions at levels 0..1 -> non-IDL 2*x + 3*y <= 1 fallback at level 2 */
  sundance_lira_push(ctx);
  uint32_t p01[2] = {0u, 1u}; int64_t c23[2] = {2, 3};
  sundance_lira_assert_hyp(ctx, sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-1LL), (uint64_t)(uintptr_t)p01, (uint64_t)(uintptr_t)c23, 2u));
  if (sundance_lira_check_lira(ctx) != 10ULL) { free(pool); return 38; }

  /* 4. Audit R86 P0-22: lvl0 x<=5, lvl1 x>=10, lvl2 2*y<=4 (fallback), backtrack(1) -> UNSAT */
  memset(pool, 0, psz);
  ctx = sundance_lira_ctx_new((uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 256u, 20000u);
  if (ctx == 0ULL) { free(pool); return 39; }
  uint32_t rx = sundance_lira_add_var(ctx, 1u, 600u, 1u);
  uint32_t ry = sundance_lira_add_var(ctx, 1u, 601u, 1u);
  uint32_t ux[1] = {rx}, uy[1] = {ry};
  int64_t c2[1] = {2};
  uint32_t rh0 = sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-5LL), (uint64_t)(uintptr_t)ux, (uint64_t)(uintptr_t)c_pos, 1u);
  uint32_t rh1 = sundance_lira_add_hyp_i64(
    ctx, 0u, 10ULL, (uint64_t)(uintptr_t)ux, (uint64_t)(uintptr_t)c_neg, 1u);
  uint32_t rh2 = sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-4LL), (uint64_t)(uintptr_t)uy, (uint64_t)(uintptr_t)c2, 1u);
  sundance_lira_set_hyp_meta(ctx, rh0, 1, 700u);
  sundance_lira_set_hyp_meta(ctx, rh1, 2, 701u);
  sundance_lira_set_hyp_meta(ctx, rh2, 3, 702u);
  sundance_lira_assert_hyp(ctx, rh0);
  sundance_lira_push(ctx);
  sundance_lira_assert_hyp(ctx, rh1);
  sundance_lira_push(ctx);
  sundance_lira_assert_hyp(ctx, rh2);
  sundance_lira_backtrack(ctx, 1u);
  if (sundance_lira_check_lra(ctx) != 20ULL) { free(pool); return 40; }
  if (sundance_lira_check_lira(ctx) != 20ULL) { free(pool); return 41; }
  int32_t rlits[8] = {0};
  uint32_t rnc = sundance_lira_extract_conflict_lits(ctx, (uint64_t)(uintptr_t)rlits, 8u);
  if (rnc != 2u || !((rlits[0] == -1 && rlits[1] == -2) || (rlits[0] == -2 && rlits[1] == -1))) {
    free(pool); return 42;
  }
  sundance_lira_backtrack(ctx, 0u);
  if (sundance_lira_check_lra(ctx) != 10ULL) { free(pool); return 43; }

  /* 5. Audit R86 P1-21: active IDL 3-cycle conflict + non-IDL hyp must NOT wipe conflict/witness */
  memset(pool, 0, psz);
  ctx = sundance_lira_ctx_new((uint64_t)(uintptr_t)pool, (uint64_t)psz, 16u, 256u, 20000u);
  if (ctx == 0ULL) { free(pool); return 44; }
  uint32_t ca = sundance_lira_add_var(ctx, 1u, 800u, 1u);
  uint32_t cb = sundance_lira_add_var(ctx, 1u, 801u, 1u);
  uint32_t cc = sundance_lira_add_var(ctx, 1u, 802u, 1u);
  uint32_t cd = sundance_lira_add_var(ctx, 1u, 803u, 1u);
  uint32_t pab[2] = {ca, cb}, pbc[2] = {cb, cc}, pca[2] = {cc, ca}, ud[1] = {cd};
  uint32_t ch0 = sundance_lira_add_hyp_i64(
    ctx, 0u, 0ULL, (uint64_t)(uintptr_t)pab, (uint64_t)(uintptr_t)d2, 2u);
  uint32_t ch1 = sundance_lira_add_hyp_i64(
    ctx, 0u, 0ULL, (uint64_t)(uintptr_t)pbc, (uint64_t)(uintptr_t)d2, 2u);
  uint32_t ch2 = sundance_lira_add_hyp_i64(
    ctx, 0u, 1ULL, (uint64_t)(uintptr_t)pca, (uint64_t)(uintptr_t)d2, 2u);
  uint32_t cnon = sundance_lira_add_hyp_i64(
    ctx, 0u, (uint64_t)(-4LL), (uint64_t)(uintptr_t)ud, (uint64_t)(uintptr_t)c2, 1u);
  sundance_lira_set_hyp_meta(ctx, ch0, 10, 900u);
  sundance_lira_set_hyp_meta(ctx, ch1, 11, 901u);
  sundance_lira_set_hyp_meta(ctx, ch2, 12, 902u);
  sundance_lira_set_hyp_meta(ctx, cnon, 13, 903u);
  sundance_lira_assert_hyp(ctx, ch0);
  sundance_lira_push(ctx);
  sundance_lira_assert_hyp(ctx, ch1);
  sundance_lira_assert_hyp(ctx, ch2);
  if (sundance_lira_check_lra(ctx) != 20ULL) { free(pool); return 45; }
  sundance_lira_assert_hyp(ctx, cnon);
  uint64_t cwlen = sundance_lira_emit_witness(ctx, (uint64_t)(uintptr_t)wbuf, sizeof(wbuf), 0u);
  if (cwlen < 48ULL || rd32(wbuf, 0) != 2u || rd32(wbuf, 24) != 0x314B464Cu) {
    free(pool); return 46;
  }
  if (sundance_lira_check_lra(ctx) != 20ULL) { free(pool); return 47; }
  sundance_lira_backtrack(ctx, 0u);
  if (sundance_lira_check_lra(ctx) != 10ULL) { free(pool); return 48; }
  free(pool);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 2 && strcmp(argv[1], \"--r66-bounds\") == 0) return run_r66_bounds();
  if (argc == 2 && strcmp(argv[1], \"--idl-fast-bounds\") == 0) return run_idl_fast_bounds();
  if (argc != 4) return 2;
  FILE *fi = fopen(argv[1], \"rb\");
  if (!fi) return 2;
  fseek(fi, 0, SEEK_END);
  long sz = ftell(fi);
  fseek(fi, 0, SEEK_SET);
  uint8_t *in_b = (uint8_t *)calloc(1, (size_t)(sz > 0 ? sz : 1));
  if (sz > 0 && fread(in_b, 1, (size_t)sz, fi) != (size_t)sz) { fclose(fi); return 2; }
  fclose(fi);
  size_t out_cap = 65536, work_cap = 4194304;
  uint8_t *out_b = (uint8_t *)calloc(1, out_cap);
  uint8_t *wk_b  = (uint8_t *)calloc(1, work_cap);
  uint64_t rc = sundance_solve_smt2_bytes(
    (uint64_t)(uintptr_t)in_b, (uint64_t)sz,
    (uint64_t)(uintptr_t)out_b, (uint64_t)out_cap,
    (uint64_t)(uintptr_t)wk_b, (uint64_t)work_cap);
  FILE *fo = fopen(argv[2], \"wb\");
  if (!fo || fwrite(out_b, 1, out_cap, fo) != out_cap) return 2;
  fclose(fo);
  printf(\"RC=%llu\\n\", (unsigned long long)rc);
  free(wk_b); free(out_b); free(in_b);
  return (rc == (uint64_t)strtoull(argv[3], NULL, 10)) ? 0 : 1;
}
"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule sundanceSolverMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader sundanceSolverMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_lira_emit_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "sundance_solver_c0.h"
    let cFile := dir / "sundance_solver_c0.c"
    let mFile := dir / "main.c"
    let binFile := dir / "solver_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile mFile asanDriverMainC
    let cc ← IO.Process.output
      { cmd := "/usr/bin/gcc"
      , args := #["-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                  "-fno-sanitize-recover=all", "-Wno-unused-function", "-Wno-unused-label",
                  "-Wno-unused-but-set-variable", "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                  cFile.toString, mFile.toString, "-o", binFile.toString] }
    if cc.exitCode != 0 then
      throw (IO.userError s!"gcc ASan compile failed:\n{cc.stderr}")
    let pBounds ← IO.Process.output { cmd := binFile.toString, args := #["--r66-bounds"] }
    if pBounds.exitCode != 0 then
      throw (IO.userError
        s!"r66-bounds ASan test failed (rc={pBounds.exitCode}): {pBounds.stdout} {pBounds.stderr}")
    let pIdl ← IO.Process.output { cmd := binFile.toString, args := #["--idl-fast-bounds"] }
    if pIdl.exitCode != 0 then
      throw (IO.userError
        s!"idl-fast-bounds ASan test failed (rc={pIdl.exitCode}): {pIdl.stdout} {pIdl.stderr}")

    let fm := FlatModule.ofModule sundanceSolverMod
    let abi : NativeAbi :=
      { args := #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
        scratch := #[65536, 4194304]
        outs := #[(0, 65536)] }

    let runBoth (label : String) (inBA : ByteArray) (wantRc : UInt64) : IO ByteArray := do
      let vmOut ← match interpFlatCallBA fm "sundance_solve_smt2_bytes" abi #[inBA] 90000000 with
        | .ok rc #[outBA] =>
          unless rc == wantRc do
            throw (IO.userError s!"{label}: InterpVM rc={rc}, expected {wantRc}")
          pure outBA
        | _ => throw (IO.userError s!"{label}: InterpVM failed")
      let fIn := dir / s!"{label}.in"
      let fOut := dir / s!"{label}.out"
      IO.FS.writeBinFile fIn inBA
      let p ← IO.Process.output
        { cmd := binFile.toString
        , args := #[fIn.toString, fOut.toString, toString wantRc] }
      if p.exitCode != 0 then
        throw (IO.userError s!"{label}: ASan run failed (rc={p.exitCode}): {p.stdout} {p.stderr}")
      let cOut ← IO.FS.readBinFile fOut
      unless vmOut == cOut do
        throw (IO.userError s!"{label}: InterpVM vs PrintC-ASan output byte mismatch!")
      return vmOut

    let checkUnsat (label smt2 : String) (wantEng : Nat := 4) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 20
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 20 &&
             rdU32Le sund 12 == wantEng && rdU32Le sund 28 == 1 && (rdU32Le sund 16 &&& 1) != 0 do
        throw (IO.userError s!"{label}: bad certified UNSAT SUND header")

    let checkSat (label smt2 : String) (wantEng : Nat := 4) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 10
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 10 &&
             rdU32Le sund 12 == wantEng && rdU32Le sund 32 == 1 && (rdU32Le sund 16 &&& 2) != 0 do
        throw (IO.userError s!"{label}: bad model-validated SAT SUND header")

    let checkUnknown (label smt2 : String) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 0
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 0 &&
             rdU32Le sund 28 == 0 && (rdU32Le sund 16 &&& 1) == 0 do
        throw (IO.userError s!"{label}: expected fail-closed UNKNOWN (0) SUND header")

    -- 1. Verified `CheckCoreExt` certified UNSAT (ZERO forged `PROB.ASSERTS`!):
    --    (a) Duplicate hash-consed `2^63` bignum cancellation (non-folded, pure algebraic `vmap`)
    checkUnsat "lira_bignum_dup_unsat"
      ("(set-logic QF_LIA)\n(declare-const s Int) (declare-const t Int)\n" ++
       "(assert (and (< s 0) (= t 62)\n" ++
       "  (not (<= (+ 63 (- s 9223372036854775808)) (- t 9223372036854775808)))))\n" ++
       "(check-sat)\n")
    --    (b) `BOOL_TRUE`/`NOT(BOOL_FALSE)` (`SUB_ART`) + 2-ary `DISTINCT` (`PUSH`/`SUB_CC`/`POP`)
    checkUnsat "lira_dist2_bool_const_unsat"
      ("(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and true (not false) (= x y) (distinct x y)))\n(check-sat)\n")
    --    (c) `SUB_CC` reflexivity (`x = x`) + `SUB_LFK` `¬(x=y)∨¬(x<y)` exclusion
    checkUnsat "lira_refl_excl_unsat"
      ("(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (or (not (= x x)) (and (= x y) (< x y))))\n(check-sat)\n")
    --    (d) Binary UF congruence (`SUB_CC`) + 2-ary `DISTINCT`
    checkUnsat "uflia_bin_unsat"
      ("(set-logic QF_UFLIA)\n(declare-fun f (Int Int) Int)\n" ++
       "(declare-const a Int) (declare-const b Int) (declare-const c Int)\n" ++
       "(assert (and (= a c) (distinct (f a b) (f c b))))\n(check-sat)\n")
    --    (e) `NopCombine` (`QF_AUFLIA`, eng=5): `SUB_ART` + `SUB_CC` + `SUB_LFK` + `ROW1`
    checkUnsat "nop_auflia_dist2_unsat"
      ("(set-logic QF_AUFLIA)\n(declare-const a (Array Int Int)) (declare-const i Int)\n" ++
       "(assert (and true (not false) (= i i) (< 0 1) (distinct (select (store a i 5) i) 5)))\n" ++
       "(check-sat)\n") 5
    --    (e2) Audit R86 `P0-22` end-to-end `NopCombine` (`QF_AUFLIA`, eng=5):
    --         IDL `{x <= 5, x >= 10}` + non-IDL `2*y <= 4` + boolean backjumping!
    checkUnsat "nop_r86_p0_22_idl_fallback_unsat"
      ("(set-logic QF_AUFLIA)\n(declare-const a (Array Int Int)) (declare-const x Int)\n" ++
       "(declare-const y Int) (declare-const p Bool) (declare-const q Bool)\n" ++
       "(assert (<= x 5))\n" ++
       "(assert (or (>= x 10) (distinct (select (store a 0 1) 0) 1)))\n" ++
       "(assert (or (not p) (<= (* 2 y) 4)))\n" ++
       "(assert (or p (<= (* 2 y) 4)))\n" ++
       "(assert (or (not q) p))\n" ++
       "(assert (or q p))\n" ++
       "(check-sat)\n") 5

    --    (f) Audit R66 `P1-1` + `SUN-IDL-FAST`: `>= 65` cancelled/vmap vars on 2-edge conflicts
    --        (`ORD1` on `QF_RDL`, unit-weight `LFK1` `flags = 0` on `QF_LIA` and `QF_UFIDL`)!
    let mkOrd1Shared72 (logic : String) (isReal withUf : Bool) : String := Id.run do
      let srt := if isReal then "Real" else "Int"
      let neg1 := if isReal then "(- 1.0)" else "(- 1)"
      let zero := if isReal then "0.0" else "0"
      let mut s := s!"(set-logic {logic})\n"
      if withUf then s := s ++ s!"(declare-fun g ({srt}) {srt})\n"
      s := s ++ s!"(declare-const x {srt}) (declare-const y {srt})\n"
      for i in [:70] do s := s ++ s!"(declare-const z{i} {srt})\n"
      s := s ++ "(assert (<= (+ (- x y)"
      for i in [:70] do s := s ++ s!" (- z{i} z{i})"
      s := s ++ s!") {neg1}))\n(assert (<= (- y x) {zero}))\n"
      if withUf then s := s ++ "(assert (= (g x) (g x)))\n"
      return s ++ "(check-sat)\n"
    let checkMagicVmap72 (label smt2 : String) (wantMagic minVars : Nat) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 20
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 20 &&
             rdU32Le sund 12 == 4 && rdU32Le sund 28 == 1 && (rdU32Le sund 16 &&& 1) != 0 do
        throw (IO.userError s!"{label}: bad certified UNSAT SUND header")
      let cOff := rdU32Le sund 44; let cLen := rdU32Le sund 48
      let mut found := false
      let mut pos := cOff
      while pos + 8 <= cOff + cLen do
        if rdU32Le sund pos == wantMagic && rdU32Le sund (pos + 4) >= minVars then
          found := true
        pos := pos + 4
      unless found do
        throw (IO.userError s!"{label}: expected magic {wantMagic} with n_vars >= {minVars}")
    checkMagicVmap72 "rdl_lfk1_72_vmap_unsat" (mkOrd1Shared72 "QF_RDL" true false) 0x314B464C 73
    checkMagicVmap72 "lira_lfk1_72_vmap_unsat" (mkOrd1Shared72 "QF_LIA" false false) 0x314B464C 73
    checkMagicVmap72 "ufidl_lfk1_72_vmap_unsat" (mkOrd1Shared72 "QF_UFIDL" false true) 0x314B464C 73

    --    (g) `SUN-IDL-FAST`: multi-hop `QF_IDL` elementary negative cycle (with non-cycle stems,
    --        unary bounds, and `HYP_EQ`), multi-branch CDCL(T) `QF_IDL`, `QF_UFIDL` NO+IDL UNSAT,
    --        strict `> 8`-edge `QF_RDL` zero-weight `<` cycle -> unit-weight `LFK1` (`0x314B464C`),
    --        plus `> 10^15` coeff & `> 10^17` cumulative SPFA overflow fallback certified UNSAT!
    let checkIdlUnitLfk (label smt2 : String) (wantEng : Nat := 4) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 20
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 20 &&
             rdU32Le sund 12 == wantEng && rdU32Le sund 28 == 1 && (rdU32Le sund 16 &&& 1) != 0 do
        throw (IO.userError s!"{label}: bad certified UNSAT SUND header")
      let cOff := rdU32Le sund 44; let cLen := rdU32Le sund 48
      let mut hasLfk := false
      let mut pos := cOff
      while pos + 8 <= cOff + cLen do
        if rdU32Le sund pos == 0x314B464C then hasLfk := true
        if rdU32Le sund pos == 0x3144524F then
          throw (IO.userError s!"{label}: expected LFK1, found ORD1")
        pos := pos + 4
      unless hasLfk do throw (IO.userError s!"{label}: missing LFK1 payload in CPCP AUX")

    checkIdlUnitLfk "idl_fast_elem_cycle_unsat"
      ("(set-logic QF_IDL)\n" ++
       "(declare-const x0 Int) (declare-const x1 Int) (declare-const x2 Int)\n" ++
       "(declare-const x3 Int) (declare-const s1 Int) (declare-const s2 Int)\n" ++
       "(assert (and (<= x0 (- 5)) (<= (- x1 x0) 3) (= x2 x1) (<= (- x3 x2) 4)\n" ++
       "  (<= (- s1 x1) 100) (>= s2 42) (>= x3 3)))\n(check-sat)\n")
    checkIdlUnitLfk "idl_fast_cdcl_branches_unsat"
      ("(set-logic QF_IDL)\n(declare-const a Int) (declare-const b Int) (declare-const c Int)\n" ++
       "(assert (and (<= (- a b) 2) (or (and (<= (- b c) (- 5)) (<= (- c a) 2))\n" ++
       "  (and (<= b 0) (>= a 3)))))\n(check-sat)\n")
    checkIdlUnitLfk "ufidl_fast_cdcl_unsat"
      ("(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n" ++
       "(declare-const x Int) (declare-const y Int) (declare-const z Int)\n" ++
       "(assert (or (and (= x z) (distinct (f x) (f z)))\n" ++
       "  (and (<= (- (f x) (f y)) (- 3)) (<= (- (f y) (f z)) 3) (>= (- (f x) (f z)) 1))))\n" ++
       "(check-sat)\n")
    checkIdlUnitLfk "nop_auflia_idl_fast_unsat"
      ("(set-logic QF_AUFLIA)\n(declare-const a (Array Int Int))\n" ++
       "(declare-const i Int) (declare-const j Int) (declare-const k Int)\n" ++
       "(assert (or (and (= i j) (distinct (select (store a i 9) j) 9))\n" ++
       "  (and (<= (- i j) (- 2)) (<= (- j k) 1) (>= (- i k) 0))))\n(check-sat)\n") 5
    checkIdlUnitLfk "rdl_fast_10edge_strict_unsat"
      ("(set-logic QF_RDL)\n" ++
       "(declare-const r0 Real) (declare-const r1 Real) (declare-const r2 Real)\n" ++
       "(declare-const r3 Real) (declare-const r4 Real) (declare-const r5 Real)\n" ++
       "(declare-const r6 Real) (declare-const r7 Real) (declare-const r8 Real)\n" ++
       "(declare-const r9 Real)\n" ++
       "(assert (and (<= (- r1 r0) 1.0) (<= (- r2 r1) 1.0) (<= (- r3 r2) 1.0)\n" ++
       "  (<= (- r4 r3) 1.0) (<= (- r5 r4) 1.0) (< (- r6 r5) (- 2.0))\n" ++
       "  (<= (- r7 r6) (- 1.0)) (<= (- r8 r7) (- 1.0)) (<= (- r9 r8) (- 1.0))\n" ++
       "  (<= (- r0 r9) 0.0)))\n(check-sat)\n")
    checkIdlUnitLfk "idl_coeff_ovf_fallback_unsat"
      ("(set-logic QF_IDL)\n(declare-const x Int) (declare-const y Int) (declare-const z Int)\n" ++
       "(assert (and (<= (- x y) (- 2000000000000000))\n" ++
       "  (<= (- y z) 2000000000000000) (<= (- z x) (- 1))))\n(check-sat)\n")

    let mkDistOvfSmt2 (unsat : Bool) : String := Id.run do
      let mut s := "(set-logic QF_IDL)\n"
      for i in [:106] do s := s ++ s!"(declare-const u{i} Int)\n"
      if unsat then
        for i in [:105] do s := s ++ s!"(declare-const w{i} Int)\n"
      s := s ++ "(assert (and (= u0 0)"
      for i in [:105] do
        s := s ++ s!" (<= (- u{i + 1} u{i}) (- 1000000000000000))"
      if unsat then
        s := s ++ " (<= (- w0 u105) 1000000000000000)"
        for i in [:104] do
          s := s ++ s!" (<= (- w{i + 1} w{i}) 1000000000000000)"
        s := s ++ " (>= w104 1)"
      return s ++ "))\n(check-sat)\n"
    checkIdlUnitLfk "idl_dist_ovf_fallback_unsat" (mkDistOvfSmt2 true)

    -- 2. Validated SAT (`LRMD` & `UFMD` `kind = 5` on unmodified `PROB`):
    checkSat "idl_fast_potential_sat"
      ("(set-logic QF_IDL)\n" ++
       "(declare-const x0 Int) (declare-const x1 Int)\n" ++
       "(declare-const x2 Int) (declare-const x3 Int)\n" ++
       "(assert (and (<= x0 (- 7)) (<= (- x1 x0) 4) (= x2 x1)\n" ++
       "  (<= (- x3 x2) 15) (>= x3 (- 2))))\n(check-sat)\n")
    checkSat "ufidl_fast_no_sat"
      ("(set-logic QF_UFIDL)\n(declare-fun f (Int) Int)\n" ++
       "(declare-const x Int) (declare-const y Int) (declare-const z Int)\n" ++
       "(assert (and (<= (- x y) 0) (<= (- y z) (- 1)) (= (f x) (f y))\n" ++
       "  (distinct (f x) (f z))))\n(check-sat)\n")
    checkSat "rdl_fast_strict_frac_sat"
      ("(set-logic QF_RDL)\n" ++
       "(declare-const r1 Real) (declare-const r2 Real) (declare-const r3 Real)\n" ++
       "(assert (and (> r3 0.0) (< (- r3 r2) 0.0) (< (- r2 r1) 0.0) (< r1 1.0)))\n" ++
       "(check-sat)\n")
    checkSat "idl_coeff_ovf_fallback_sat"
      ("(set-logic QF_IDL)\n(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and (<= (- x y) (- 2000000000000000)) (>= x (- 1500000000000000))))\n" ++
       "(check-sat)\n")
    checkSat "idl_dist_ovf_fallback_sat" (mkDistOvfSmt2 false)
    checkSat "lira_bignum_mul_sat"
      ("(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and (= y (* 18446744073709551616 x)) (= x 3)))\n(check-sat)\n")
    checkSat "uflia_ar3_sat"
      ("(set-logic QF_UFLIA)\n(declare-fun f (Int Int Int) Int)\n" ++
       "(declare-const a Int) (declare-const b Int)\n" ++
       "(assert (and (distinct a b) (distinct (f a 0 1) (f b 0 1))))\n(check-sat)\n")
    checkSat "ufidl_usort_ite_sat"
      ("(set-logic QF_UFIDL)\n(declare-sort U 0)\n(declare-const p Bool)\n" ++
       "(declare-const u1 U) (declare-const u2 U) (declare-fun g (U) Int)\n" ++
       "(assert (and (distinct u1 u2) (> (g (ite p u1 u2)) (g u1))))\n(check-sat)\n")
    checkSat "lira_ite_abs_sat"
      ("(set-logic QF_LIRA)\n(declare-const c Bool)\n" ++
       "(declare-const x Int) (declare-const r Real)\n" ++
       "(assert (and (= (abs x) 3) (= (ite c x 0) (- 3)) (is_int r) (= (to_int r) 2)))\n" ++
       "(check-sat)\n")

    -- 3. Audit R64 `P1-1`: unverified rules not yet in `CheckCoreExt` MUST fail closed to
    --    `UNKNOWN (0)` rather than injecting forged `PROB.ASSERTS`!
    checkUnknown "lira_ite_abs_unk"
      ("(set-logic QF_LIA)\n(declare-const c Bool)\n" ++
       "(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and (= (abs x) (- 1)) (= (ite c x y) (+ x 1)) c))\n(check-sat)\n")
    checkUnknown "lira_is_int_unk"
      ("(set-logic QF_LIRA)\n(declare-const r Real)\n" ++
       "(assert (and (is_int r) (> r 2.0) (< r 3.0)))\n(check-sat)\n")
    checkUnknown "lira_bignum_sum_unk"
      ("(set-logic QF_IDL)\n(declare-const x1 Int)\n" ++
       "(declare-const x2 Int) (declare-const x3 Int)\n" ++
       "(assert (and (<= (- x1 x2) 1000000000000000000000000000000000)\n" ++
       "  (<= (- x2 x3) (- 1000000000000000000000000000000000)) (<= (- x3 x1) (- 1))))\n" ++
       "(check-sat)\n")
    checkUnknown "uflia_ar3_unk"
      ("(set-logic QF_UFLIA)\n(declare-fun f (Int Int Int) Int)\n" ++
       "(declare-const a Int) (declare-const b Int)\n" ++
       "(declare-const c Int) (declare-const d Int)\n" ++
       "(assert (and (= a d) (< (+ b 0) (+ b 1)) (distinct (f a b c) (f d b c))))\n(check-sat)\n")
    checkUnknown "ufidl_usort_ite_unk"
      ("(set-logic QF_UFIDL)\n(declare-sort U 0)\n(declare-const p Bool)\n" ++
       "(declare-const u1 U) (declare-const u2 U) (declare-fun g (U) Int)\n" ++
       "(assert (and (= u1 u2) (> (g (ite p u1 u2)) (g u1))))\n(check-sat)\n")

    -- 6. `by sundance` `Goal.addIntTri` invariant:
    --    (a) Binary UF goal preserves `probExtends p q == true` (`p.asserts == q.asserts`).
    --    (b) Ternary UF goal returns `UNKNOWN (0)` under `disallow_add_assert`.
    let gPosRaw : LeanQbe.T.Examples.Sundance.Tactic.Goal :=
      { funs := [⟨[.int], .int⟩]
        nodes := [.tt, .ff, .atom .int, .atom .int, .eq .int 2 3,
                  .app 0 [2], .app 0 [3], .eq .int 5 6, .not 7]
        srts := mkSrts [.bool, .bool, .int, .int, .bool, .int, .int, .bool, .bool] 0
        roots := [4, 8] }
    let some pPos := LeanQbe.T.Examples.Sundance.Tactic.encode gPosRaw.lowerUflia
      | throw (IO.userError "encode gPos failed")
    let inPos := ByteArray.mk (LeanQbe.T.Examples.Sundance.Ref.encodeProbBytes pPos).toArray
    let sundPos ← runBoth "tactic_tri_pos" inPos 20
    unless rdU32Le sundPos 28 == 1 do
      throw (IO.userError "tactic_tri_pos: expected check_rc == 1")
    let pOff := rdU32Le sundPos 36; let pLen := rdU32Le sundPos 40
    let some qPos := LeanQbe.T.Examples.Sundance.Ref.decodeProbBytes?
        (sundPos.extract pOff (pOff + pLen)).toList
      | throw (IO.userError "decodeProbBytes? qPos failed")
    unless LeanQbe.T.Examples.Sundance.Tactic.probExtends pPos qPos do
      throw (IO.userError "tactic_tri_pos: probExtends was false!")

    let gAr3Raw : LeanQbe.T.Examples.Sundance.Tactic.Goal :=
      { funs := [⟨[.int, .int, .int], .int⟩]
        nodes := [.tt, .ff, .atom .int, .atom .int, .atom .int, .atom .int,
                  .eq .int 2 5, .app 0 [2, 3, 4], .app 0 [5, 3, 4], .eq .int 7 8, .not 9]
        srts := mkSrts [.bool, .bool, .int, .int, .int, .int, .bool, .int, .int, .bool, .bool] 0
        roots := [6, 10] }
    let some pAr3 := LeanQbe.T.Examples.Sundance.Tactic.encode gAr3Raw.lowerUflia
      | throw (IO.userError "encode gAr3 failed")
    let inAr3 := ByteArray.mk (LeanQbe.T.Examples.Sundance.Ref.encodeProbBytes pAr3).toArray
    let _ ← runBoth "tactic_tri_ar3_unk" inAr3 0
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceLiraEmitTest
