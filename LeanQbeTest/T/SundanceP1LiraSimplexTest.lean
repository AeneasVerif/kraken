/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Src.LiraTableau
import LeanQbe.T.Examples.Sundance.Src.LraSimplex
import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Sundance.Spec.StepSound
import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Spec.StepSound
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Sundance Phase-1 `P1-5` LIRA Simplex, `QDelta`, B&B, Nelson-Oppen & Farkas Test Suite

M6 leaf test (`rdeps == 0`, private imports only, `0` Hub imports, `0` X64/Arm64 arch imports):
1. Verifies closed acyclic `sundanceLiraCoreMod` & `sundanceLiraFullMod` linking merged
   `Std.BigNum` (`44` fns) + `Std.Alloc` (`27` fns) + `LiraTableau`/`LraSimplex`/`LiraBb`/
   `FarkasEmit` with `0` externs, `0` exits, `PrintC` emission, and `assert_std3` (`<= std3`).
2. Executes 6 deterministic `QF_IDL`, `QF_LRA` (`QDelta` + `EqElim`), `LFK1` `flags=1` 70-step
   `BigNum` doubling-chain, `QF_LIA` pruned B&B split-tree (`CPCP` + `BbTreeNode[]` +
   `intTightUb`/`intTightLb`), mixed `QF_LIRA` + Nelson-Oppen (`SimplexScopeGuard` RAII +
   model-equality + trichotomy), and raw SMT-LIB2 E2E scenarios across **`FlatInterp`** and
   **`FastInterp` (unfused & fused)** with bit-exact parity, cross-checking 100% of emitted
   `LFK1`/`ORD1` witnesses against verified `GrindCheckers.Linarith` (`lfkProc` / `orderProc`
   `Verified6` `Pack64` + `FlatInterp`) returning `1`.
3. Compiles combined LIRA + `GrindCheckers.Linarith` via `PrintC` under C99 `-O2`
   `-fsanitize=address,undefined`, runs upstream `refs/sundance/tests/` (`lia_examples` &
   `lira_incremental`) + **1,125 randomized `QF_LRA`/`QF_LIA`/`QF_LIRA`/`QF_IDL`/`QF_RDL`
   differential fuzz systems** cross-checked against Python `fractions.Fraction` AND 100% live
   `lfk_check_bytes` / `order_check_unsat_bytes == 1` verification.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceP1LiraSimplexTest

open _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2
open LeanQbe.T.Examples.GrindCheckers.Linarith

-- Architecture-isolation guard: P1-5 solver & leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceP1LiraSimplexTest leaked arch imports: {arch.toList}"

/-! ## 1. Structural, Acyclicity, `PrintC`, & `<= std3` Guards -/

#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraCoreMod.externs.isEmpty
#guard sundanceLiraCoreMod.exits.isEmpty
#guard sundanceLiraCoreMod.fns.all (fun f =>
  !f.name.startsWith "sundance_lira_" || f.as.length <= 6)
#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceLiraFullMod.externs.isEmpty
#guard sundanceLiraFullMod.exits.isEmpty
#guard sundanceLiraFullMod.fns.all (fun f =>
  !f.name.startsWith "sundance_lira_" || f.as.length <= 6)
#guard (PrintC.ppTModule sundanceLiraFullMod).isOk
#guard (PrintC.ppTHeader sundanceLiraFullMod).isOk

assert_std3 liraTableauFns_wf
assert_std3 lraSimplexFns_wf
assert_std3 liraBbFns_wf
assert_std3 farkasEmitFns_wf
assert_std3 liraSmt2Fns_wf
assert_std3 sundanceLiraCoreMod_wf
assert_std3 sundanceLiraFullMod_wf
assert_std3 lfkProc
assert_std3 orderProc
assert_std3 lfk_unsat_sound
assert_std3 order_neg_cycle_sound

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit
#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``liraTableauFns_wf
    , ``lraSimplexFns_wf
    , ``liraBbFns_wf
    , ``farkasEmitFns_wf
    , ``liraSmt2Fns_wf
    , ``sundanceLiraCoreMod_wf
    , ``sundanceLiraFullMod_wf ]
end

/-! ## 2. `C0++` End-to-End Scenarios (`ORD1`, `LFK1-i128`, `LFK1-BigNum`, `B&B`, `NO`, `SMT2`) -/

cpp0_decl! (wf := true, prune_inline := true) lira_test_scens "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

// Scenario 1: Difference-logic negative cycle + incremental push/backtrack -> ORD1 + CPCP
extern \"C\" u64 scen_ord1_diff_logic(u8 *pool, u64 pool_cap, u8 *out_buf, u64 out_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 32u, 256u, 4096u);
  if (h == 0ULL || out_cap < 2048ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 x0 = sundance_lira_add_var(h, 1u, 10u, 1u);
  u32 x1 = sundance_lira_add_var(h, 1u, 11u, 1u);
  u32 x2 = sundance_lira_add_var(h, 1u, 12u, 1u);

  // x0 - x1 - 2 <= 0  (x0 <= x1 + 2)
  vs[0u] = x0; vs[1u] = x1; cs[0u] = 1; cs[1u] = -1;
  u32 h0 = sundance_lira_add_hyp_i64(h, 0u, -2, vs, cs, 2u);
  // x1 - x2 + 4 <= 0  (x1 <= x2 - 4)
  vs[0u] = x1; vs[1u] = x2; cs[0u] = 1; cs[1u] = -1;
  u32 h1 = sundance_lira_add_hyp_i64(h, 0u, 4, vs, cs, 2u);
  // Strict integer: x2 - x0 - 2 < 0  (x2 <= x0 + 1, cycle sum = 2 - 4 + 1 = -1 < 0!)
  vs[0u] = x2; vs[1u] = x0; cs[0u] = 1; cs[1u] = -1;
  u32 h2 = sundance_lira_add_hyp_i64(h, 1u, -2, vs, cs, 2u);

  sundance_lira_assert_hyp(h, h0);
  sundance_lira_push(h);
  sundance_lira_assert_hyp(h, h1);
  if (sundance_lira_check_lira(h) != 10ULL) { return 91ULL; }
  sundance_lira_backtrack(h, 0u);

  sundance_lira_push(h);
  sundance_lira_assert_hyp(h, h1);
  sundance_lira_assert_hyp(h, h2);
  u64 rc = sundance_lira_check_lira(h);
  if (rc != 20ULL) { return rc; }
  u64 wlen = sundance_lira_emit_witness(h, out_buf, 1024ULL, 1u);
  u64 clen = sundance_lira_emit_cpcp_cert(h, out_buf + 1024ULL, out_cap - 1024ULL, 1u);
  if (wlen == 0ULL || clen == 0ULL) { return 92ULL; }
  return (clen << 32ULL) | rc;
}

// Scenario 2: QF_LRA with QDelta strict (<) + Gaussian EqElim + LCM rational Farkas -> LFK1(0)
extern \"C\" u64 scen_lra_qdelta_eqelim(u8 *pool, u64 pool_cap, u8 *out_buf, u64 out_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 32u, 256u, 4096u);
  if (h == 0ULL || out_cap < 2048ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 x = sundance_lira_add_var(h, 0u, 20u, 1u);
  u32 y = sundance_lira_add_var(h, 0u, 21u, 1u);
  u32 z = sundance_lira_add_var(h, 0u, 22u, 1u);

  // Equality to eliminate z: 2*z - x - y + 1 = 0  (z = (x + y - 1)/2)
  vs[0u] = z; vs[1u] = x; vs[2u] = y;
  cs[0u] = 2; cs[1u] = -1; cs[2u] = -1;
  u32 heq = sundance_lira_add_hyp_i64(h, 2u, 1, vs, cs, 3u);

  // 3*x + y - 4 <= 0
  vs[0u] = x; vs[1u] = y; cs[0u] = 3; cs[1u] = 1;
  u32 h1 = sundance_lira_add_hyp_i64(h, 0u, -4, vs, cs, 2u);
  // x + 3*y - 4 <= 0
  vs[0u] = x; vs[1u] = y; cs[0u] = 1; cs[1u] = 3;
  u32 h2 = sundance_lira_add_hyp_i64(h, 0u, -4, vs, cs, 2u);
  // Strict: -4*z + 2 < 0  (z > 1/2 => x + y > 2, while 4*(x+y) <= 8 => x + y <= 2!)
  vs[0u] = z; cs[0u] = -4;
  u32 h3 = sundance_lira_add_hyp_i64(h, 1u, 2, vs, cs, 1u);

  if (sundance_lira_eq_elim(h, heq) != 1u) { return 93ULL; }
  sundance_lira_assert_hyp(h, h1);
  sundance_lira_assert_hyp(h, h2);
  sundance_lira_assert_hyp(h, h3);

  u64 rc = sundance_lira_check_lra(h);
  if (rc != 20ULL) { return rc; }
  u64 wlen = sundance_lira_emit_witness(h, out_buf, 1024ULL, 0u);
  u64 clen = sundance_lira_emit_cpcp_cert(h, out_buf + 1024ULL, out_cap - 1024ULL, 0u);
  if (wlen == 0ULL || clen == 0ULL) { return 94ULL; }
  return (wlen << 32ULL) | rc;
}

// Scenario 3: Doubling/power chain forcing (2^shift)^k (> 2^63) multi-limb BigInt Farkas -> LFK1(1)
extern \"C\" u64 scen_lfk_bignum_chain(u8 *pool, u64 pool_cap,
                                       u8 *out_buf, u64 out_cap, u32 k, u32 shift) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 16u, 64u, 32768u);
  if (h == 0ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);
  i64 factor = 1LL << static_cast<u64>(shift);

  u32 nv = 2u * k + 2u;
  for (u32 i = 0u; i < nv; i = i + 1u) {
    sundance_lira_add_var(h, 0u, i, 0u);
  }
  for (u32 i = 0u; i < k; i = i + 1u) {
    vs[0u] = i; vs[1u] = i + 1u; cs[0u] = 1; cs[1u] = -factor;
    u32 hid = sundance_lira_add_hyp_i64(h, 0u, 0, vs, cs, 2u);
    sundance_lira_assert_hyp(h, hid);
  }
  for (u32 j = 0u; j < k; j = j + 1u) {
    vs[0u] = k + 1u + j; vs[1u] = k + 2u + j; cs[0u] = factor; cs[1u] = -1;
    u32 hid = sundance_lira_add_hyp_i64(h, 0u, 0, vs, cs, 2u);
    sundance_lira_assert_hyp(h, hid);
  }
  vs[0u] = k; vs[1u] = k + 1u; cs[0u] = 1; cs[1u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, 0, vs, cs, 2u));

  vs[0u] = 2u * k + 1u; vs[1u] = 0u; cs[0u] = 1; cs[1u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, 0, vs, cs, 2u));

  u64 rc = sundance_lira_check_lra(h);
  if (rc != 20ULL) { return rc; }
  u64 wlen = sundance_lira_emit_witness(h, out_buf, out_cap, 0u);
  return (wlen << 32ULL) | rc;
}

// Scenario 4: 2D infeasible integer diamond + B&B split tree + CPCP BbTreeNode[] + intTightUb/Lb
extern \"C\" u64 scen_lia_bb_pruned_tree(u8 *pool, u64 pool_cap, u8 *out_buf, u64 out_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 32u, 256u, 8192u);
  if (h == 0ULL || out_cap < 4096ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 x = sundance_lira_add_var(h, 1u, 30u, 1u);
  u32 y = sundance_lira_add_var(h, 1u, 31u, 1u);

  // Rational unique optimum at (1/2, 1/2), empty integer hull:
  // 2*x + 2*y >= 2, 2*x + 2*y <= 2, 2*x - 2*y >= -1, -2*x + 2*y >= -1 => x+y=1 & |x-y| <= 1/2!
  // Wait: (1,0) has x-y=1 > 1/2; (0,1) has y-x=1 > 1/2 => NO integer solution!
  vs[0u] = x; vs[1u] = y; cs[0u] = -2; cs[1u] = -2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, 2, vs, cs, 2u));
  vs[0u] = x; vs[1u] = y; cs[0u] = 2; cs[1u] = 2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -2, vs, cs, 2u));
  vs[0u] = x; vs[1u] = y; cs[0u] = -2; cs[1u] = 2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 2u));
  vs[0u] = x; vs[1u] = y; cs[0u] = 2; cs[1u] = -2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 2u));

  u64 rc = sundance_lira_check_lira(h);
  if (rc != 20ULL) { return rc; }
  u64 wlen = sundance_lira_emit_witness(h, out_buf, 2048ULL, 0u);
  u64 clen = sundance_lira_emit_cpcp_cert(h, out_buf + 2048ULL, out_cap - 2048ULL, 0u);
  if (wlen == 0ULL || clen == 0ULL) { return 95ULL; }
  return (clen << 32ULL) | rc;
}

// Scenario 5: Mixed QF_LIRA SAT model + Nelson-Oppen equality discovery + RAII implied-eq + trich
extern \"C\" u64 scen_lira_mixed_sat_no(u8 *pool, u64 pool_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 32u, 256u, 4096u);
  if (h == 0ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 xi = sundance_lira_add_var(h, 1u, 40u, 1u);
  u32 yi = sundance_lira_add_var(h, 1u, 41u, 1u);
  u32 rr = sundance_lira_add_var(h, 0u, 42u, 1u);

  // 0 < xi < 2  => unique integer xi = 1
  vs[0u] = xi; cs[0u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, 0, vs, cs, 1u));
  vs[0u] = xi; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, -2, vs, cs, 1u));

  // yi >= 1 and yi <= 1 => implied equality xi == yi = 1!
  vs[0u] = yi; cs[0u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, 1, vs, cs, 1u));
  vs[0u] = yi; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 1u));

  // 1 < 3*rr < 2 and xi + rr < 2
  vs[0u] = rr; cs[0u] = -3;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, 1, vs, cs, 1u));
  vs[0u] = rr; cs[0u] = 3;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, -2, vs, cs, 1u));
  vs[0u] = xi; vs[1u] = rr; cs[0u] = 1; cs[1u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, -2, vs, cs, 2u));

  u64 rc = sundance_lira_check_lira(h);
  if (rc != 10ULL) { return rc; }

  i64 *nd = reinterpret_cast<i64 *>(&tab->limb_scr[448u]);
  if (sundance_lira_get_model_i64(h, xi, nd) != 1u || nd[0u] != 1 || nd[1u] != 1) { return 96ULL; }
  if (sundance_lira_get_model_i64(h, yi, nd) != 1u || nd[0u] != 1 || nd[1u] != 1) { return 97ULL; }
  if (sundance_lira_get_model_i64(h, rr, nd) != 1u) { return 98ULL; }
  // Check 1/3 < rr < 2/3
  if (!(3 * nd[0u] > nd[1u] && 3 * nd[0u] < 2 * nd[1u])) { return 99ULL; }

  // Nelson-Oppen model-equality discovery must find (xi, yi)
  u32 *pairs = reinterpret_cast<u32 *>(&tab->limb_scr[460u]);
  u32 np = sundance_lira_no_discover(h, pairs, 8u);
  if (np != 1u || pairs[0u] != xi || pairs[1u] != yi) { return 101ULL; }

  // Deduplicated trichotomy emission: 1st call succeeds, 2nd call returns 0
  u32 *tri = reinterpret_cast<u32 *>(&tab->limb_scr[480u]);
  if (sundance_lira_no_trichotomy(h, xi, yi, tri) != 1u) { return 102ULL; }
  if (sundance_lira_no_trichotomy(h, yi, xi, tri) != 0u) { return 103ULL; }

  // After asserting xi >= 1 and xi <= 1, SimplexScopeGuard RAII proves xi == yi is implied!
  vs[0u] = xi; cs[0u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, 1, vs, cs, 1u));
  vs[0u] = xi; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 1u));
  if (sundance_lira_no_implied_eq(h, xi, yi) != 1u) { return 104ULL; }
  return 10ULL;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_regress_scens "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

// S-1(a): PROB-bound CPCP B&B cert (ASSUME steps + PROB.lits / CERT.litX + fail-closed)
extern \"C\" u64 scen_s1_prob_bound_cpcp(u8 *pool, u64 pool_cap, u8 *out_buf, u64 out_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 32u, 256u, 8192u);
  if (h == 0ULL || out_cap < 4096ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 x = sundance_lira_add_var(h, 1u, 2u, 1u);
  u32 y = sundance_lira_add_var(h, 1u, 3u, 1u);

  vs[0u] = x; vs[1u] = y; cs[0u] = -2; cs[1u] = -2;
  u32 h0 = sundance_lira_add_hyp_i64(h, 0u, 2, vs, cs, 2u);
  vs[0u] = x; vs[1u] = y; cs[0u] = 2; cs[1u] = 2;
  u32 h1 = sundance_lira_add_hyp_i64(h, 0u, -2, vs, cs, 2u);
  vs[0u] = x; vs[1u] = y; cs[0u] = -2; cs[1u] = 2;
  u32 h2 = sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 2u);
  vs[0u] = x; vs[1u] = y; cs[0u] = 2; cs[1u] = -2;
  u32 h3 = sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 2u);

  sundance_lira_set_hyp_assert(h, h0, 0u, 4u);
  sundance_lira_set_hyp_assert(h, h1, 1u, 5u);
  sundance_lira_set_hyp_assert(h, h2, 2u, 6u);
  sundance_lira_set_hyp_assert(h, h3, 3u, 7u);

  sundance_lira_assert_hyp(h, h0);
  sundance_lira_assert_hyp(h, h1);
  sundance_lira_assert_hyp(h, h2);
  sundance_lira_assert_hyp(h, h3);

  if (sundance_lira_check_lira(h) != 20ULL) { return 0ULL; }

  u64 *mags = &tab->limb_scr[416u];
  u32 nm = sundance_lira_get_bb_split_mags(h, mags, 8u);
  if (nm != 1u || mags[0u] != 0ULL) { return 0ULL; }

  u64 *prob_lits = &tab->limb_scr[432u];
  prob_lits[0u] = 2ULL;
  prob_lits[1u] = 1ULL;
  prob_lits[2u] = 0ULL;

  // Mode A: split mag 0 is at PROB.lits[2] (require_prob_lits = 1 -> n_lit_x == 0, flit == 2)
  sundance_lira_set_cpcp_prob(h, 1u, prob_lits, 3u, 1u);
  u64 clen_a = sundance_lira_emit_cpcp_cert(h, out_buf, 2048ULL, 0u);
  if (clen_a == 0ULL) { return 0ULL; }

  // Mode B: split mag 0 missing from PROB.lits[0..1] with require_prob_lits = 1 -> fail closed!
  sundance_lira_set_cpcp_prob(h, 1u, prob_lits, 2u, 1u);
  if (sundance_lira_emit_cpcp_cert(h, out_buf + 2048ULL, 2048ULL, 0u) != 0ULL) { return 0ULL; }

  // Mode C: split mag 0 missing from PROB.lits[0..1] with require_prob_lits = 0 -> flit == 2!
  sundance_lira_set_cpcp_prob(h, 1u, prob_lits, 2u, 0u);
  u64 clen_c = sundance_lira_emit_cpcp_cert(h, out_buf + 2048ULL, out_cap - 2048ULL, 0u);
  if (clen_c == 0ULL) { return 0ULL; }
  return (clen_a << 32ULL) | clen_c;
}

// S-1(b): Multi-limb (> 2^64) B&B floor_bi solved in BigInt; CPCP emitter fails closed (0ULL)
extern \"C\" u64 scen_s1_multilimb_floor_failclosed(u8 *pool, u64 pool_cap,
                                                    u8 *out_buf, u64 out_cap) {
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 16u, 64u, 32768u);
  if (h == 0ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  for (u32 i = 0u; i <= 70u; i = i + 1u) {
    sundance_lira_add_var(h, 0u, 10u + i, 0u);
  }
  u32 y = sundance_lira_add_var(h, 1u, 100u, 1u);

  // x_0 = 1, x_{i+1} = 2 * x_i => x_70 = 2^70; 2 * y - x_70 = 1 => y = 2^69 + 1/2 (2 limbs!)
  vs[0u] = 0u; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, -1, vs, cs, 1u));
  for (u32 i = 0u; i < 70u; i = i + 1u) {
    vs[0u] = i + 1u; vs[1u] = i; cs[0u] = 1; cs[1u] = -2;
    sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, 0, vs, cs, 2u));
  }
  vs[0u] = y; vs[1u] = 70u; cs[0u] = 2; cs[1u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, -1, vs, cs, 2u));

  u64 rc = sundance_lira_check_lira(h);
  if (rc != 20ULL) { return 201ULL; }
  if (sundance_lira_get_bb_split_mags(h, nullptr, 0u) != LIRA_NONE) { return 202ULL; }
  if (sundance_lira_emit_cpcp_cert(h, out_buf, out_cap, 0u) != 0ULL) { return 203ULL; }
  return 20ULL;
}

// S-3: Incremental add_var(is_int=1) after multi-term slack + Nelson-Oppen on var_is_elim
extern \"C\" u64 scen_s3_post_slack_and_eqelim_no(u8 *pool, u64 pool_cap) {
  if (pool_cap < 262144ULL) { return 0ULL; }
  u64 half = pool_cap / 2ULL;
  u64 h = sundance_lira_ctx_new(pool, half, 32u, 256u, 4096u);
  if (h == 0ULL) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  i64 *cs = reinterpret_cast<i64 *>(&tab->limb_scr[384u]);

  u32 x0 = sundance_lira_add_var(h, 1u, 50u, 1u);
  u32 x1 = sundance_lira_add_var(h, 1u, 51u, 1u);
  // Multi-term hyp creates internal slack var_id == 2 (n_slacks == 1, n_rows == 1)
  vs[0u] = x0; vs[1u] = x1; cs[0u] = 1; cs[1u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -4, vs, cs, 2u));

  // Add integer x2 AFTER slack creation (var_id == 3)!
  u32 x2 = sundance_lira_add_var(h, 1u, 52u, 1u);
  if (x2 <= x1 + 1u) { return 301ULL; }

  sundance_lira_push(h);
  // 2 * x2 >= 1 and 2 * x2 <= 1 => x2 = 1/2 (must branch & return UNSAT, NOT fractional SAT!)
  vs[0u] = x2; cs[0u] = -2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, 1, vs, cs, 1u));
  vs[0u] = x2; cs[0u] = 2;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 0u, -1, vs, cs, 1u));
  if (sundance_lira_check_lira(h) != 20ULL) { return 302ULL; }
  sundance_lira_backtrack(h, 0u);

  // Add another post-slack integer var x3, force x0=0, x1=2, x2=1, x3=1
  u32 x3 = sundance_lira_add_var(h, 1u, 53u, 1u);
  vs[0u] = x0; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, 0, vs, cs, 1u));
  vs[0u] = x1; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, -2, vs, cs, 1u));
  vs[0u] = x2; cs[0u] = -1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, 0, vs, cs, 1u));
  vs[0u] = x2; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 1u, -2, vs, cs, 1u));
  vs[0u] = x3; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, -1, vs, cs, 1u));

  if (sundance_lira_check_lira(h) != 10ULL) { return 303ULL; }
  u32 *pairs = reinterpret_cast<u32 *>(&tab->limb_scr[460u]);
  u32 np = sundance_lira_no_discover(h, pairs, 8u);
  if (np != 1u || pairs[0u] != x2 || pairs[1u] != x3) { return 304ULL; }
  u32 *tri = reinterpret_cast<u32 *>(&tab->limb_scr[480u]);
  if (sundance_lira_no_trichotomy(h, x0, x2, tri) != 1u) { return 305ULL; }
  // Internal slack var_id == 2 must be rejected by Nelson-Oppen queries!
  if (sundance_lira_no_implied_eq(h, 2u, x0) != 0u) { return 306ULL; }
  if (sundance_lira_no_trichotomy(h, 2u, x0, tri) != 0u) { return 307ULL; }
  vs[0u] = x2; cs[0u] = 1;
  sundance_lira_assert_hyp(h, sundance_lira_add_hyp_i64(h, 2u, -1, vs, cs, 1u));
  if (sundance_lira_no_implied_eq(h, x2, x3) != 1u) { return 308ULL; }

  // Part B: var_is_elim in Nelson-Oppen implied_eq & trichotomy
  u64 h2 = sundance_lira_ctx_new(pool + half, half, 32u, 256u, 4096u);
  if (h2 == 0ULL) { return 0ULL; }
  LiraTableau *tab2 = reinterpret_cast<LiraBbState *>(h2)->tab;
  u32 *vs2 = reinterpret_cast<u32 *>(&tab2->limb_scr[360u]);
  i64 *cs2 = reinterpret_cast<i64 *>(&tab2->limb_scr[384u]);
  u32 u = sundance_lira_add_var(h2, 0u, 60u, 1u);
  u32 v = sundance_lira_add_var(h2, 0u, 61u, 1u);
  u32 z = sundance_lira_add_var(h2, 0u, 62u, 1u);
  vs2[0u] = z; vs2[1u] = u; cs2[0u] = 1; cs2[1u] = -1;
  u32 heq = sundance_lira_add_hyp_i64(h2, 2u, 0, vs2, cs2, 2u);
  if (sundance_lira_eq_elim(h2, heq) != 1u) { return 309ULL; }
  if (sundance_lira_no_implied_eq(h2, z, u) != 1u) { return 310ULL; }
  if (sundance_lira_no_implied_eq(h2, z, v) != 0u) { return 311ULL; }
  u32 *tri2 = reinterpret_cast<u32 *>(&tab2->limb_scr[480u]);
  if (sundance_lira_no_trichotomy(h2, u, z, tri2) != 1u) { return 312ULL; }
  sundance_lira_push(h2);
  sundance_lira_assert_hyp(h2, tri2[0u]);
  if (sundance_lira_check_lira(h2) != 20ULL) { return 313ULL; }
  sundance_lira_backtrack(h2, 0u);
  sundance_lira_push(h2);
  sundance_lira_assert_hyp(h2, tri2[2u]);
  if (sundance_lira_check_lira(h2) != 20ULL) { return 314ULL; }
  sundance_lira_backtrack(h2, 0u);
  sundance_lira_push(h2);
  sundance_lira_assert_hyp(h2, tri2[1u]);
  if (sundance_lira_check_lira(h2) != 10ULL) { return 315ULL; }
  return 10ULL;
}

// SUN-ROAD-2: 128-bit BigNum programmatic C API (add_hyp_bignum + get_model_bignum)
extern \"C\" u64 scen_sun_road_2_bignum_api(u8 *pool, u64 pool_cap) {
  if (pool_cap < 262144ULL) { return 0ULL; }
  u64 h = sundance_lira_ctx_new(pool, pool_cap, 16u, 128u, 4096u);
  if (h == 0ULL) { return 401ULL; }
  BiPool *bp = reinterpret_cast<BiPool *>(sundance_lira_get_pool(h));
  if (bp == nullptr || sundance_lira_ensure_pool(h, 512ULL) == 0u) { return 402ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(h)->tab;
  u32 x = sundance_lira_add_var(h, 1u, 100u, 1u);
  tab->limb_scr[0u] = 0ULL;
  tab->limb_scr[1u] = 1ULL << 36ULL;
  u64 pos_2_100 = bi_pack_limbs(bp, 0ULL, &tab->limb_scr[0u], 2ULL);
  u64 neg_2_100 = bi_pack_limbs(bp, 1ULL, &tab->limb_scr[0u], 2ULL);
  if (pos_2_100 == BI_OOM || neg_2_100 == BI_OOM) { return 403ULL; }
  u32 *vs = reinterpret_cast<u32 *>(&tab->limb_scr[360u]);
  u64 *bs = &tab->limb_scr[384u];
  vs[0u] = x; bs[0u] = BI_ONE;
  u32 h_ub = sundance_lira_add_hyp_bignum(h, 0u, neg_2_100, vs, bs, 1u);
  vs[0u] = x; bs[0u] = BI_NEG_ONE;
  u32 h_lb = sundance_lira_add_hyp_bignum(h, 0u, pos_2_100, vs, bs, 1u);
  if (h_ub == LIRA_NONE || h_lb == LIRA_NONE) { return 404ULL; }
  if (sundance_lira_add_hyp_bignum(h, 0u, BI_OOM, vs, bs, 1u) != LIRA_NONE) { return 405ULL; }
  sundance_lira_assert_hyp(h, h_ub);
  sundance_lira_assert_hyp(h, h_lb);
  if (sundance_lira_check_lira(h) != 10ULL) { return 406ULL; }
  u64 *m_nd = &tab->limb_scr[416u];
  if (sundance_lira_get_model_bignum(h, x, m_nd) != 1u) { return 407ULL; }
  if (bi_cmp(bp, m_nd[0u], pos_2_100) != 0 || m_nd[1u] != BI_ONE) { return 408ULL; }
  i64 *i_nd = reinterpret_cast<i64 *>(&tab->limb_scr[424u]);
  if (sundance_lira_get_model_i64(h, x, i_nd) != 0u) { return 409ULL; }
  sundance_lira_push(h);
  u64 pos_p1 = bi_add(bp, pos_2_100, BI_ONE);
  if (pos_p1 == BI_OOM) { return 410ULL; }
  vs[0u] = x; bs[0u] = BI_NEG_ONE;
  u32 h_bad = sundance_lira_add_hyp_bignum(h, 0u, pos_p1, vs, bs, 1u);
  if (h_bad == LIRA_NONE) { return 411ULL; }
  sundance_lira_assert_hyp(h, h_bad);
  if (sundance_lira_check_lira(h) != 20ULL) { return 412ULL; }
  sundance_lira_backtrack(h, 0u);
  if (sundance_lira_check_lira(h) != 10ULL) { return 413ULL; }
  return 10ULL;
}

} // namespace sundance::lira
"

private def testSuiteMod : LeanQbe.T.Module :=
  { fns := sundanceLiraFullFns ++ lira_test_scens_fns ++ lira_regress_scens_fns
    externs := []
    exits := [] }

#guard testSuiteMod.checkAcyclic == true
#guard testSuiteMod.externs.isEmpty

/-! ## 3. Live `FlatInterp`/`FastInterp` Parity & Verified `GrindCheckers.Linarith` Checks -/

private def extractMemBytes (m : Mem 64) (base len : Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    ba := ba.push ((m.get? (BitVec.ofNat 64 (base + i))).getD 0)
  return ba

private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  let b (k : Nat) : UInt32 := (if off + k < ba.size then ba.get! (off + k) else 0).toUInt32
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)

/-- Cross-check an `LFK1` `(prob, cert)` pair via BOTH verified `Pack64` `FastInterp` (`lfkUnit`,
`lfkSpec6At`, `LimbKernel`) AND `FlatInterp` (`lfk_check_bytes`). -/
private def verifyLfk1Bytes (label : String) (probBA certBA : ByteArray)
    (expectedRc : UInt64 := 1) : IO Unit := do
  let nVars := if probBA.size >= 8 then (readU32LE probBA 4).toNat else 8
  let maxLimbs := Nat.max 1 (if certBA.size >= 8 then (readU32LE certBA 4).toNat else 1)
  let workLen := Nat.max 4096 (lfkWorkBytes (nVars + 4) (maxLimbs + 2))
  match hc : FastInterp.compile lfkUnit.mod with
  | .error e => throw (IO.userError s!"compile lfkUnit failed: {reprStr e}")
  | .ok _ =>
    if hdom : lfkCanon3Dom workLen #[probBA.data.toList, certBA.data.toList] = true then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        let V := (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem
          (lfkSpec6At workLen) hc).slotAlloc.fuse
        let rcFi := runFastInterpPackedRc V V.pack64 probBA certBA workLen ⟨rfl, hdom⟩ hFit
        unless rcFi == expectedRc do
          throw (IO.userError s!"{label} (lfkProc Pack64): got {rcFi}, expected {expectedRc}")
      else throw (IO.userError s!"{label}: USize overflow")
    else throw (IO.userError s!"{label}: lfkCanon3Dom failed")
  -- Also cross-check via reference `FlatInterp` on `lfkModule`
  let pBase := 0x1000
  let cBase := pBase + probBA.size + 64
  let wBase := cBase + certBA.size + 64
  let mut memArr : Array UInt8 := Array.replicate (wBase + workLen + 64) 0
  for i in [0:probBA.size] do memArr := memArr.set! (pBase + i) (probBA.get! i)
  for i in [0:certBA.size] do memArr := memArr.set! (cBase + i) (certBA.get! i)
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (BitVec.ofNat 64 pBase, BitVec.ofNat 64 probBA.size,
     BitVec.ofNat 64 cBase, BitVec.ofNat 64 certBA.size,
     BitVec.ofNat 64 wBase, BitVec.ofNat 64 workLen, ())
  match interpModule lfkModule 2000000 "lfk_check_bytes"
      [i64, i64, i64, i64, i64, i64] [i64] args (memArr.toList.At 0#64) with
  | .ok (rcFlat, ()) _ =>
    unless rcFlat.toNat.toUInt64 == expectedRc do
      throw (IO.userError s!"{label} (FlatInterp lfk): got {rcFlat}, expected {expectedRc}")
  | _ => throw (IO.userError s!"{label}: FlatInterp lfk_check_bytes failed")

/-- Cross-check an `ORD1` `prob` via BOTH verified `Pack64` `FastInterp` (`orderUnit`,
`orderSpec6At`) AND `FlatInterp` (`order_check_unsat_bytes`). -/
private def verifyOrd1Bytes (label : String) (probBA : ByteArray)
    (expectedRc : UInt64 := 1) : IO Unit := do
  let nVars := if probBA.size >= 8 then (readU32LE probBA 4).toNat else 8
  let workLen := Nat.max 1024 (orderWorkBytes (nVars + 4))
  match hc : FastInterp.compile orderUnit.mod with
  | .error e => throw (IO.userError s!"compile orderUnit failed: {reprStr e}")
  | .ok _ =>
    if hdom : orderCanon3Dom workLen #[probBA.data.toList, []] = true then
      if hFit : probBA.size + ByteArray.empty.size + workLen < USize.size then
        let V := (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
          (orderSpec6At workLen) hc).slotAlloc.fuse
        let rcFi := runFastInterpPackedRc V V.pack64 probBA ByteArray.empty workLen
          ⟨rfl, hdom⟩ hFit
        unless rcFi == expectedRc do
          throw (IO.userError s!"{label} (orderProc Pack64): got {rcFi}, expected {expectedRc}")
      else throw (IO.userError s!"{label}: USize overflow")
    else throw (IO.userError s!"{label}: orderCanon3Dom failed")
  let pBase := 0x1000
  let wBase := pBase + probBA.size + 64
  let mut memArr : Array UInt8 := Array.replicate (wBase + workLen + 64) 0
  for i in [0:probBA.size] do memArr := memArr.set! (pBase + i) (probBA.get! i)
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (BitVec.ofNat 64 pBase, BitVec.ofNat 64 probBA.size, 0#64, 0#64,
     BitVec.ofNat 64 wBase, BitVec.ofNat 64 workLen, ())
  match interpModule ordC0_module 1000000 "order_check_unsat_bytes"
      [i64, i64, i64, i64, i64, i64] [i64] args (memArr.toList.At 0#64) with
  | .ok (rcFlat, ()) _ =>
    unless rcFlat.toNat.toUInt64 == expectedRc do
      throw (IO.userError s!"{label} (FlatInterp ord): got {rcFlat}, expected {expectedRc}")
  | _ => throw (IO.userError s!"{label}: FlatInterp order_check_unsat_bytes failed")

/-- Parse a witness bundle emitted by `sundance_lira_emit_witness` and verify 100% of leaf
`ORD1`/`LFK1` payloads via `orderProc`/`lfkProc`. -/
private def verifyWitnessBundle (label : String) (ba : ByteArray)
    (wantKind? : Option UInt32 := none) (wantFlagBit? : Option UInt32 := none) : IO Unit := do
  let wkind := readU32LE ba 0
  let nLeaves := (readU32LE ba 4).toNat
  let flagsMask := readU32LE ba 12
  if let some wk := wantKind? then
    unless wkind == wk do
      throw (IO.userError s!"{label}: witness kind {wkind} != expected {wk}")
  if let some fb := wantFlagBit? then
    unless (flagsMask &&& fb) != 0 do
      throw (IO.userError s!"{label}: flagsMask {flagsMask} missing expected bit {fb}")
  unless nLeaves >= 1 do
    throw (IO.userError s!"{label}: expected >= 1 leaf, got {nLeaves}")
  let mut cur := 16
  for li in [0:nLeaves] do
    let plen := (readU32LE ba cur).toNat
    let clen := (readU32LE ba (cur + 4)).toNat
    let pBA := ba.extract (cur + 8) (cur + 8 + plen)
    let cBA := ba.extract (cur + 8 + plen) (cur + 8 + plen + clen)
    if wkind == 1 then
      unless clen == 0 do throw (IO.userError s!"{label}: ORD1 must have clen == 0")
      verifyOrd1Bytes s!"{label}/ord1#{li}" pBA 1
    else
      verifyLfk1Bytes s!"{label}/lfk1#{li}" pBA cBA 1
    cur := cur + 8 + plen + clen

private def run4BothParity (fn : Sym) (poolCap outCap : Nat) : IO (UInt64 × ByteArray) := do
  let outBase := poolCap + 64
  let m0 : Mem 64 := (List.replicate (outBase + outCap + 64) (0 : UInt8)).At 0#64
  let args : Tup Val [i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 poolCap, BitVec.ofNat 64 outBase, BitVec.ofNat 64 outCap, ())
  let (rcFlat, outFlat) ← match interpModule testSuiteMod 8000000 fn
      [i64, i64, i64, i64] [i64] args m0 with
    | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase outCap)
    | _ => throw (IO.userError s!"{fn}: FlatInterp failed")
  let prog0 ← match FastInterp.compile testSuiteMod with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile: {repr e}")
  for fused in [false, true] do
    let prog := if fused then FastInterp.fuse prog0 else prog0
    let st0 := FastInterp.AVM.init prog fn
      [0, poolCap.toUInt64, outBase.toUInt64, outCap.toUInt64] m0
    match FastInterp.AVM.run prog 8000000 st0 with
    | .done [rcFi] m' =>
      let outFi := extractMemBytes m' outBase outCap
      unless rcFi == rcFlat && outFi.data == outFlat.data do
        throw (IO.userError s!"{fn}: FlatInterp/FastInterp(fused={fused}) parity mismatch!")
    | _ => throw (IO.userError s!"{fn}: FastInterp(fused={fused}) failed")
  return (rcFlat, outFlat)

#eval show IO Unit from do
  let poolSz := 262144

  -- 1. Scenario 1: Difference-logic negative cycle -> ORD1 + CPCP (StepOp.subLfk, flags=1)
  let (r1, out1) ← run4BothParity "scen_ord1_diff_logic" poolSz 2048
  unless (r1 &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_ord1_diff_logic expected 20, got {r1 &&& 0xFFFFFFFF}")
  verifyWitnessBundle "scen_ord1_diff_logic" out1 (some 1) none
  let plen1 := (readU32LE out1 16).toNat
  let ordBA := out1.extract 24 (24 + plen1)
  -- Tamper ALL edge weights k to +100 so negative cycle disappears and orderProc returns 0!
  let mut tamperedOrd := ordBA
  let nOrdEdges := (readU32LE ordBA 8).toNat
  for ei in [0:nOrdEdges] do
    let koff := 16 + ei * 16 + 8
    tamperedOrd := tamperedOrd.set! koff 100
    for bi in [1:8] do
      tamperedOrd := tamperedOrd.set! (koff + bi) 0
  verifyOrd1Bytes "scen_ord1_tampered_reject" tamperedOrd 0
  let cpcpLen1 := (r1 >>> 32).toNat
  match decodeCertBytes? (out1.extract 1024 (1024 + cpcpLen1)).data.toList with
  | none => throw (IO.userError "scen_ord1_diff_logic: decodeCertBytes? failed")
  | some cert =>
    unless cert.steps.size == 1 &&
        cert.steps[0]!.hdr.concl == noneId &&
        routeAuxSubKind cert.steps[0]!.hdr.opc cert.steps[0]!.hdr.flags == some .ord1 do
      throw (IO.userError "scen_ord1_diff_logic: unexpected CPCP step routing")
    let aux1 := ByteArray.mk cert.aux.toArray
    let nOrdVars := (readU32LE aux1 4).toNat
    let ordLen := (cert.steps[0]!.args[1]!).toNat
    let vmapOff := LeanQbe.T.Examples.Cpc.Wire.align8 ordLen
    unless nOrdVars == 3 && vmapOff + (nOrdVars + 2) * 4 <= aux1.size &&
        readU32LE aux1 vmapOff == 0 && readU32LE aux1 (vmapOff + 4) == 0 do
      throw (IO.userError "scen_ord1_diff_logic: malformed ORD1 vmap in AUX")
    for ov in [0:nOrdVars] do
      let tid := readU32LE aux1 (vmapOff + (2 + ov) * 4)
      unless tid == 10 || tid == 11 || tid == 12 do
        throw (IO.userError s!"scen_ord1_diff_logic: unexpected ORD1 vmap tid {tid}")

  -- 2. Scenario 2: QF_LRA QDelta strict (<) + EqElim + rational LCM -> LFK1 (flags=0)
  let (r2, out2) ← run4BothParity "scen_lra_qdelta_eqelim" poolSz 2048
  unless (r2 &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_lra_qdelta_eqelim expected 20, got {r2 &&& 0xFFFFFFFF}")
  verifyWitnessBundle "scen_lra_qdelta_eqelim" out2 (some 2) (some 1)
  let p2Len := (readU32LE out2 16).toNat
  let c2Len := (readU32LE out2 20).toNat
  let p2BA := out2.extract 24 (24 + p2Len)
  let c2BA := out2.extract (24 + p2Len) (24 + p2Len + c2Len)
  let badC2 := c2BA.set! 16 ((c2BA.get! 16) + 1)
  verifyLfk1Bytes "scen_lra_tampered_cert_reject" p2BA badC2 0

  -- 3. Scenario 3: (2^35)^3 = 2^105 (> 2^63) multi-limb BigInt Farkas -> LFK1 (flags=1)!
  let outBase3 := poolSz + 64
  let m3 : Mem 64 := (List.replicate (outBase3 + 2048 + 64) (0 : UInt8)).At 0#64
  let (r3Flat, out3Flat) ← match interpModule testSuiteMod 8000000 "scen_lfk_bignum_chain"
      [i64, i64, i64, i64, i32, i32] [i64]
      (0#64, BitVec.ofNat 64 poolSz, BitVec.ofNat 64 outBase3, 2048#64, 3#32, 35#32, ()) m3 with
    | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase3 2048)
    | _ => throw (IO.userError "scen_lfk_bignum_chain: FlatInterp failed")
  let prog0 ← match FastInterp.compile testSuiteMod with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile: {repr e}")
  let progF := FastInterp.fuse prog0
  for p in [prog0, progF] do
    match FastInterp.AVM.run p 8000000 (FastInterp.AVM.init p "scen_lfk_bignum_chain"
        [0, poolSz.toUInt64, outBase3.toUInt64, 2048, 3, 35] m3) with
    | .done [r3Fi] m' =>
      unless r3Fi == r3Flat && (extractMemBytes m' outBase3 2048).data == out3Flat.data do
        throw (IO.userError "scen_lfk_bignum_chain: FlatInterp/FastInterp parity mismatch!")
    | _ => throw (IO.userError "scen_lfk_bignum_chain: FastInterp failed")
  unless (r3Flat &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_lfk_bignum_chain expected 20, got {r3Flat}")
  verifyWitnessBundle "scen_lfk_bignum_chain(2^105)" out3Flat (some 2) (some 2)

  -- 4. Scenario 4: QF_LIA iterative B&B pruned tree -> CPCP BbTreeNode[] + vmap + LFK1!
  let (r4, out4) ← run4BothParity "scen_lia_bb_pruned_tree" poolSz 4096
  unless (r4 &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_lia_bb_pruned_tree expected 20, got {r4 &&& 0xFFFFFFFF}")
  verifyWitnessBundle "scen_lia_bb_pruned_tree" out4 (some 3) (some 1)
  let cpcpLen4 := (r4 >>> 32).toNat
  match decodeCertBytes? (out4.extract 2048 (2048 + cpcpLen4)).data.toList with
  | none => throw (IO.userError "scen_lia_bb_pruned_tree: decodeCertBytes? failed")
  | some cert =>
    let hasTight := cert.steps.any (fun s => s.hdr.opc == 0x0093 || s.hdr.opc == 0x0094)
    unless !hasTight && cert.steps.size == 1 do
      throw (IO.userError "scen_lia_bb_pruned_tree: unexpected standalone TIGHT steps in CPCP")
    let lastStep := cert.steps[0]!
    unless lastStep.hdr.concl == noneId &&
        routeAuxSubKind lastStep.hdr.opc lastStep.hdr.flags == some .liaBb do
      throw (IO.userError "scen_lia_bb_pruned_tree: bad subLia step header")
    match lastStep.subLiaBbArgs? with
    | none => throw (IO.userError "scen_lia_bb_pruned_tree: bad subLiaBbArgs")
    | some bbArgs =>
      match decodeBbTree? cert.aux bbArgs.treeOff bbArgs.nNodes with
      | none => throw (IO.userError "scen_lia_bb_pruned_tree: decodeBbTree? failed")
      | some nodes =>
        unless nodes.size >= 3 && bbArgs.rootIdx + 1 == nodes.size do
          throw (IO.userError "scen_lia_bb_pruned_tree: invalid B&B tree size/root")
        let auxBA := ByteArray.mk cert.aux.toArray
        for idx in [0:nodes.size] do
          let nd := nodes[idx]!
          match nd.tag with
          | .leafLfk =>
            let pBA := auxBA.extract nd.w1.toNat (nd.w1.toNat + nd.w2.toNat)
            let cBA := auxBA.extract nd.w3.toNat (nd.w3.toNat + nd.w4.toNat)
            verifyLfk1Bytes s!"cpcp_bb_leaf#{idx}" pBA cBA 1
            let lfkNVars := (readU32LE pBA 4).toNat
            let vOff := LeanQbe.T.Examples.Cpc.Wire.align8 (nd.w3.toNat + nd.w4.toNat)
            unless lfkNVars >= 2 && vOff + (lfkNVars + 1) * 4 <= auxBA.size &&
                readU32LE auxBA vOff == 0 && readU32LE auxBA (vOff + 4) == 0 do
              throw (IO.userError s!"scen_lia_bb_pruned_tree: missing/invalid leaf#{idx} vmap")
            for lv in [1:lfkNVars] do
              let vtid := readU32LE auxBA (vOff + (1 + lv) * 4)
              unless vtid == 30 || vtid == 31 do
                throw (IO.userError s!"scen_lia_bb_pruned_tree: bad leaf vmap tid {vtid}")
          | .splitInt =>
            unless nd.w4.toNat < idx && nd.w5.toNat < idx do
              throw (IO.userError "scen_lia_bb_pruned_tree: non-topological splitInt children!")
            unless (nd.w1 == 30 || nd.w1 == 31) && nd.w2.toNat < cert.litX.size &&
                bbSplitBound cert.litX nd == 0 do
              throw (IO.userError "scen_lia_bb_pruned_tree: splitInt StepSound.bbSplitBound fail")

  -- 5. Scenario 5: Mixed QF_LIRA SAT + Nelson-Oppen discovery + SimplexScopeGuard RAII + trichotomy
  let m5 : Mem 64 := (List.replicate (poolSz + 64) (0 : UInt8)).At 0#64
  let rc5Flat ← match interpModule testSuiteMod 6000000 "scen_lira_mixed_sat_no"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolSz, ()) m5 with
    | .ok (r, ()) _ => pure r.toNat.toUInt64
    | _ => throw (IO.userError "scen_lira_mixed_sat_no: FlatInterp failed")
  match FastInterp.AVM.run progF 6000000 (FastInterp.AVM.init progF "scen_lira_mixed_sat_no"
      [0, poolSz.toUInt64] m5) with
  | .done [rc5Fi] _ =>
    unless rc5Flat == 10 && rc5Fi == 10 do
      throw (IO.userError s!"scen_lira_mixed_sat_no failed: flat={rc5Flat}, fast={rc5Fi}")
  | _ => throw (IO.userError "scen_lira_mixed_sat_no: FastInterp failed")

  -- 6. Scenario 6: Raw SMT-LIB2 E2E (`lia_examples/inst_2_3_unsat.smt2`) in FlatInterp & FastInterp
  let smt2Bytes := ("(set-logic QF_LRA)\n(declare-fun x0 () Real)\n(declare-fun x1 () Real)\n" ++
    "(assert (<= x0 0))\n(assert (<= x1 0))\n(assert (>= (+ x0 x1) 1))\n").toUTF8
  let inBase := 0x100
  let outBase := 0x1000
  let outCap := 1024
  let heapBase := 0x2000
  let heapCap := 1048576
  let mut mem6 : Array UInt8 := Array.replicate (heapBase + heapCap + 64) 0
  for i in [0:smt2Bytes.size] do mem6 := mem6.set! (inBase + i) (smt2Bytes.get! i)
  let m6 : Mem 64 := mem6.toList.At 0#64
  let (rc6Flat, out6Flat) ← match interpModule testSuiteMod 12000000 "sundance_lira_solve_smt2"
      [i64, i64, i64, i64, i64, i64] [i64]
      (BitVec.ofNat 64 inBase, BitVec.ofNat 64 smt2Bytes.size,
       BitVec.ofNat 64 outBase, BitVec.ofNat 64 outCap,
       BitVec.ofNat 64 heapBase, BitVec.ofNat 64 heapCap, ()) m6 with
    | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase outCap)
    | _ => throw (IO.userError "sundance_lira_solve_smt2: FlatInterp failed")
  match FastInterp.AVM.run progF 12000000 (FastInterp.AVM.init progF "sundance_lira_solve_smt2"
      [inBase.toUInt64, smt2Bytes.size.toUInt64, outBase.toUInt64, outCap.toUInt64,
       heapBase.toUInt64, heapCap.toUInt64] m6) with
  | .done [rc6Fi] m' =>
    unless rc6Flat == 20 && rc6Fi == 20 &&
        (extractMemBytes m' outBase outCap).data == out6Flat.data do
      throw (IO.userError "sundance_lira_solve_smt2: FlatInterp/FastInterp parity mismatch!")
  | _ => throw (IO.userError "sundance_lira_solve_smt2: FastInterp failed")
  verifyWitnessBundle "smt2_inst_2_3_unsat" out6Flat none none

/-! ## 3b. S-1, S-2, S-3 Soundness Regression Tests (`FlatInterp` & `FastInterp` Parity) -/

private def setU32LE (arr : Array UInt8) (off : Nat) (v : UInt32) : Array UInt8 :=
  Id.run do
    let mut a := arr
    for k in [0:4] do
      a := a.set! (off + k) ((v >>> (k * 8).toUInt32) &&& 0xFF).toUInt8
    return a

private def setU64LE (arr : Array UInt8) (off : Nat) (v : UInt64) : Array UInt8 :=
  Id.run do
    let mut a := arr
    for k in [0:8] do
      a := a.set! (off + k) ((v >>> (k * 8).toUInt64) &&& 0xFF).toUInt8
    return a

private def runSmt2BothParity (progF : FastInterp.Prog) (label : String)
    (inBytes : ByteArray) (maxLoops : UInt32 := 4096) : IO (UInt64 × ByteArray) := do
  let inBase := 0x100
  let outBase := 0x2000
  let outCap := 1024
  let cfgBase := 0x2F00
  let heapBase := 0x3000
  let heapCap := 524288
  let mut memArr : Array UInt8 := Array.replicate (heapBase + heapCap + 64) 0
  for i in [0:inBytes.size] do memArr := memArr.set! (inBase + i) (inBytes.get! i)
  memArr := setU64LE memArr cfgBase heapCap.toUInt64
  memArr := setU64LE memArr (cfgBase + 8) outCap.toUInt64
  memArr := setU32LE memArr (cfgBase + 16) maxLoops
  memArr := setU32LE memArr (cfgBase + 20) 64
  memArr := setU32LE memArr (cfgBase + 24) 4096
  memArr := setU32LE memArr (cfgBase + 28) 8192
  let m0 : Mem 64 := memArr.toList.At 0#64
  let fnName : Sym := if maxLoops == 4096 then "sundance_lira_solve_smt2"
    else "sundance_lira_solve_smt2_cfg"
  let (rcFlat, outFlat) ←
    if maxLoops == 4096 then
      match interpModule testSuiteMod 12000000 fnName
          [i64, i64, i64, i64, i64, i64] [i64]
          (BitVec.ofNat 64 inBase, BitVec.ofNat 64 inBytes.size,
           BitVec.ofNat 64 outBase, BitVec.ofNat 64 outCap,
           BitVec.ofNat 64 heapBase, BitVec.ofNat 64 heapCap, ()) m0 with
        | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase outCap)
        | _ => throw (IO.userError s!"{label}: FlatInterp failed")
    else
      match interpModule testSuiteMod 12000000 fnName
          [i64, i64, i64, i64, i64] [i64]
          (BitVec.ofNat 64 inBase, BitVec.ofNat 64 inBytes.size,
           BitVec.ofNat 64 outBase, BitVec.ofNat 64 heapBase,
           BitVec.ofNat 64 cfgBase, ()) m0 with
        | .ok (r, ()) m' => pure (r.toNat.toUInt64, extractMemBytes m' outBase outCap)
        | _ => throw (IO.userError s!"{label}: FlatInterp cfg failed")
  let fiArgs : List UInt64 :=
    if maxLoops == 4096 then
      [inBase.toUInt64, inBytes.size.toUInt64, outBase.toUInt64, outCap.toUInt64,
       heapBase.toUInt64, heapCap.toUInt64]
    else
      [inBase.toUInt64, inBytes.size.toUInt64, outBase.toUInt64, heapBase.toUInt64,
       cfgBase.toUInt64]
  match FastInterp.AVM.run progF 12000000 (FastInterp.AVM.init progF fnName fiArgs m0) with
  | .done [rcFi] m' =>
    unless rcFi == rcFlat && (extractMemBytes m' outBase outCap).data == outFlat.data do
      throw (IO.userError s!"{label}: FlatInterp/FastInterp parity mismatch!")
  | _ => throw (IO.userError s!"{label}: FastInterp failed")
  return (rcFlat, outFlat)

#eval show IO Unit from do
  let poolSz := 262144
  let prog0 ← match FastInterp.compile testSuiteMod with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile: {repr e}")
  let progF := FastInterp.fuse prog0

  -- 1. S-1(a): PROB-bound CPCP B&B cert (ASSUME steps + PROB.lits / CERT.litX + bbSplitBound)
  let (rS1a, outS1a) ← run4BothParity "scen_s1_prob_bound_cpcp" poolSz 4096
  let clenA := (rS1a >>> 32).toNat
  let clenC := (rS1a &&& 0xFFFFFFFF).toNat
  unless clenA >= 64 && clenC >= 64 do
    throw (IO.userError s!"scen_s1_prob_bound_cpcp failed: clenA={clenA}, clenC={clenC}")
  match decodeCertBytes? (outS1a.extract 0 clenA).data.toList,
        decodeCertBytes? (outS1a.extract 2048 (2048 + clenC)).data.toList with
  | some certA, some certC =>
    -- certA: split mag 0 resolved in PROB.lits #[2, 1, 0] at index 2 -> nLitX == 0!
    unless certA.hdr.nLitX == 0 && certA.steps.size == 5 do
      throw (IO.userError "certA: expected nLitX=0 and 4 ASSUME + 1 SUB_LIA steps")
    let mut seenMask : Nat := 0
    for p in [0:4] do
      let asStep := certA.steps[p]!
      unless asStep.hdr.opc == StepOp.assume.toUInt16 &&
          asStep.prems.isEmpty && asStep.args.size == 1 do
        throw (IO.userError s!"certA: bad ASSUME step {p}")
      let aidx := asStep.args[0]!.toNat
      unless aidx < 4 && asStep.hdr.concl.toNat == 4 + aidx do
        throw (IO.userError s!"certA: bad ASSUME concl/aidx at {p}")
      seenMask := seenMask ||| (1 <<< aidx)
    unless seenMask == 0xF do
      throw (IO.userError s!"certA: expected 4 distinct ASSUME indices, got mask {seenMask}")
    let subStepA := certA.steps[4]!
    unless routeAuxSubKind subStepA.hdr.opc subStepA.hdr.flags == some .liaBb &&
        subStepA.hdr.concl == 1 && subStepA.prems == #[0, 1, 2, 3] do
      throw (IO.userError "certA: bad SUB_LIA concl/prems")
    match subStepA.subLiaBbArgs? >>= fun a => decodeBbTree? certA.aux a.treeOff a.nNodes with
    | none => throw (IO.userError "certA: decodeBbTree? failed")
    | some nodesA =>
      let probLitsA : Array UInt64 := #[2, 1, 0]
      for nd in nodesA do
        if nd.tag == .splitInt then
          unless nd.w2 == 2 && bbSplitBound probLitsA nd == 0 &&
              bbSplitBound (probLitsA ++ certA.litX) nd == 0 do
            throw (IO.userError "certA: splitInt PROB.lits bbSplitBound mismatch!")
    -- certC: split mag 0 appended to CERT.litX after PROB.lits #[2, 1] -> nLitX == 1, w2 == 2!
    unless certC.hdr.nLitX == 1 && certC.litX == #[0] && certC.steps.size == 5 do
      throw (IO.userError "certC: expected nLitX=1 with litX=#[0]")
    match certC.steps[4]!.subLiaBbArgs? >>= fun a => decodeBbTree? certC.aux a.treeOff a.nNodes with
    | none => throw (IO.userError "certC: decodeBbTree? failed")
    | some nodesC =>
      let extLitsC : Array UInt64 := #[2, 1] ++ certC.litX
      for nd in nodesC do
        if nd.tag == .splitInt then
          unless nd.w2 == 2 && bbSplitBound extLitsC nd == 0 do
            throw (IO.userError "certC: splitInt extendDag lits bbSplitBound mismatch!")
  | _, _ => throw (IO.userError "scen_s1_prob_bound_cpcp: decodeCertBytes? failed")

  -- 2. S-1(b): Multi-limb (> 2^64) floor_bi fails closed on CPCP emission (no mod-2^64 truncation!)
  let (rS1b, _) ← run4BothParity "scen_s1_multilimb_floor_failclosed" 524288 2048
  unless rS1b == 20 do
    throw (IO.userError s!"scen_s1_multilimb_floor_failclosed expected 20, got {rS1b}")

  -- 3. S-3: Incremental post-slack integer B&B + Nelson-Oppen on eliminated variables
  let mS3 : Mem 64 := (List.replicate (524288 + 64) (0 : UInt8)).At 0#64
  let rcS3Flat ← match interpModule testSuiteMod 10000000 "scen_s3_post_slack_and_eqelim_no"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 524288, ()) mS3 with
    | .ok (r, ()) _ => pure r.toNat.toUInt64
    | _ => throw (IO.userError "scen_s3_post_slack_and_eqelim_no: FlatInterp failed")
  match FastInterp.AVM.run progF 10000000 (FastInterp.AVM.init progF
      "scen_s3_post_slack_and_eqelim_no" [0, 524288] mS3) with
  | .done [rcS3Fi] _ =>
    unless rcS3Flat == 10 && rcS3Fi == 10 do
      throw (IO.userError s!"scen_s3_post_slack_and_eqelim_no failed: {rcS3Flat} / {rcS3Fi}")
  | _ => throw (IO.userError "scen_s3_post_slack_and_eqelim_no: FastInterp failed")

  -- 4. S-2(a): (= x y) ∧ (distinct x y) MUST be UNSAT (20), NEVER false SAT (10)!
  let (rcDist, outDist) ← runSmt2BothParity progF "s2_eq_and_distinct"
    ("(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n" ++
     "(assert (and (= x y) (distinct x y)))\n").toUTF8
  unless rcDist == 20 do
    throw (IO.userError s!"s2_eq_and_distinct expected UNSAT(20), got {rcDist}")
  verifyWitnessBundle "s2_eq_and_distinct" outDist none none

  -- 5. S-2(b): Unsupported ops fail closed (0 = UNKNOWN); exact linearizations solve (10/20)!
  for (lbl, smt, expRc) in
      [ ("s2_bool_uf_unsat",
         "(set-logic ALL)\n(declare-fun p (Int) Bool)\n" ++
         "(assert (and (p 0) (not (p 0))))\n", 0)
      , ("s2_array_failclosed",
         "(set-logic QF_AX)\n(declare-const a (Array Int Int))\n" ++
         "(assert (= (select (store a 0 1) 0) 2))\n", 0)
      , ("s2_nl_failclosed",
         "(set-logic QF_NIA)\n(declare-const x Int)\n(assert (= (* x x) (- 1)))\n", 0)
      , ("sr2_abs_unsat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< (abs x) 0))\n", 20)
      , ("sr2_abs_sat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n" ++
         "(assert (= (abs x) 5))\n(assert (< x 0))\n", 10)
      , ("sr2_to_int_unsat",
         "(set-logic QF_LIRA)\n(declare-const r Real)\n" ++
         "(assert (and (= r 0.5) (= (to_int r) 5)))\n", 20)
      , ("sr2_is_int_unsat",
         "(set-logic QF_LIRA)\n(declare-const r Real)\n" ++
         "(assert (and (= r 0.5) (is_int r)))\n", 20)
      , ("sr2_is_int_sat",
         "(set-logic QF_LIRA)\n(declare-const r Real)\n" ++
         "(assert (and (> r 1.0) (< r 2.0) (not (is_int r))))\n", 10)
      , ("sr2_ite_unsat",
         "(set-logic QF_LIA)\n(declare-const c Bool)\n(assert (= (ite c 1 2) 3))\n", 20)
      , ("sr2_ite_sat",
         "(set-logic QF_LIA)\n(declare-const c Bool)\n(declare-const y Int)\n" ++
         "(assert (= y (ite c 10 20)))\n(assert (= y 20))\n", 10)
      , ("sr2_div_mod_quad_sat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n" ++
         "(assert (= x (- 7)))\n(assert (= (div x 3) (- 3)))\n" ++
         "(assert (= (mod x 3) 2))\n(assert ((_ divisible 3) (+ x 1)))\n", 10)
      , ("sr2_divisible_unsat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n" ++
         "(assert (= x 7))\n(assert ((_ divisible 3) x))\n", 20)
      , ("sr2_bigrat_128_sat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n" ++
         "(assert (= x 100000000000000000000))\n" ++
         "(assert (= (+ x 1) 100000000000000000001))\n", 10)
      , ("sr2_bigrat_128_unsat",
         "(set-logic QF_LIA)\n(declare-const x Int)\n" ++
         "(assert (>= x 100000000000000000000))\n" ++
         "(assert (< x 100000000000000000000))\n", 20) ] do
    let (rcU, _) ← runSmt2BothParity progF lbl smt.toUTF8
    unless rcU == expRc do
      throw (IO.userError s!"{lbl}: expected {expRc}, got {rcU}")

  -- Configurable max_loops via sundance_lira_solve_smt2_cfg (1 -> UNKNOWN(0), 128 -> UNSAT(20))
  let cfgSmt := ("(set-logic QF_LIA)\n(declare-const a Int)\n" ++
    "(assert (or (= a 1) (= a 2)))\n(assert (= a 3))\n").toUTF8
  let (rcCfg1, _) ← runSmt2BothParity progF "sr2_cfg_loops_1" cfgSmt 1
  unless rcCfg1 == 0 do
    throw (IO.userError s!"sr2_cfg_loops_1: expected 0, got {rcCfg1}")
  let (rcCfg128, _) ← runSmt2BothParity progF "sr2_cfg_loops_128" cfgSmt 128
  unless rcCfg128 == 20 do
    throw (IO.userError s!"sr2_cfg_loops_128: expected 20, got {rcCfg128}")

  -- Programmatic BigNum C API test in FlatInterp + FastInterp
  let mSr2 : Mem 64 := (List.replicate (524288 + 64) (0 : UInt8)).At 0#64
  let rcSr2Flat ← match interpModule testSuiteMod 10000000 "scen_sun_road_2_bignum_api"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 524288, ()) mSr2 with
    | .ok (r, ()) _ => pure r.toNat.toUInt64
    | _ => throw (IO.userError "scen_sun_road_2_bignum_api: FlatInterp failed")
  match FastInterp.AVM.run progF 10000000 (FastInterp.AVM.init progF
      "scen_sun_road_2_bignum_api" [0, 524288] mSr2) with
  | .done [rcSr2Fi] _ =>
    unless rcSr2Flat == 10 && rcSr2Fi == 10 do
      throw (IO.userError s!"scen_sun_road_2_bignum_api failed: {rcSr2Flat} / {rcSr2Fi}")
  | _ => throw (IO.userError "scen_sun_road_2_bignum_api: FastInterp failed")

  -- 6. S-2(c): Malformed CPC1 REAL_LIT (a1==1, legacy a1==2, unreduced gcd!=1) vs canonical 5-limb!
  let badSorts : Array SortRec :=
    #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩, ⟨2, .real, 0, 0⟩]
  let badNodes : Array NodeRec :=
    #[ ⟨0, 0, NodeOp.boolTrue.toUInt16, .inline0, 0⟩
     , ⟨0, 0, NodeOp.boolFalse.toUInt16, .inline0, 0⟩
     , ⟨0, 1, NodeOp.realLit.toUInt16, .literal, 2⟩
     , ⟨2, 2, NodeOp.eq.toUInt16, .inline2, 0⟩ ]
  let badProb := mkSundanceProb badSorts #[] badNodes #[] #[42] #[3] #[]
  let badProbBA := ByteArray.mk (encodeProbBytes badProb).toArray
  let (rcBadReal, _) ← runSmt2BothParity progF "s2_cpc1_reallit_a1_eq_1" badProbBA
  unless rcBadReal == 0 do
    throw (IO.userError s!"s2_cpc1_reallit_a1_eq_1: expected fail-closed 0, got {rcBadReal}")

  -- Legacy 2-limb REAL_LIT (a1 == 2) MUST fail closed (0)!
  let legNodes : Array NodeRec :=
    #[ ⟨0, 0, NodeOp.boolTrue.toUInt16, .inline0, 0⟩
     , ⟨0, 0, NodeOp.boolFalse.toUInt16, .inline0, 0⟩
     , ⟨0, 2, NodeOp.realLit.toUInt16, .literal, 2⟩
     , ⟨2, 2, NodeOp.eq.toUInt16, .inline2, 0⟩ ]
  let legProb := mkSundanceProb badSorts #[] legNodes #[] #[2, 1] #[3] #[]
  let (rcLeg, _) ← runSmt2BothParity progF "sr2_cpc1_legacy_a1_eq_2"
    (ByteArray.mk (encodeProbBytes legProb).toArray)
  unless rcLeg == 0 do
    throw (IO.userError s!"sr2_cpc1_legacy_a1_eq_2: expected fail-closed 0, got {rcLeg}")

  -- Canonical >= 3-limb REAL_LIT: p=2^64+1, q=2^64+2 => 0 < p/q < 1 => (< p/q 0) UNSAT(20)
  let bigLits : Array UInt64 := #[4, 1, 1, 2, 1] -- hdr=(2<<1)|0=4, p=2^64+1, q=2^64+2
  let bigNodes : Array NodeRec :=
    #[ ⟨0, 0, NodeOp.boolTrue.toUInt16, .inline0, 0⟩
     , ⟨0, 0, NodeOp.boolFalse.toUInt16, .inline0, 0⟩
     , ⟨0, 5, NodeOp.realLit.toUInt16, .literal, 2⟩
     , ⟨0, 0, NodeOp.realLit.toUInt16, .literal, 2⟩
     , ⟨2, 3, NodeOp.realLt.toUInt16, .inline2, 0⟩ ]
  let bigProb := mkSundanceProb badSorts #[] bigNodes #[] bigLits #[4] #[]
  let (rcBigReal, _) ← runSmt2BothParity progF "sr2_cpc1_5limb_reallit_unsat"
    (ByteArray.mk (encodeProbBytes bigProb).toArray)
  unless rcBigReal == 20 do
    throw (IO.userError s!"sr2_cpc1_5limb_reallit_unsat: expected UNSAT(20), got {rcBigReal}")

  -- Unreduced >= 3-limb REAL_LIT (gcd(2^64+1, 2^64+1) != 1) MUST fail closed (0)!
  let badGcdProb := mkSundanceProb badSorts #[] bigNodes #[] #[4, 1, 1, 1, 1] #[4] #[]
  let (rcBadGcd, _) ← runSmt2BothParity progF "sr2_cpc1_unreduced_failclosed"
    (ByteArray.mk (encodeProbBytes badGcdProb).toArray)
  unless rcBadGcd == 0 do
    throw (IO.userError s!"sr2_cpc1_unreduced_failclosed: expected fail-closed 0, got {rcBadGcd}")

/-! ## 4. `PrintC` C99 + ASan/UBSan + Upstream Corpus + 1,125 Differential Fuzz vs `Fraction` -/

private def dedupFnsKeepFirst (fns : List Fn) : List Fn :=
  fns.foldl (fun acc f => if acc.any (fun g => g.name == f.name) then acc else acc ++ [f]) []

private def combinedLiraC99Mod : LeanQbe.T.Module :=
  { fns := dedupFnsKeepFirst
      (lfkModule.fns ++ ordC0_module.fns ++ sundanceLiraFullFns ++
       lira_test_scens_fns ++ lira_regress_scens_fns)
    externs := []
    exits := [] }

#guard combinedLiraC99Mod.checkAcyclic == true
#guard combinedLiraC99Mod.externs.isEmpty

private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def upstreamSmt2Fallback : List (String × String × String) :=
  [ ("lia_examples/inst_1_1_sat_bools.smt2", "sat",
     "(set-logic QF_LRA)\n(declare-const a Bool)\n(declare-const b Bool)\n" ++
     "(declare-fun x0 () Real)\n(assert (<= x0 0))\n(assert (! a :named a-bool-lit))\n" ++
     "(assert (not b))\n(check-sat)\n")
  , ("lia_examples/inst_1_1_sat_div.smt2", "sat",
     "(set-logic QF_LRA)\n(declare-fun x0 () Real)\n(assert (<= (/ x0 2) 0))\n")
  , ("lia_examples/inst_2_3_unsat.smt2", "unsat",
     "(set-logic QF_LRA)\n(declare-fun x0 () Real)\n(declare-fun x1 () Real)\n" ++
     "(assert (<= x0 0))\n(assert (<= x1 0))\n(assert (>= (+ x0 x1) 1))\n")
  , ("lia_examples/inst_3_3_sat.smt2", "sat",
     "(set-logic QF_LRA)\n(declare-fun x0 () Real)\n(declare-fun x1 () Real)\n" ++
     "(declare-fun x2 () Real)\n(assert (<= (+ x0 x1) 5))\n(assert (>= (+ (* 2 x0) x2) 2))\n" ++
     "(assert (<= (+ (* (- 1) x1) x2) 3))\n(assert (>= x0 0))\n(assert (>= x1 0))\n" ++
     "(assert (>= x2 0))\n")
  , ("lira_incremental/div_mod_by_symbol.smt2", "unsat",
     "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (> y 0))\n" ++
     "(assert (or (= (div x y) 1) (= (div x y) 2)))\n(assert (< (div x y) 1))\n" ++
     "(assert (>= (mod x y) 0))\n(check-sat)\n")
  , ("lira_incremental/div_by_uninterpreted_term.smt2", "unsat",
     "(set-logic ALL)\n(declare-fun size () Int)\n(declare-fun f (Int) Int)\n" ++
     "(declare-const x Int)\n(assert (= size 4096))\n(assert (= (f (div x size)) 3))\n" ++
     "(assert (= (f (mod x size)) 4))\n(assert (= (div x size) (mod x size)))\n(check-sat)\n")
  , ("lira_incremental/div_by_symbol_no_wrong_sat.smt2", "not_sat",
     "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (= x 3))\n" ++
     "(assert (= y 2))\n(assert (= (div x y) 5))\n(check-sat)\n")
  , ("lira_incremental/branch_and_bound_diverges.smt2", "not_sat",
     "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const a Int)\n" ++
     "(declare-const b Int)\n(assert (= x (* 2 a)))\n(assert (= x (+ (* 2 b) 1)))\n(check-sat)\n")
  ]

private def asanFuzzDriverC : String := "
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include \"sundance_lira_c0.h\"

#define ASSERT(c) do { \\
  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); exit(1); } \\
} while (0)

static uint32_t rd_u32(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t xorshift64(uint64_t *s) {
  uint64_t x = *s;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  *s = x;
  return x;
}

static void verify_bundle_c(const uint8_t *buf, uint64_t total_len,
                            uint64_t *work, uint64_t work_bytes,
                            uint64_t *lfk0_cnt, uint64_t *lfk1_cnt, uint64_t *ord1_cnt) {
  ASSERT(total_len >= 24ULL);
  uint32_t wkind = rd_u32(buf + 0);
  uint32_t n_leaves = rd_u32(buf + 4);
  uint32_t fmask = rd_u32(buf + 12);
  ASSERT(n_leaves >= 1u);
  uint64_t cur = 16ULL;
  for (uint32_t i = 0u; i < n_leaves; i++) {
    ASSERT(cur + 8ULL <= total_len);
    uint32_t plen = rd_u32(buf + cur);
    uint32_t clen = rd_u32(buf + cur + 4ULL);
    ASSERT(cur + 8ULL + plen + clen <= total_len);
    const uint8_t *p = buf + cur + 8ULL;
    const uint8_t *c = p + plen;
    if (wkind == 1u) {
      ASSERT(clen == 0u);
      uint64_t rc = order_check_unsat_bytes((uint64_t)(uintptr_t)p, (uint64_t)plen,
                                            0ULL, 0ULL,
                                            (uint64_t)(uintptr_t)work, work_bytes);
      ASSERT(rc == 1ULL);
      *ord1_cnt = *ord1_cnt + 1ULL;
    } else {
      uint64_t rc = lfk_check_bytes((uint64_t)(uintptr_t)p, (uint64_t)plen,
                                    (uint64_t)(uintptr_t)c, (uint64_t)clen,
                                    (uint64_t)(uintptr_t)work, work_bytes);
      ASSERT(rc == 1ULL);
      if ((fmask & 2u) != 0u) { *lfk1_cnt = *lfk1_cnt + 1ULL; }
      else { *lfk0_cnt = *lfk0_cnt + 1ULL; }
    }
    cur += 8ULL + (uint64_t)plen + (uint64_t)clen;
  }
}

int main(int argc, char **argv) {
  ASSERT(argc >= 3);
  const char *mode = argv[1];
  size_t pool_sz = 8u * 1024u * 1024u;
  uint8_t *pool = (uint8_t *)calloc(1u, pool_sz);
  uint8_t *out_buf = (uint8_t *)calloc(1u, 65536u);
  uint64_t *chk_work = (uint64_t *)calloc(1u, 524288u);
  ASSERT(pool && out_buf && chk_work);

  uint64_t lfk0_cnt = 0ULL, lfk1_cnt = 0ULL, ord1_cnt = 0ULL;

  if (strcmp(mode, \"smt2\") == 0) {
    FILE *f = fopen(argv[2], \"rb\");
    ASSERT(f != NULL);
    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);
    ASSERT(fsz >= 0);
    uint8_t *ibuf = (uint8_t *)calloc(1u, (size_t)fsz + 8u);
    ASSERT(ibuf != NULL);
    if (fsz > 0) { ASSERT(fread(ibuf, 1u, (size_t)fsz, f) == (size_t)fsz); }
    fclose(f);
    uint64_t rc = sundance_lira_solve_smt2((uint64_t)(uintptr_t)ibuf, (uint64_t)fsz,
                                           (uint64_t)(uintptr_t)out_buf, 65536ULL,
                                           (uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);
    if (rc == 20ULL) {
      verify_bundle_c(out_buf, 65536ULL, chk_work, 524288ULL, &lfk0_cnt, &lfk1_cnt, &ord1_cnt);
    }
    printf(\"SMT2_RC=%llu\\n\", (unsigned long long)rc);
    free(ibuf);
    free(chk_work); free(out_buf); free(pool);
    return 0;
  }

  /* Mode 'fuzz': run deterministic scenarios + 3 BigNum chains + 1,125 fuzz trials -> trace */
  FILE *tf = fopen(argv[2], \"w\");
  ASSERT(tf != NULL);

  for (uint32_t k = 70u; k <= 140u; k += 35u) {
    memset(pool, 0, pool_sz);
    uint64_t rk = scen_lfk_bignum_chain((uint64_t)(uintptr_t)pool, pool_sz,
                                        (uint64_t)(uintptr_t)out_buf, 65536ULL, k, 1u);
    ASSERT((rk & 0xFFFFFFFFULL) == 20ULL && (rk >> 32) > 24ULL);
    verify_bundle_c(out_buf, rk >> 32, chk_work, 524288ULL, &lfk0_cnt, &lfk1_cnt, &ord1_cnt);
  }
  {
    memset(pool, 0, pool_sz);
    uint64_t rk = scen_lfk_bignum_chain((uint64_t)(uintptr_t)pool, pool_sz,
                                        (uint64_t)(uintptr_t)out_buf, 65536ULL, 5u, 40u);
    ASSERT((rk & 0xFFFFFFFFULL) == 20ULL && (rk >> 32) > 24ULL);
    verify_bundle_c(out_buf, rk >> 32, chk_work, 524288ULL, &lfk0_cnt, &lfk1_cnt, &ord1_cnt);
  }
  {
    /* S-1, S-2, S-3 ASan+UBSan regression checks */
    memset(pool, 0, pool_sz);
    uint64_t r_s1a = scen_s1_prob_bound_cpcp((uint64_t)(uintptr_t)pool, 524288ULL,
                                             (uint64_t)(uintptr_t)out_buf, 65536ULL);
    ASSERT((r_s1a >> 32) >= 64ULL && (r_s1a & 0xFFFFFFFFULL) >= 64ULL);
    memset(pool, 0, pool_sz);
    uint64_t r_s1b = scen_s1_multilimb_floor_failclosed((uint64_t)(uintptr_t)pool, 524288ULL,
                                                        (uint64_t)(uintptr_t)out_buf, 65536ULL);
    ASSERT(r_s1b == 20ULL);
    memset(pool, 0, pool_sz);
    ASSERT(scen_s3_post_slack_and_eqelim_no((uint64_t)(uintptr_t)pool, 524288ULL) == 10ULL);

    const char *unsat_smts[] = {
      \"(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)\"
      \"(assert (and (= x y) (distinct x y)))\",
      \"(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)\"
      \"(assert (distinct a b c))\",
      \"(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const z Int)\"
      \"(assert (and (>= x 0) (<= x 1) (>= y 0) (<= y 1) (>= z 0) (<= z 1) (distinct x y z)))\"
    };
    for (size_t ui = 0u; ui < 3u; ui++) {
      memset(pool, 0, 1048576u);
      uint64_t rc_u = sundance_lira_solve_smt2((uint64_t)(uintptr_t)unsat_smts[ui],
                                               (uint64_t)strlen(unsat_smts[ui]),
                                               (uint64_t)(uintptr_t)out_buf, 65536ULL,
                                               (uint64_t)(uintptr_t)pool, 1048576ULL);
      ASSERT(rc_u == 20ULL);
    }
    {
      const char *uf_sat_smt =
        \"(set-logic QF_UFLIA)(declare-fun f (Int) Int)(declare-const x Int)(declare-const y Int)\"
        \"(assert (and (= (f x) 3) (= (f y) 4)))\";
      memset(pool, 0, 1048576u);
      uint64_t rc_s = sundance_lira_solve_smt2((uint64_t)(uintptr_t)uf_sat_smt,
                                               (uint64_t)strlen(uf_sat_smt),
                                               (uint64_t)(uintptr_t)out_buf, 65536ULL,
                                               (uint64_t)(uintptr_t)pool, 1048576ULL);
      ASSERT(rc_s == 10ULL);
    }

    const char *failclosed_smts[] = {
      \"(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\"
      \"(assert (and (= a b) (distinct a b)))\",
      \"(set-logic QF_AX)(declare-const a (Array Int Int))\"
      \"(assert (= (select (store a 0 1) 0) 2))\",
      \"(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) (- 1)))\",
      \"(set-logic ALL)(declare-fun p (Int) Bool)(assert (and (p 0) (not (p 0))))\",
      \"(set-logic ALL)(declare-const x Int)(declare-const y Int)\"
      \"(assert (= y 0))(assert (= (div x 0) 1))(assert (= (div x y) 2))\"
    };
    for (size_t fi = 0u; fi < 5u; fi++) {
      memset(pool, 0, 1048576u);
      uint64_t rc_f = sundance_lira_solve_smt2((uint64_t)(uintptr_t)failclosed_smts[fi],
                                               (uint64_t)strlen(failclosed_smts[fi]),
                                               (uint64_t)(uintptr_t)out_buf, 65536ULL,
                                               (uint64_t)(uintptr_t)pool, 1048576ULL);
      ASSERT(rc_f == 0ULL);
    }
    const char *sr2_exact_smts[] = {
      \"(set-logic QF_LIA)(declare-const x Int)(assert (< (abs x) 0))\",
      \"(set-logic QF_LIRA)(declare-const r Real)(assert (and (= r 0.5) (= (to_int r) 5)))\",
      \"(set-logic QF_LIRA)(declare-const r Real)(assert (and (= r 0.5) (is_int r)))\",
      \"(set-logic QF_LIA)(declare-const c Bool)(assert (= (ite c 1 2) 3))\",
      \"(set-logic QF_LIA)(declare-const x Int)(assert (= x (- 9223372036854775808)))\",
      \"(set-logic QF_LIA)(declare-const x Int)(assert (= x 100000000000000000000))\",
      \"(set-logic QF_LIA)(declare-const x Int)\"
      \"(assert (> (* 4000000000 (* 4000000000 x)) 1))\"
    };
    const uint64_t sr2_exp_rcs[] = {20ULL, 20ULL, 20ULL, 20ULL, 10ULL, 10ULL, 10ULL};
    for (size_t si = 0u; si < 7u; si++) {
      memset(pool, 0, 1048576u);
      uint64_t rc_s2 = sundance_lira_solve_smt2((uint64_t)(uintptr_t)sr2_exact_smts[si],
                                                (uint64_t)strlen(sr2_exact_smts[si]),
                                                (uint64_t)(uintptr_t)out_buf, 65536ULL,
                                                (uint64_t)(uintptr_t)pool, 1048576ULL);
      ASSERT(rc_s2 == sr2_exp_rcs[si]);
    }
    memset(pool, 0, 524288u);
    ASSERT(scen_sun_road_2_bignum_api((uint64_t)(uintptr_t)pool, 524288ULL) == 10ULL);
    {
      const char *cfg_s = \"(set-logic QF_LIA)(declare-const a Int)\"
        \"(assert (or (= a 1) (= a 2)))(assert (= a 3))\";
      uint64_t cfg_arr[4] = {1048576ULL, 65536ULL, 1ULL | (64ULL << 32), 4096ULL | (8192ULL << 32)};
      memset(pool, 0, 1048576u);
      ASSERT(sundance_lira_solve_smt2_cfg((uint64_t)(uintptr_t)cfg_s, (uint64_t)strlen(cfg_s),
                                          (uint64_t)(uintptr_t)out_buf, (uint64_t)(uintptr_t)pool,
                                          (uint64_t)(uintptr_t)cfg_arr) == 0ULL);
      cfg_arr[2] = 128ULL | (64ULL << 32);
      memset(pool, 0, 1048576u);
      ASSERT(sundance_lira_solve_smt2_cfg((uint64_t)(uintptr_t)cfg_s, (uint64_t)strlen(cfg_s),
                                          (uint64_t)(uintptr_t)out_buf, (uint64_t)(uintptr_t)pool,
                                          (uint64_t)(uintptr_t)cfg_arr) == 20ULL);
    }
  }

  uint64_t seed = 0x51A9E1A7C0FFEE15ULL;
  uint32_t sat_tot = 0u, unsat_tot = 0u;

  /* 1,125 randomized systems across 5 families:
     0 = QF_LRA, 1 = QF_LIA, 2 = QF_LIRA, 3 = QF_IDL, 4 = QF_RDL */
  for (uint32_t t = 0u; t < 1125u; t++) {
    uint32_t fam = t % 5u;
    uint32_t nvars = 3u + (uint32_t)(xorshift64(&seed) % 2ULL); /* 3..4 vars */
    uint32_t nhyps = 4u + (uint32_t)(xorshift64(&seed) % 5ULL); /* 4..8 hyps */

    memset(pool, 0, 262144u);
    uint64_t h = sundance_lira_ctx_new((uint64_t)(uintptr_t)pool, 262144ULL, 24u, 256u, 4096u);
    ASSERT(h != 0ULL);

    uint32_t is_int[6];
    for (uint32_t v = 0u; v < nvars; v++) {
      if (fam == 0u || fam == 4u) { is_int[v] = 0u; }
      else if (fam == 1u || fam == 3u) { is_int[v] = 1u; }
      else { is_int[v] = (v & 1u); }
      ASSERT(sundance_lira_add_var(h, is_int[v], v, 1u) == v);
      /* Bounded box [-3, 3] so every integer relaxation is compact and 100% decidable! */
      uint32_t vv = v;
      int64_t c_pos = 1, c_neg = -1;
      uint32_t hub = sundance_lira_add_hyp_i64(h, 0u, -3,
          (uint64_t)(uintptr_t)&vv, (uint64_t)(uintptr_t)&c_pos, 1u);
      uint32_t hlb = sundance_lira_add_hyp_i64(h, 0u, -3,
          (uint64_t)(uintptr_t)&vv, (uint64_t)(uintptr_t)&c_neg, 1u);
      sundance_lira_assert_hyp(h, hub);
      sundance_lira_assert_hyp(h, hlb);
    }

    /* Exercise incremental push/backtrack noise before real constraints on odd trials! */
    if ((t & 1u) != 0u) {
      sundance_lira_push(h);
      uint32_t v0 = 0u;
      int64_t c1 = 1;
      uint32_t h_tmp = sundance_lira_add_hyp_i64(h, 0u, 100,
          (uint64_t)(uintptr_t)&v0, (uint64_t)(uintptr_t)&c1, 1u);
      sundance_lira_assert_hyp(h, h_tmp);
      ASSERT(sundance_lira_check_lira(h) == 20ULL);
      sundance_lira_backtrack(h, 0u);
    }
    sundance_lira_push(h);

    fprintf(tf, \"CASE %u %u %u\", t, fam, nvars);
    for (uint32_t v = 0u; v < nvars; v++) { fprintf(tf, \" %u\", is_int[v]); }
    fprintf(tf, \" %u\\n\", nhyps);

    for (uint32_t j = 0u; j < nhyps; j++) {
      uint32_t kind = (uint32_t)(xorshift64(&seed) % 10ULL);
      kind = (kind < 6u) ? 0u : ((kind < 9u) ? 1u : 2u);
      int64_t c0 = (int64_t)(xorshift64(&seed) % 9ULL) - 4;
      uint32_t vs[5];
      int64_t cs[5];
      uint32_t nt = 0u;
      if (fam >= 3u) {
        /* Pure difference logic: x_u - x_v <= k */
        uint32_t u = (uint32_t)(xorshift64(&seed) % nvars);
        uint32_t v = (u + 1u + (uint32_t)(xorshift64(&seed) % (nvars - 1u))) % nvars;
        vs[0] = u; vs[1] = v; cs[0] = 1; cs[1] = -1; nt = 2u;
      } else {
        for (uint32_t v = 0u; v < nvars; v++) {
          int64_t cf = (int64_t)(xorshift64(&seed) % 7ULL) - 3;
          if (cf != 0) { vs[nt] = v; cs[nt] = cf; nt++; }
        }
        if (nt == 0u) { vs[0] = 0u; cs[0] = 2; nt = 1u; }
      }
      uint32_t hid = sundance_lira_add_hyp_i64(h, kind, c0,
          (uint64_t)(uintptr_t)vs, (uint64_t)(uintptr_t)cs, nt);
      sundance_lira_assert_hyp(h, hid);

      fprintf(tf, \"HYP %u %lld %u\", kind, (long long)c0, nt);
      for (uint32_t m = 0u; m < nt; m++) {
        fprintf(tf, \" %u:%lld\", vs[m], (long long)cs[m]);
      }
      fprintf(tf, \"\\n\");
    }

    uint64_t rc = sundance_lira_check_lira(h);
    ASSERT(rc == 10ULL || rc == 20ULL);
    if (rc == 10ULL) {
      sat_tot++;
      fprintf(tf, \"RES 10\");
      for (uint32_t v = 0u; v < nvars; v++) {
        int64_t nd[2] = {0, 1};
        ASSERT(sundance_lira_get_model_i64(h, v, (uint64_t)(uintptr_t)nd) == 1u);
        fprintf(tf, \" %lld/%lld\", (long long)nd[0], (long long)nd[1]);
      }
      fprintf(tf, \"\\n\");
    } else {
      unsat_tot++;
      uint32_t allow_ord = (fam >= 3u) ? 1u : 0u;
      uint64_t wlen = sundance_lira_emit_witness(h, (uint64_t)(uintptr_t)out_buf,
                                                 65536ULL, allow_ord);
      ASSERT(wlen >= 24ULL);
      verify_bundle_c(out_buf, wlen, chk_work, 524288ULL, &lfk0_cnt, &lfk1_cnt, &ord1_cnt);
      uint64_t clen = sundance_lira_emit_cpcp_cert(h, (uint64_t)(uintptr_t)out_buf,
                                                   65536ULL, allow_ord);
      ASSERT(clen >= 64ULL && rd_u32(out_buf) == 0x50435043u &&
             rd_u32(out_buf + 28ULL) == 1u && rd_u32(out_buf + 44ULL) >= 24u);
      fprintf(tf, \"RES 20\\n\");
    }
  }

  fclose(tf);
  ASSERT(sat_tot >= 250u && unsat_tot >= 400u);
  ASSERT(lfk0_cnt >= 300ULL && lfk1_cnt >= 3ULL && ord1_cnt >= 50ULL);
  printf(\"LIRA_FUZZ_OK trials=1125 sat=%u unsat=%u lfk0=%llu lfk1=%llu ord1=%llu\\n\",
         sat_tot, unsat_tot,
         (unsigned long long)lfk0_cnt, (unsigned long long)lfk1_cnt,
         (unsigned long long)ord1_cnt);
  free(chk_work); free(out_buf); free(pool);
  return 0;
}
"

private def pyFractionVerifier : String := "
import sys
from fractions import Fraction

def fm_lra_sat(nvars, hyps):
    # Exact Fourier-Motzkin rational feasibility over bounded [-3, 3]^nvars!
    ineqs = []
    for v in range(nvars):
        cs_ub = [Fraction(1 if i == v else 0) for i in range(nvars)]
        cs_lb = [Fraction(-1 if i == v else 0) for i in range(nvars)]
        ineqs.append((False, Fraction(-3), cs_ub))
        ineqs.append((False, Fraction(-3), cs_lb))
    for kind, c0, terms in hyps:
        cs = [Fraction(0)] * nvars
        for v, cf in terms:
            cs[v] += Fraction(cf)
        if kind == 2:
            ineqs.append((False, Fraction(c0), cs))
            ineqs.append((False, Fraction(-c0), [-x for x in cs]))
        else:
            ineqs.append((kind == 1, Fraction(c0), cs))
    for var in range(nvars - 1, -1, -1):
        pos, neg, zero = [], [], []
        for st, c0, cs in ineqs:
            a = cs[var]
            if a > 0:
                pos.append((st, c0 / a, [c / a for c in cs[:var]]))
            elif a < 0:
                ma = -a
                neg.append((st, c0 / ma, [c / ma for c in cs[:var]]))
            else:
                if var == 0:
                    if (c0 > 0) or (st and c0 >= 0):
                        return False
                zero.append((st, c0, cs[:var]))
        nxt = list(zero)
        for st_p, c0_p, cs_p in pos:
            for st_n, c0_n, cs_n in neg:
                st_m = st_p or st_n
                c0_m = c0_p + c0_n
                cs_m = [cs_p[i] + cs_n[i] for i in range(var)]
                if all(x == 0 for x in cs_m):
                    if (c0_m > 0) or (st_m and c0_m >= 0):
                        return False
                else:
                    nxt.append((st_m, c0_m, cs_m))
        # Deduplicate dominated parallel rows to stay tiny on 3..5 vars
        dedup = {}
        for st_m, c0_m, cs_m in nxt:
            key = tuple(cs_m)
            prev = dedup.get(key)
            if prev is None or (c0_m > prev[1]) or (c0_m == prev[1] and st_m and not prev[0]):
                dedup[key] = (st_m, c0_m, cs_m)
        ineqs = list(dedup.values())
    for st, c0, _ in ineqs:
        if (c0 > 0) or (st and c0 >= 0):
            return False
    return True

def check_lira_sat(nvars, is_int, hyps):
    int_vars = [v for v in range(nvars) if is_int[v] == 1]
    if not int_vars:
        return fm_lra_sat(nvars, hyps)
    # Exact enumeration over integer vars in [-6, 6] + exact FM over remaining Real vars!
    real_map = {}
    for v in range(nvars):
        if is_int[v] == 0:
            real_map[v] = len(real_map)
    n_real = len(real_map)

    def search(idx, assign):
        if idx == len(int_vars):
            sub_hyps = []
            for kind, c0, terms in hyps:
                nc0 = c0
                nterms = []
                for v, cf in terms:
                    if v in assign:
                        nc0 += cf * assign[v]
                    else:
                        nterms.append((real_map[v], cf))
                if not nterms:
                    if kind == 0 and nc0 > 0: return False
                    if kind == 1 and nc0 >= 0: return False
                    if kind == 2 and nc0 != 0: return False
                else:
                    sub_hyps.append((kind, nc0, nterms))
            return True if n_real == 0 else fm_lra_sat(n_real, sub_hyps)
        v = int_vars[idx]
        for val in range(-3, 4):
            assign[v] = val
            # Quick partial bound check on fully-assigned integer-only hyps
            ok = True
            for kind, c0, terms in hyps:
                if all(tv in assign for tv, _ in terms):
                    ev = c0 + sum(cf * assign[tv] for tv, cf in terms)
                    if (kind == 0 and ev > 0) or (kind == 1 and ev >= 0) or (kind == 2 and ev != 0):
                        ok = False
                        break
            if ok and search(idx + 1, assign):
                return True
        del assign[v]
        return False

    return search(0, {})

def main():
    lines = open(sys.argv[1]).read().strip().splitlines()
    i = 0
    checked = 0
    while i < len(lines):
        hdr = lines[i].split()
        assert hdr[0] == 'CASE'
        cid = int(hdr[1])
        nvars = int(hdr[3])
        is_int = [int(hdr[4 + k]) for k in range(nvars)]
        nhyps = int(hdr[4 + nvars])
        i += 1
        hyps = []
        for _ in range(nhyps):
            hp = lines[i].split()
            assert hp[0] == 'HYP'
            kind = int(hp[1])
            c0 = int(hp[2])
            nt = int(hp[3])
            terms = []
            for m in range(nt):
                v_s, c_s = hp[4 + m].split(':')
                terms.append((int(v_s), int(c_s)))
            hyps.append((kind, c0, terms))
            i += 1
        res = lines[i].split()
        assert res[0] == 'RES'
        rc = int(res[1])
        i += 1
        if rc == 10:
            vals = [Fraction(tok) for tok in res[2:]]
            assert len(vals) == nvars
            for v in range(nvars):
                assert Fraction(-3) <= vals[v] <= Fraction(3), f'case {cid} box oob'
                if is_int[v] == 1:
                    assert vals[v].denominator == 1, f'case {cid} non-integral var {v}'
            for kind, c0, terms in hyps:
                ev = Fraction(c0) + sum(Fraction(cf) * vals[v] for v, cf in terms)
                if kind == 0: assert ev <= 0, f'case {cid} HYP_LE violated: {ev}'
                elif kind == 1: assert ev < 0, f'case {cid} HYP_LT violated: {ev}'
                else: assert ev == 0, f'case {cid} HYP_EQ violated: {ev}'
        else:
            assert rc == 20
            oracle_sat = check_lira_sat(nvars, is_int, hyps)
            assert not oracle_sat, f'case {cid}: solver said UNSAT but Fraction oracle found SAT!'
        checked += 1
    assert checked == 1125, f'expected 1125 checked cases, got {checked}'
    print(f'PY_FRACTION_ORACLE_OK checked={checked}')

if __name__ == '__main__':
    main()
"

#eval show IO Unit from do
  let cSrc ← expectOk (PrintC.ppTModule combinedLiraC99Mod)
  let hSrc ← expectOk (PrintC.ppTHeader combinedLiraC99Mod)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_p1_5_lira_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "sundance_lira_c0.h"
    let cFile := dir / "sundance_lira_c0.c"
    let drvFile := dir / "lira_fuzz_drv.c"
    let pyFile := dir / "verify_fraction.py"
    let traceFile := dir / "fuzz_trace.txt"
    let binFile := dir / "lira_ubsan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile asanFuzzDriverC
    IO.FS.writeFile pyFile pyFractionVerifier

    -- Validate C99 syntax under `clang -std=c99 -O2` when `clang` is on $PATH,
    -- and compile + link native ASan+UBSan binary!
    let clangCheck ← IO.Process.output
      { cmd := "clang"
      , args := #["-std=c99", "-O2", "-fsyntax-only",
                  "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                  cFile.toString, drvFile.toString] }
    if clangCheck.exitCode != 0 && clangCheck.exitCode != 127 then
      let hasClang ← IO.Process.output { cmd := "which", args := #["clang"] }
      if hasClang.exitCode == 0 then
        throw (IO.userError s!"clang -std=c99 -O2 syntax check failed:\n{clangCheck.stderr}")

    let clangLink ← IO.Process.output
      { cmd := "clang"
      , args := #["-std=c99", "-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                  "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                  cFile.toString, drvFile.toString, "-o", binFile.toString] }
    if clangLink.exitCode != 0 then
      let _ ← runCmdChecked "/usr/bin/gcc"
        #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
         , "-Wno-unused-function", "-Wno-unused-label", "-Wno-unused-but-set-variable"
         , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
         , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
         , cFile.toString, drvFile.toString, "-o", binFile.toString ]

    -- 1. Run all 8 upstream Sundance `lia_examples/` & `lira_incremental/` `.smt2` tests!
    let candRoots : List System.FilePath :=
      [ "refs/sundance/tests"
      , "../../refs/sundance/tests" ]
    let mut diskRoot? : Option System.FilePath := none
    for cr in candRoots do
      if ← cr.pathExists then
        diskRoot? := some cr
    for (relPath, expKind, fallbackText) in upstreamSmt2Fallback do
      let smtFile := dir / (relPath.replace "/" "_")
      match diskRoot? with
      | some r =>
        let p := r / relPath
        if ← p.pathExists then
          IO.FS.writeFile smtFile (← IO.FS.readFile p)
        else
          IO.FS.writeFile smtFile fallbackText
      | none => IO.FS.writeFile smtFile fallbackText
      let out ← runCmdChecked binFile.toString #["smt2", smtFile.toString]
      let line := out.trimAscii.toString
      match expKind with
      | "sat" =>
        unless line == "SMT2_RC=10" do
          throw (IO.userError s!"upstream {relPath}: expected SAT(10), got {line}")
      | "unsat" =>
        unless line == "SMT2_RC=20" do
          throw (IO.userError s!"upstream {relPath}: expected UNSAT(20), got {line}")
      | _ =>
        unless line == "SMT2_RC=0" || line == "SMT2_RC=20" do
          throw (IO.userError s!"upstream {relPath}: unsound SAT on {line}!")

    -- 2. Run 1,125 randomized QF_LRA/QF_LIA/QF_LIRA/QF_IDL/QF_RDL trials + live LFK1/ORD1 check
    let fuzzOut ← runCmdChecked binFile.toString #["fuzz", traceFile.toString]
    unless (fuzzOut.splitOn "LIRA_FUZZ_OK").length == 2 do
      throw (IO.userError s!"unexpected fuzz output: {fuzzOut}")

    -- 3. Differential cross-check of all 1,125 trials against Python `fractions.Fraction` oracle!
    let pyOut ← runCmdChecked "/usr/bin/python3" #["-B", pyFile.toString, traceFile.toString]
    unless (pyOut.splitOn "PY_FRACTION_ORACLE_OK checked=1125").length == 2 do
      throw (IO.userError s!"Python fractions.Fraction differential check failed: {pyOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end LeanQbeTest.T.SundanceP1LiraSimplexTest
