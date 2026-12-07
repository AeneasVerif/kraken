/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Src.LiraTableau
import LeanQbe.T.Examples.Sundance.Src.LraSimplex
import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Ref.Wire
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
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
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
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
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

private def testSuiteMod : LeanQbe.T.Module :=
  { fns := sundanceLiraFullFns ++ lira_test_scens_fns, externs := [], exits := [] }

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
        routeAuxSubKind cert.steps[0]!.hdr.opc cert.steps[0]!.hdr.flags == some .ord1 do
      throw (IO.userError "scen_ord1_diff_logic: unexpected CPCP step routing")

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

  -- 4. Scenario 4: QF_LIA iterative B&B pruned tree -> CPCP BbTreeNode[] + intTightUb/Lb + LFK1!
  let (r4, out4) ← run4BothParity "scen_lia_bb_pruned_tree" poolSz 4096
  unless (r4 &&& 0xFFFFFFFF) == 20 do
    throw (IO.userError s!"scen_lia_bb_pruned_tree expected 20, got {r4 &&& 0xFFFFFFFF}")
  verifyWitnessBundle "scen_lia_bb_pruned_tree" out4 (some 3) (some 1)
  let cpcpLen4 := (r4 >>> 32).toNat
  match decodeCertBytes? (out4.extract 2048 (2048 + cpcpLen4)).data.toList with
  | none => throw (IO.userError "scen_lia_bb_pruned_tree: decodeCertBytes? failed")
  | some cert =>
    unless cert.steps.size >= 3 do
      throw (IO.userError "scen_lia_bb_pruned_tree: expected intTightUb/Lb + subLia steps")
    let hasUb := cert.steps.any (fun s => s.hdr.opc == 0x0093)
    let hasLb := cert.steps.any (fun s => s.hdr.opc == 0x0094)
    let lastStep := cert.steps[cert.steps.size - 1]!
    unless hasUb && hasLb && routeAuxSubKind lastStep.hdr.opc lastStep.hdr.flags == some .liaBb do
      throw (IO.userError "scen_lia_bb_pruned_tree: missing intTightUb/Lb or subLia step")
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
          | .splitInt =>
            unless nd.w4.toNat < idx && nd.w5.toNat < idx do
              throw (IO.userError "scen_lia_bb_pruned_tree: non-topological splitInt children!")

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

/-! ## 4. `PrintC` C99 + ASan/UBSan + Upstream Corpus + 1,125 Differential Fuzz vs `Fraction` -/

private def dedupFnsKeepFirst (fns : List Fn) : List Fn :=
  fns.foldl (fun acc f => if acc.any (fun g => g.name == f.name) then acc else acc ++ [f]) []

private def combinedLiraC99Mod : LeanQbe.T.Module :=
  { fns := dedupFnsKeepFirst
      (lfkModule.fns ++ ordC0_module.fns ++ sundanceLiraFullFns ++ lira_test_scens_fns)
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
      ASSERT(clen >= 64ULL && rd_u32(out_buf) == 0x50435043u);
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
