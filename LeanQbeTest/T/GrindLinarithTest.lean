/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests for Verified `LFK1` Farkas Checker & `ORD1` Bellman-Ford Solver

Verifies (zero `sorry`, `<= std3` on all kernel theorems):
1. `LFK1` Mode-0 (`i64`/`i128` fast path): accept & reject vectors on weighted cycles.
2. `LFK1` Mode-0 `i128`-overflow automatic fallback to `LcnfC0BigNum` (accepts `rc = 1`).
3. `LFK1` Mode-1 (`LcnfC0BigNum` arbitrary-precision): >128-bit & >200-bit Farkas doubling chains
   (`w_max = 2^140`, `2^200`) with small `i64` problem coefficients, accept & perturbed reject.
4. `FastInterp.LimbKernel` recognition of `bn_add` inside compiled `lfkUnit.mod`.
5. `ORD1` direct Bellman-Ford negative-cycle solver (no certificate!): accept on negative cycles
   `n ∈ {1, 2, 20, 50}`, SAT early-exit reject (`rc = 0`), and `i64` overflow fail-closed.
6. Kernel-checked open-term soundness theorems via `lfk_unsat_sound` / `order_neg_cycle_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindLinarithTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.Linarith
open Lean.Grind Lean.Grind.Linarith

/-! ## 1. Test Vector Builders -/

/-- Weighted cycle `(3 • x_i ≤ 2 • x_{i+1} + x_{(i+2)%n})`, last `<`. Farkas weights: all `1`. -/
def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    let terms : List LinTerm :=
      [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]
    hs := hs ++ [⟨kind, terms⟩]
    ws := ws ++ [1]
  return (hs, ws)

/-- Doubling chain forcing `2^k` Farkas weights with tiny `{-2,-1,1,2}` problem coefficients. -/
def mkDoublingChain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -2⟩]⟩]
    ws := ws ++ [(2 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 2⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(2 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(2 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

/-- Signed `i128` overflow trigger (5 × `2^61 * 2^61` > `2^127 - 1`) with exact cancellation. -/
def mkI128OverflowFallback : Nat × List LinHyp × List Int :=
  let c : Int := (2 : Int) ^ 61
  let posHyps : List LinHyp := List.replicate 5 ⟨.le, [⟨0, c⟩]⟩
  let negHyps : List LinHyp := List.replicate 4 ⟨.le, [⟨0, -c⟩]⟩ ++ [⟨.lt, [⟨0, -c⟩]⟩]
  let ws : List Int := List.replicate 10 c
  (1, posHyps ++ negHyps, ws)

/-- Difference-logic negative cycle `x_i ≤ x_{i+1} + 1` (`i < n-1`), `x_{n-1} ≤ x_0 - n`. -/
def mkOrderNegCycle (n : Nat) : List OrdEdge := Id.run do
  let mut es : List OrdEdge := []
  for i in [0:n] do
    if i + 1 < n then
      es := es ++ [⟨i, i + 1, 1⟩]
    else
      es := es ++ [⟨i, 0, -(Int.ofNat n)⟩]
  return es

/-- Satisfiable difference-logic cycle `x_i ≤ x_{(i+1)%n} + 1`. -/
def mkOrderSatCycle (n : Nat) : List OrdEdge := Id.run do
  let mut es : List OrdEdge := []
  for i in [0:n] do
    es := es ++ [⟨i, (i + 1) % n, 1⟩]
  return es

/-! ## 2. Computable Verified `FastInterp` (`Pack64` + `LimbKernel`) Runners -/

private def runLfkFi (prob cert : ByteArray) (workLen : Nat) : IO UInt64 := do
  match hc : FastInterp.compile lfkUnit.mod with
  | .error e => throw (IO.userError s!"compile lfk failed: {reprStr e}")
  | .ok _ =>
    if hdom : lfkCanon3Dom workLen #[prob.data.toList, cert.data.toList] = true then
      if hFit : prob.size + cert.size + workLen < USize.size then
        let V0 := Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc
        let V := V0.slotAlloc.fuse
        let pp := V.pack64
        pure (runFastInterpPackedRc V pp prob cert workLen ⟨rfl, hdom⟩ hFit)
      else throw (IO.userError "lfk arena exceeds USize.size")
    else throw (IO.userError "lfk input failed dom check")

private def runOrderFi (prob : ByteArray) (workLen : Nat) : IO UInt64 := do
  match hc : FastInterp.compile orderUnit.mod with
  | .error e => throw (IO.userError s!"compile order failed: {reprStr e}")
  | .ok _ =>
    if hdom : orderCanon3Dom workLen #[prob.data.toList, []] = true then
      if hFit : prob.size + ByteArray.empty.size + workLen < USize.size then
        let V0 := Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
          (orderSpec6At workLen) hc
        let V := V0.slotAlloc.fuse
        let pp := V.pack64
        pure (runFastInterpPackedRc V pp prob ByteArray.empty workLen ⟨rfl, hdom⟩ hFit)
      else throw (IO.userError "order arena exceeds USize.size")
    else throw (IO.userError "order input failed dom check")

private def assertEq (tag : String) (got want : UInt64) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"FAIL [{tag}]: got {got}, expected {want}")

#eval show IO Unit from do
  -- 1. Check `FastInterp.LimbKernel` recognizes `bn_add` in compiled `lfkUnit.mod`
  match FastInterp.compile lfkUnit.mod with
  | .error e => throw (IO.userError s!"lfk compile error: {reprStr e}")
  | .ok P =>
    let ks := recognizeProgLimbKernels P
    unless ks.size ≥ 1 do
      throw (IO.userError s!"FAIL [LimbKernel]: expected ≥1 recognized kernel, got {ks.size}")
    IO.println s!"[ok] LimbKernel recognized {ks.size} carry-chain kernel(s) in lfkUnit.mod"

  -- 2. `LFK1` Mode-0 weighted cycles n = 6, 20 (accept) + corrupted (reject)
  for n in [6, 20] do
    let (hs, ws) := mkWeightedCycle n
    let prob := encodeLfkProb n hs
    let cert := encodeLfkCertI64 ws
    let wl := lfkWorkBytes n 1
    assertEq s!"lfk_cycle_{n}_accept" (← runLfkFi prob cert wl) 1
    assertEq s!"lfk_cycle_{n}_bad_weight" (← runLfkFi prob (encodeLfkCertI64 (ws.set 0 2)) wl) 0
    let noStrict := hs.map (fun h => { h with kind := .le })
    assertEq s!"lfk_cycle_{n}_no_strict" (← runLfkFi (encodeLfkProb n noStrict) cert wl) 0
  IO.println "[ok] LFK1 Mode-0 i64/i128 weighted cycles accept & reject"

  -- 3. `LFK1` Mode-0 signed i128 overflow -> automatic fallback to LcnfC0BigNum
  let (nvOv, hsOv, wsOv) := mkI128OverflowFallback
  let wlOv := lfkWorkBytes nvOv 2
  assertEq "lfk_i128_overflow_fallback"
    (← runLfkFi (encodeLfkProb nvOv hsOv) (encodeLfkCertI64 wsOv) wlOv) 1
  IO.println "[ok] LFK1 Mode-0 signed i128 overflow transparent fallback to LcnfC0BigNum"

  -- 4. `LFK1` Mode-1 arbitrary-precision LcnfC0BigNum doubling chains (2^70, 2^140, 2^200)
  for k in [70, 140, 200] do
    let (nv, hs, ws) := mkDoublingChain k
    let maxLimbs := k / 64 + 1
    let prob := encodeLfkProb nv hs
    let cert := encodeLfkCertBig ws maxLimbs
    let wl := lfkWorkBytes nv maxLimbs
    assertEq s!"lfk_bignum_chain_{k}_accept" (← runLfkFi prob cert wl) 1
    let badCert := encodeLfkCertBig (ws.set 0 (ws.getD 0 0 + 1)) maxLimbs
    assertEq s!"lfk_bignum_chain_{k}_reject" (← runLfkFi prob badCert wl) 0
  IO.println "[ok] LFK1 Mode-1 LcnfC0BigNum doubling chains (2^70, 2^140, 2^200) accept & reject"

  -- 5. `ORD1` direct Bellman-Ford negative-cycle solver (no certificate!)
  for n in [1, 2, 20, 50] do
    assertEq s!"order_neg_cycle_{n}_accept"
      (← runOrderFi (encodeOrderProb n (mkOrderNegCycle n)) (orderWorkBytes n)) 1
  assertEq "order_sat_cycle_20_reject"
    (← runOrderFi (encodeOrderProb 20 (mkOrderSatCycle 20)) (orderWorkBytes 20)) 0
  let ovEdges : List OrdEdge :=
    [⟨0, 1, -((2 : Int) ^ 62 + 1)⟩, ⟨1, 0, -((2 : Int) ^ 62 + 1)⟩]
  assertEq "order_overflow_fail_closed"
    (← runOrderFi (encodeOrderProb 2 ovEdges) (orderWorkBytes 2)) 0
  IO.println "[ok] ORD1 Bellman-Ford neg cycles (1,2,20,50), SAT reject, overflow reject"

/-! ## 3. Kernel-Checked Open-Term Soundness Examples (`<= std3`) -/

private abbrev lfkCycle3Words : List (BitVec 64) :=
  [BitVec.ofNat 64 (lfkMagic + 3 * 2 ^ 32), BitVec.ofNat 64 (3 + 9 * 2 ^ 32),
   BitVec.ofNat 64 (0 + 3 * 256), 0#64, 3#64, 1#64, 18446744073709551614#64,
     2#64, 18446744073709551615#64,
   BitVec.ofNat 64 (0 + 3 * 256), 1#64, 3#64, 2#64, 18446744073709551614#64,
     0#64, 18446744073709551615#64,
   BitVec.ofNat 64 (1 + 3 * 256), 2#64, 3#64, 0#64, 18446744073709551614#64,
     1#64, 18446744073709551615#64]

private abbrev sampleLfkProbSB : SizedBytes :=
  ⟨184, streamOf (lfkCycle3Words ++ [1#64])⟩

private abbrev sampleLfkCertSB : SizedBytes :=
  ⟨40, streamOf [BitVec.ofNat 64 (3 + 2 ^ 32), 0#64, 1#64, 1#64, 1#64, 1#64]⟩

private abbrev ordCycle3Words : List (BitVec 64) :=
  [BitVec.ofNat 64 (ordMagic + 3 * 2 ^ 32), 3#64,
   BitVec.ofNat 64 (0 + 1 * 2 ^ 32), 1#64,
   BitVec.ofNat 64 (1 + 2 * 2 ^ 32), 1#64,
   BitVec.ofNat 64 (2 + 0 * 2 ^ 32), 18446744073709551613#64]

private abbrev sampleOrdProbSB : SizedBytes :=
  ⟨64, streamOf (ordCycle3Words ++ [1#64])⟩

private abbrev emptySB : SizedBytes := ⟨0, 1⟩

/-- Conditional open-term `LFK1` kernel-checked refutation over arbitrary `[IntModule α]`
given `(hObs : lfkPost ...)` (see `test_lfk_open_term_closed` for the zero-`hObs` closed form). -/
theorem test_lfk_open_term {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (x0 x1 x2 : α)
    (h0 : (3 : Int) • x0 ≤ (2 : Int) • x1 + x2)
    (h1 : (3 : Int) • x1 ≤ (2 : Int) • x2 + x0)
    (h2 : (3 : Int) • x2 < (2 : Int) • x0 + x1)
    (hObs : lfkPost (sizedInputs #[sampleLfkProbSB, sampleLfkCertSB]) ⟨1#64, #[]⟩) :
    False := by
  let ctx : Context α := .branch 1 (.leaf x0) (.branch 2 (.leaf x1) (.leaf x2))
  refine lfk_unsat_sound hObs rfl ctx ?_
  show (3 : Int) • x0 + ((-2 : Int) • x1 + ((-1 : Int) • x2 + 0)) ≤ 0 ∧
       (3 : Int) • x1 + ((-2 : Int) • x2 + ((-1 : Int) • x0 + 0)) ≤ 0 ∧
       (3 : Int) • x2 + ((-2 : Int) • x0 + ((-1 : Int) • x1 + 0)) < 0 ∧ True
  exact ⟨lfk_norm_le_3_2_1 h0, lfk_norm_le_3_2_1 h1, lfk_norm_lt_3_2_1 h2, trivial⟩

/-- Conditional open-term `ORD1` kernel-checked refutation on `Int` given `(hObs : orderPost ...)`
(see `test_order_open_term_closed` for the zero-`hObs` closed form; no certificate!). -/
theorem test_order_open_term (x0 x1 x2 : Int)
    (h0 : x0 ≤ x1 + 1) (h1 : x1 ≤ x2 + 1) (h2 : x2 ≤ x0 - 3)
    (hObs : orderPost (sizedInputs #[sampleOrdProbSB, emptySB]) ⟨1#64, #[]⟩) :
    False := by
  let ctx : Context Int := .branch 1 (.leaf x0) (.branch 2 (.leaf x1) (.leaf x2))
  refine order_neg_cycle_sound hObs rfl ctx ?_
  show x0 ≤ x1 + @Int.cast Int Ring.intCast 1 ∧
       x1 ≤ x2 + @Int.cast Int Ring.intCast 1 ∧
       x2 ≤ x0 + @Int.cast Int Ring.intCast (-3) ∧ True
  exact ⟨ord_norm_le_add_int h0, ord_norm_le_add_int h1, ord_norm_le_sub_int h2, trivial⟩

private theorem kernel_post_of_ok {P : NativeProc} {ins : NativeInputs} {fuel : Nat}
    {obs : NativeObs} (hext : P.unit.mod.externs = []) (hdom : P.dom ins = true)
    (hrun : interpFlatCallKernel (FlatModule.ofModule P.unit.mod) P.fn P.abi ins fuel =
      .ok obs) :
    P.post ins obs :=
  P.post_of_returns (interpModule_returns hext hdom hrun)

/-- Unconditional closed `ORD1` kernel-checked refutation on `Int` (zero `hObs`, zero
certificate, `≤ std3`), discharging `orderPost` purely in-kernel via `interpFlatCallKernel`. -/
public theorem test_order_open_term_closed (x0 x1 x2 : Int)
    (h0 : x0 ≤ x1 + 1) (h1 : x1 ≤ x2 + 1) (h2 : x2 ≤ x0 - 3) : False := by
  have hdom : (orderProc (orderWorkBytes 3)).dom
      (sizedInputs #[sampleOrdProbSB, emptySB]) = true := by
    t_kernel_rfl
  have hrun : interpFlatCallKernel (FlatModule.ofModule orderUnit.mod)
      "order_check_unsat_bytes" (orderAbi (orderWorkBytes 3))
      (sizedInputs #[sampleOrdProbSB, emptySB]) 100000 = .ok ⟨1#64, #[]⟩ := by
    t_kernel_rfl
  exact test_order_open_term x0 x1 x2 h0 h1 h2
    (kernel_post_of_ok (P := orderProc (orderWorkBytes 3)) rfl hdom hrun)

/-- Unconditional closed `LFK1` kernel-checked refutation over arbitrary `[IntModule α]`
(zero `hObs`, `≤ std3`), discharging `lfkPost` purely in-kernel via `interpFlatCallKernel`. -/
public theorem test_lfk_open_term_closed {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (x0 x1 x2 : α)
    (h0 : (3 : Int) • x0 ≤ (2 : Int) • x1 + x2)
    (h1 : (3 : Int) • x1 ≤ (2 : Int) • x2 + x0)
    (h2 : (3 : Int) • x2 < (2 : Int) • x0 + x1) : False := by
  have hdom : (lfkProc (lfkWorkBytes 3 1)).dom
      (sizedInputs #[sampleLfkProbSB, sampleLfkCertSB]) = true := by
    t_kernel_rfl
  have hrun : interpFlatCallKernel (FlatModule.ofModule lfkUnit.mod)
      "lfk_check_bytes" (lfkAbi (lfkWorkBytes 3 1))
      (sizedInputs #[sampleLfkProbSB, sampleLfkCertSB]) 100000 = .ok ⟨1#64, #[]⟩ := by
    t_kernel_rfl
  exact test_lfk_open_term x0 x1 x2 h0 h1 h2
    (kernel_post_of_ok (P := lfkProc (lfkWorkBytes 3 1)) rfl hdom hrun)

#assert_std3 test_lfk_open_term
#assert_std3 test_order_open_term
#assert_std3 kernel_post_of_ok
#assert_std3 test_order_open_term_closed
#assert_std3 test_lfk_open_term_closed

end LeanQbeTest.T.GrindLinarithTest
