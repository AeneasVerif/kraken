/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs4c
import LeanQbe.T.Examples.Bitblast.PropSls.Proofs4
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Rewrite.Program
meta import LeanQbe.T.Examples.Bitblast.PropSls.Host
meta import LeanQbe.T.Examples.Bitblast.PropSls.Proofs4
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.Std3Guard

/-!
# VibeBV Phase 1B End-to-End Test Suite (`VibeBvPhase1Test`)

Exercises and verifies both verified Phase 1B subsystems (`<= std3`, `0` `sorry`):
1. Direct C0 `BVP1` Word-Level Algebraic/Bitwise Rewriter + KnownBits Pass (`rwModule`,
   `bvp1_rewrite_bytes`, `rwModule_ok`, `bvp1_rewrite_bytes_equiv`):
   - Lowering, acyclicity, `fiSupported`, and `FastInterp.compile` checks.
   - Live execution across algebraic identities, KnownBits conflict/carry-bound folding,
     pow2 `mul`/`udiv`/`umod` strength reduction, odd-multiplier modular-inverse cancellation,
     and boolean/`ite` simplification with strict node-count reduction and differential
     semantic checks against `BVLogicalExpr.eval`.
2. Paradigm-C Bitwuzla `Prop` Wasm-SFI SLS (`bvpropAllModule`, `bvpropHostileModule`,
   `bvpropHostModule_ok`, `bvpropLinked_moduleOk`):
   - Live wide 32..64-bit SAT solving returning certified `10#64` via the lowered Wasm guest +
     verified `bvp1_eval_model_bytes` checker, including 64-bit `ULT`/`UMOD` `UINT64_MAX`
     boundary propagation (`vb == 0`, `va == UINT64_MAX`, `t == 0 && vb == 1`).
   - Hostile guest rejection on UNSAT (`x == x + 1`) confirming `0`-solver-WP-LOC soundness.
3. Kernel `#assert_std3` axiom audit (`<= std3`) on all top-level Phase 1B theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.VibeBvPhase1Test

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.Rewrite.Program
open LeanQbe.T.Examples.Bitblast.PropSls
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Structural, Acyclicity, & FastInterp Compilation Checks -/

#guard rwModule.fns.length == 41
#guard rwModule.externs.isEmpty
#guard rwModule.exits.isEmpty
#guard rwModule.checkAcyclic == true
#guard rwModule.fiSupported == true
#guard (FastInterp.compile rwModule).isOk == true

#guard bvpropHostModule.checkAcyclic == true
#guard bvpropAllModule?.isOk == true
#guard bvpropAllModule.checkAcyclic == true
#guard bvpropAllModule.externs.isEmpty
#guard bvpropHostileModule?.isOk == true
#guard bvpropHostileModule.checkAcyclic == true
#guard match GuestBytes.validLoweredRes with
  | .ok (wm, qm) => checkBvpropGuestLinkable wm qm.fns
  | .error _ => false
#guard match GuestBytes.hostileLoweredRes with
  | .ok (wm, qm) => checkBvpropGuestLinkable wm qm.fns
  | .error _ => false

/-! ## 2. Live `bvp1_rewrite_bytes` Harness & Rewrite Verification -/

private def encodeBvp1 (e : BVLogicalExpr) : List UInt8 :=
  match BVProg.encode e with
  | some ws => BVProg.wordsToBytesLE ws
  | none => []

private def bvp1NodeCount (bs : List UInt8) : Nat :=
  if bs.length < 16 then 0
  else u32OfBytesLE (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0)

private def readMemBytes (m : Mem 64) (base : BitVec 64) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => m.getD (base + BitVec.ofNat 64 i) 0

private def runRewrite (inBs : List UInt8) : Option (List UInt8) :=
  let inPtr : BitVec 64 := 0x1000#64
  let outPtr : BitVec 64 := 0x10000#64
  let outCap : Nat := 0x8000
  let workPtr : BitVec 64 := 0x20000#64
  let workCap : Nat := 0x20000
  let m0 : Mem 64 :=
    (inBs.At inPtr) ∪ ((List.replicate outCap (0 : UInt8)).At outPtr) ∪
    ((List.replicate workCap (0 : UInt8)).At workPtr)
  match interpModule rwModule 500000 "bvp1_rewrite_bytes"
      [i64, i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 inBs.length, outPtr, BitVec.ofNat 64 outCap,
        workPtr, BitVec.ofNat 64 workCap, ()) m0 with
  | .ok (ret, ()) m1 =>
    if ret == 0#64 then none
    else some (readMemBytes m1 outPtr ret.toNat)
  | _ => none

private def mkEnv2 (w : Nat) (vx vy : Nat) : BVExpr.Assignment :=
  Lean.RArray.branch 1
    (Lean.RArray.leaf ⟨BitVec.ofNat w vx⟩)
    (Lean.RArray.leaf ⟨BitVec.ofNat w vy⟩)

-- Test 1: Algebraic identity + double negation:
-- `((x + 0) ^ (x ^ x)) == ~~~(~~~x)` -> folds to `BCONST true` (1 node).
private def exAlgId : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let z : BVExpr 64 := .const 0#64
  let lhs : BVExpr 64 := .bin (.bin x .add z) .xor (.bin x .xor x)
  let rhs : BVExpr 64 := .un .not (.un .not x)
  .literal (.bin lhs .eq rhs)

#guard
  let bs := encodeBvp1 exAlgId
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs == 1 && bvp1NodeCount outBs < bvp1NodeCount bs &&
      p.eval (mkEnv2 64 12345 67890) == true
    | none => false
  | none => false

-- Test 2: KnownBits conflict folding:
-- `((x & 0xF0) | 0x05) == ((y & 0xF0) | 0x0A)` -> folds to `BCONST false` (1 node).
private def exKbConflict : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  let lhs : BVExpr 64 := .bin (.bin x .and (.const 0xF0#64)) .or (.const 0x05#64)
  let rhs : BVExpr 64 := .bin (.bin y .and (.const 0xF0#64)) .or (.const 0x0A#64)
  .literal (.bin lhs .eq rhs)

#guard
  let bs := encodeBvp1 exKbConflict
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs == 1 && bvp1NodeCount outBs < bvp1NodeCount bs &&
      p.eval (mkEnv2 64 0xFF 0xFF) == false
    | none => false
  | none => false

-- Test 3: KnownBits monotone-carry `ADD` + unsigned range `ULT` folding:
-- `((x & 0x0F) + (y & 0x0F)) <u 32` -> folds to `BCONST true` (1 node).
private def exKbAddUlt : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  let sum : BVExpr 64 :=
    .bin (.bin x .and (.const 0x0F#64)) .add (.bin y .and (.const 0x0F#64))
  .literal (.bin sum .ult (.const 32#64))

#guard
  let bs := encodeBvp1 exKbAddUlt
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs == 1 && bvp1NodeCount outBs < bvp1NodeCount bs &&
      p.eval (mkEnv2 64 0xFFFF 0xFFFF) == true
    | none => false
  | none => false

-- Test 4: Odd-constant modular inverse cancellation:
-- `(3 * x == 21)` -> rewrites to `(x == 7)` (eliminates 64-bit multiplier).
private def exOddMulInv : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  .literal (.bin (.bin (.const 3#64) .mul x) .eq (.const 21#64))

#guard
  let bs := encodeBvp1 exOddMulInv
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs < bvp1NodeCount bs &&
      p.eval (mkEnv2 64 7 0) == true &&
      p.eval (mkEnv2 64 8 0) == false
    | none => false
  | none => false

-- Test 5: Odd-constant multiplier cancellation `(5 * x == 5 * y)` -> `(x == y)`:
private def exOddMulCancel : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  .literal (.bin (.bin (.const 5#64) .mul x) .eq (.bin (.const 5#64) .mul y))

#guard
  let bs := encodeBvp1 exOddMulCancel
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs < bvp1NodeCount bs &&
      p.eval (mkEnv2 64 42 42) == true &&
      p.eval (mkEnv2 64 42 43) == false
    | none => false
  | none => false

-- Test 6a: Pow2 `mul` zero-gate `append`/`extract` strength reduction + `extract` folding:
-- `extract[4..60](x * 16) == extract[0..60](x)` -> folds to `BCONST true` (1 node, 0 `MUL`!).
private def exPow2Extract : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let lhs : BVExpr 60 := .extract 4 60 (.bin x .mul (.const 16#64))
  let rhs : BVExpr 60 := .extract 0 60 x
  .literal (.bin lhs .eq rhs)

#guard
  let bs := encodeBvp1 exPow2Extract
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs == 1 &&
      p.eval (mkEnv2 64 0x123456789 0) == true
    | none => false
  | none => false

-- Test 6b: Truncating `extract[0..32](x * y) == extract[0..32](x) * extract[0..32](y)` -> 1 node.
private def exTruncMulExtract : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  let lhs : BVExpr 32 := .extract 0 32 (.bin x .mul y)
  let rhs : BVExpr 32 := .bin (.extract 0 32 x) .mul (.extract 0 32 y)
  .literal (.bin lhs .eq rhs)

#guard
  let bs := encodeBvp1 exTruncMulExtract
  match runRewrite bs with
  | some outBs =>
    match BVProg.parse outBs with
    | some p =>
      bvp1NodeCount outBs == 1 &&
      p.eval (mkEnv2 64 0x123456789 0x987654321) == true
    | none => false
  | none => false

/-! ## 3. Live Paradigm-C Bitwuzla `Prop` Wasm-SFI SLS Tests -/

private def runPropSls (m : LeanQbe.T.Module) (progBs : List UInt8)
    (fuel : Nat := 2000000) : Option (BitVec 64) :=
  let progPtr : BitVec 64 := 0x1000#64
  let vmCtxPtr : BitVec 64 := 0x8000#64
  let vmMemBase : BitVec 64 := 0x10000#64
  let vmMemLen : Nat := 0x20000
  let workPtr : BitVec 64 := 0x40000#64
  let workCap : Nat := 0x8000
  let vmHdr : List UInt8 :=
    Int.toBytes 8 vmMemBase.toNat ++ Int.toBytes 8 vmMemLen ++ Int.toBytes 8 vmMemLen
  let m0 : Mem 64 :=
    (progBs.At progPtr) ∪ (vmHdr.At vmCtxPtr) ∪
    ((List.replicate vmMemLen (0 : UInt8)).At vmMemBase) ∪
    ((List.replicate workCap (0 : UInt8)).At workPtr)
  match interpModule m 2000000 "bvprop_solve_bytes"
      [i64, i64, i64, i64, i64, i64] [i64]
      (progPtr, BitVec.ofNat 64 progBs.length, vmCtxPtr,
        workPtr, BitVec.ofNat 64 workCap, BitVec.ofNat 64 fuel, ()) m0 with
  | .ok (ret, ()) _ => some ret
  | _ => none

-- Wide 64-bit SAT arithmetic + multiplier: `(x * 3 + y == 0x123456789ABCDEF0) && (x != 0)`
private def exSat64Mul : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  let eq1 : BVLogicalExpr :=
    .literal (.bin (.bin (.bin x .mul (.const 3#64)) .add y) .eq (.const 0x123456789ABCDEF0#64))
  let ne0 : BVLogicalExpr := .not (.literal (.bin x .eq (.const 0#64)))
  .gate .and eq1 ne0

-- Certified SAT (`10#64`) via lowered Wasm `Prop` guest + verified `bvp1_eval_model_bytes`!
#guard runPropSls bvpropAllModule (encodeBvp1 exSat64Mul) == some 10#64

-- Wide 32-bit SAT linear/bitwise system: `(x ^ 0xA5A55A5A) + y == 0xDEADBEEF`
private def exSat32XorAdd : BVLogicalExpr :=
  let x : BVExpr 32 := .var 0
  let y : BVExpr 32 := .var 1
  .literal (.bin (.bin (.bin x .xor (.const 0xA5A55A5A#32)) .add y) .eq (.const 0xDEADBEEF#32))

#guard runPropSls bvpropAllModule (encodeBvp1 exSat32XorAdd) == some 10#64

-- 64-bit `ULT` / `UMOD` `UINT64_MAX` boundary regression (`vb == 0`, `va == UINT64_MAX`,
-- `t == 0 && vb == 1`, exercising `rand_upto(rng, UINT64_MAX)` without `% 0ULL` Wasm traps):
private def exSat64UltUmodBoundary : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  let y : BVExpr 64 := .var 1
  let z : BVExpr 64 := .var 2
  let umax : BVExpr 64 := .const 0xFFFFFFFFFFFFFFFF#64
  let umodArm : BVLogicalExpr :=
    .literal (.bin (.bin (.bin x .umod (.const 1#64)) .or (.const 5#64)) .eq (.const 0#64))
  let goalZ : BVLogicalExpr := .literal (.bin z .eq (.const 0x123456789ABCDEF0#64))
  let goalY : BVLogicalExpr := .literal (.bin y .eq (.const 0xFEDCBA9876543210#64))
  let nUltZero : BVLogicalExpr := .not (.literal (.bin x .ult (.const 0#64)))
  let nUmaxUlt : BVLogicalExpr := .not (.literal (.bin umax .ult y))
  .gate .and (.gate .or umodArm goalZ)
    (.gate .and (.gate .or umodArm goalY) (.gate .and nUltZero nUmaxUlt))

#guard runPropSls bvpropAllModule (encodeBvp1 exSat64UltUmodBoundary) == some 10#64

-- UNSAT 64-bit `ULT` boundary (`(x <u 0) || (UINT64_MAX <u x)`): rejected by both guests.
private def exUnsat64UltBoundary : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  .gate .or (.literal (.bin x .ult (.const 0#64)))
    (.literal (.bin (.const 0xFFFFFFFFFFFFFFFF#64) .ult x))

#guard runPropSls bvpropHostileModule (encodeBvp1 exUnsat64UltBoundary) == some 0#64
#guard runPropSls bvpropAllModule (encodeBvp1 exUnsat64UltBoundary) 200 == some 0#64

-- UNSAT formula `x == x + 1`: hostile Wasm guest MUST be rejected (`0#64`, never `10#64`)!
private def exUnsat64 : BVLogicalExpr :=
  let x : BVExpr 64 := .var 0
  .literal (.bin x .eq (.bin x .add (.const 1#64)))

#guard runPropSls bvpropHostileModule (encodeBvp1 exUnsat64) == some 0#64
#guard runPropSls bvpropAllModule (encodeBvp1 exUnsat64) 200 == some 0#64

/-! ## 4. Kernel `#assert_std3` Axiom Audit (`<= std3`) -/

#assert_std3 rwModule_ok
#assert_std3 bvp1_rewrite_bytes_equiv
#assert_std3 bvp1_eval_model_bytes_wp
#assert_std3 bvprop_solve_bytes_wp
#assert_std3 bvpropHostModule_ok
#assert_std3 bvprop_wasm_guest_moduleOk
#assert_std3 bvpropLinked_moduleOk
#assert_std3 validBvpropLinked_moduleOk
#assert_std3 hostileBvpropLinked_moduleOk
#assert_std3 GuestBytes.valid_decodeNormalizeAndLowerWasm_ok
#assert_std3 GuestBytes.valid_decodeNormalizeAndLowerWasm_semScc
#assert_std3 GuestBytes.hostile_decodeNormalizeAndLowerWasm_ok
#assert_std3 GuestBytes.hostile_decodeNormalizeAndLowerWasm_semScc

end LeanQbeTest.T.VibeBvPhase1Test
