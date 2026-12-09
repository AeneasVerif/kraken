/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.SuperOpSpec
import LeanQbe.T.FastInterp.SuperOpLemmas
meta import LeanQbe.T.FastInterp.SuperOpSpec
meta import LeanQbe.T.FastInterp.SuperOpLemmas

/-!
# Verification, Negative CFG-Safety, & Axiom Tests for `SuperOpSpec` / `SuperOpLemmas`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpSuperOpTest

open LeanQbe.T.FastInterp

private def full64 : UInt64 := 0xffffffffffffffff
private def full32 : UInt64 := 0xffffffff

private def mkTestWord (opc b1 b2 b3 : UInt8) (imm : UInt32 := 0) : ByteArray :=
  let a : Array UInt8 := #[
    opc, b1, b2, b3,
    UInt8.ofNat (imm.toNat &&& 0xff),
    UInt8.ofNat ((imm.toNat >>> 8) &&& 0xff),
    UInt8.ofNat ((imm.toNat >>> 16) &&& 0xff),
    UInt8.ofNat ((imm.toNat >>> 24) &&& 0xff)
  ]
  ByteArray.mk a

/-! ## 1. Positive Mining / Validator Smoke Tests -/

private def progPos : Prog := {
  code := #[
    .shlI 1 0 3 full64,
    .addM 1 2 1 full64,
    .ld8 3 1 full64,
    .addI 0 0 1 full32,
    .jmp 0,
    .ret 3
  ]
  fns := #[⟨0, 6, 3, 1, 4⟩]
  fnNames := #["f"]
}

#guard
  let plan := scanSuperOps progPos
  verifySuperScan progPos plan &&
  plan[0]! == 1 && plan[1]! == 0 && plan[2]! == 0 &&
  plan[3]! == 4 && plan[4]! == 0 && plan[5]! == 0

#guard
  let w : ByteArray :=
    mkTestWord 2 1 0 3 ++
    mkTestWord BaseKind.addM64.opcode 1 2 1 ++
    mkTestWord BaseKind.ld8.opcode 3 1 0 ++
    mkTestWord 8 0 0 0 1 ++
    mkTestWord BaseKind.jmp.opcode 0 0 0 0 ++
    mkTestWord 255 3 0 0 0
  verifySuperWords progPos w

/-! ## 2. Negative CFG-Safety Validator Tests -/

-- Branch targeting interior `pc = 1` blocks fusing `[0, 1, 2]`, while `[1, 2]` stays valid.
private def progInteriorBranch : Prog := {
  code := #[
    .shlI 1 0 3 full64,
    .addM 1 2 1 full64,
    .ld8 3 1 full64,
    .jmp 1
  ]
  fns := #[⟨0, 4, 3, 1, 4⟩]
  fnNames := #["g"]
}

#guard
  let plan := scanSuperOps progInteriorBranch
  verifySuperScan progInteriorBranch plan &&
  plan[0]! == 0 &&
  !verifySuperScan progInteriorBranch #[1, 0, 0, 0] &&
  !verifySuperScan progInteriorBranch #[2, 0, 0, 0]

#guard
  let badWords : ByteArray :=
    mkTestWord 2 1 0 3 ++
    mkTestWord BaseKind.addM64.opcode 1 2 1 ++
    mkTestWord BaseKind.ld8.opcode 3 1 0 ++
    mkTestWord BaseKind.jmp.opcode 0 0 0 1
  !verifySuperWords progInteriorBranch badWords

-- Call return site `pc = 1` and function entry `pc = 3` block cross-boundary fusion.
private def progCallBoundary : Prog := {
  code := #[
    .call 1 0 0,
    .shlI 1 0 3 full64,
    .ret 1,
    .addM 1 2 1 full64,
    .ret 1
  ]
  fns := #[⟨0, 3, 1, 1, 3⟩, ⟨3, 2, 3, 1, 4⟩]
  fnNames := #["main", "callee"]
}

#guard
  let wBadCrossCall : ByteArray :=
    mkTestWord 5 0 0 0 ++
    mkTestWord BaseKind.addM64.opcode 1 2 1 ++
    mkTestWord 255 1 0 0 ++
    mkTestWord BaseKind.addM64.opcode 1 2 1 ++
    mkTestWord 255 1 0 0
  let wBadCrossFn : ByteArray :=
    mkTestWord 255 0 0 0 ++
    mkTestWord BaseKind.shlI64.opcode 1 0 3 ++
    mkTestWord 73 1 0 0 ++
    mkTestWord BaseKind.ld8.opcode 1 2 1 ++
    mkTestWord 255 1 0 0
  !verifySuperWords progCallBoundary wBadCrossCall &&
  !verifySuperWords progCallBoundary wBadCrossFn

-- Component byte mismatch at `pc + 1` must be rejected by `verifySuperWords`.
#guard
  let badTail : ByteArray :=
    mkTestWord 5 1 0 3 ++
    mkTestWord BaseKind.jmp.opcode 1 2 1 ++
    mkTestWord BaseKind.ld8.opcode 3 1 0 ++
    mkTestWord BaseKind.addI32.opcode 0 0 0 1 ++
    mkTestWord BaseKind.jmp.opcode 0 0 0 0 ++
    mkTestWord 255 3 0 0 0
  !verifySuperWords progPos badTail

/-! ## 3. Kernel Axiom Footprint Audits (`<= std3`) -/

/-- info:
'LeanQbe.T.FastInterp.superTable_wf' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.superTable_wf

/-- info:
'LeanQbe.T.FastInterp.superIdxOfOp?_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.superIdxOfOp?_spec

/-- info:
'LeanQbe.T.FastInterp.superOp_baseOp_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.superOp_baseOp_disjoint

/-- info:
'LeanQbe.T.FastInterp.computeSuperTargets_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.computeSuperTargets_complete

/-- info:
'LeanQbe.T.FastInterp.verifySuperScan_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.verifySuperScan_sound

/-- info:
'LeanQbe.T.FastInterp.verifySuperWords_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.verifySuperWords_sound

/-- info:
'LeanQbe.T.FastInterp.acc_transGen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.acc_transGen

/-- info:
'LeanQbe.T.FastInterp.safeHalts_step2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.safeHalts_step2

/-- info:
'LeanQbe.T.FastInterp.safeHalts_step3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.safeHalts_step3

/-- info:
'LeanQbe.T.FastInterp.poolHalts_step2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.poolHalts_step2

/-- info:
'LeanQbe.T.FastInterp.poolHalts_step3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.poolHalts_step3

end LeanQbeTest.T.FastInterpSuperOpTest
