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

/-! ## 3. Inline Executor Probe (`0` closure / `0` apply check in C) -/

private def probeWords : ByteArray :=
  mkTestWord 2 1 0 3 ++
  mkTestWord BaseKind.addM64.opcode 1 2 1 ++
  mkTestWord BaseKind.addI64.opcode 3 1 0 100

private theorem probeWords_sz : probeWords.size = 24 := by
  unfold probeWords mkTestWord; decide

private theorem probeWords_lt : probeWords.size < superWordsLimit := by
  rw [probeWords_sz]; decide

private theorem probe_off8 : (8 : USize).toNat + 8 ≤ probeWords.size := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  rw [h8, probeWords_sz]; decide

private theorem probe_off16 : (16 : USize).toNat + 8 ≤ probeWords.size := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h16 : (16 : USize).toNat = 16 := by
    change 16 % USize.size = 16
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 16 < 2 ^ System.Platform.numBits))
  rw [h16, probeWords_sz]; decide

private theorem ss1_slotOk {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    {hi : ByteArray} (hhi : hi.size = 2048) :
    Frame.SlotOk hi (ss1 w off hf hz) := by
  unfold ss1 Frame.SlotOk
  have hb := (sb1 w off hf hz).toNat_lt
  rw [UInt8.toNat_toUInt16, hhi]; omega

private theorem ss2_slotOk {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    {hi : ByteArray} (hhi : hi.size = 2048) :
    Frame.SlotOk hi (ss2 w off hf hz) := by
  unfold ss2 Frame.SlotOk
  have hb := (sb2 w off hf hz).toNat_lt
  rw [UInt8.toNat_toUInt16, hhi]; omega

private theorem ss3_slotOk {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    {hi : ByteArray} (hhi : hi.size = 2048) :
    Frame.SlotOk hi (ss3 w off hf hz) := by
  unfold ss3 Frame.SlotOk
  have hb := (sb3 w off hf hz).toNat_lt
  rw [UInt8.toNat_toUInt16, hhi]; omega

@[noinline] private def runTripleProbe (hi mem : ByteArray)
    (hhi : hi.size = 2048) (hmem : mem.size < USize.size) : UInt64 :=
  have hlt : hi.size < USize.size :=
    Nat.lt_of_lt_of_le (by rw [hhi]; decide) USize.le_size
  have h0_lt : (0 : USize).toNat + 8 ≤ probeWords.size := by rw [probeWords_sz]; decide
  have hsafe1 : VM.InstrSafe progPos ⟨0, hi, mem, [], 0⟩
      (decodeBaseWord .shlI64 probeWords 0 h0_lt probeWords_lt) :=
    ⟨ss1_slotOk hhi, ss2_slotOk hhi⟩
  let hstep2 : ∀ (hiA memA : ByteArray),
      VM.stepSafeAux progPos progPos.fns rfl 0 hi mem ⟨[], [], 0, 0⟩ hmem hlt
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord .shlI64 probeWords 0 h0_lt probeWords_lt) hsafe1 =
        .next (0 + 1) hiA memA ⟨[], [], 0, 0⟩ →
      VM.InstrSafe progPos ⟨0 + 1, hiA, memA, [], 0⟩
        (decodeBaseWord .addM64 probeWords 8 probe_off8 probeWords_lt) := by
    intro hiA memA hst
    have hhiA := (stepSafeAux_base_sizes hst).1.trans hhi
    exact ⟨ss1_slotOk hhiA, ss2_slotOk hhiA, ss3_slotOk hhiA⟩
  let hstep3 : ∀ (hiA memA : ByteArray) (hhiA : hiA.size < USize.size)
      (hmemA : memA.size < USize.size)
      (hauxA : VM.stepSafeAux progPos progPos.fns rfl 0 hi mem ⟨[], [], 0, 0⟩ hmem hlt
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord .shlI64 probeWords 0 h0_lt probeWords_lt) hsafe1 =
        .next (0 + 1) hiA memA ⟨[], [], 0, 0⟩)
      (hiB memB : ByteArray),
      VM.stepSafeAux progPos progPos.fns rfl (0 + 1) hiA memA ⟨[], [], 0, 0⟩ hmemA hhiA
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord .addM64 probeWords 8 probe_off8 probeWords_lt)
        (hstep2 hiA memA hauxA) = .next (0 + 2) hiB memB ⟨[], [], 0, 0⟩ →
      VM.InstrSafe progPos ⟨0 + 2, hiB, memB, [], 0⟩
        (decodeBaseWord .addI64 probeWords 16 probe_off16 probeWords_lt) := by
    intro hiA memA _ _ hauxA hiB memB hst
    have hhiA := (stepSafeAux_base_sizes hauxA).1.trans hhi
    have hhiB := (stepSafeAux_base_sizes hst).1.trans hhiA
    exact ⟨ss1_slotOk hhiB, ss2_slotOk hhiB⟩
  execSuperTriple progPos .shlI64 .addM64 .addI64 rfl rfl
    probeWords 0 8 16 h0_lt probe_off8 probe_off16 probeWords_lt
    0 hi mem hlt hmem hsafe1 hstep2 hstep3
    fun _pc1 _hi1 _mem1 _hhi1 _hmem1 _pc2 _hi2 _mem2 _hhi2 _hmem2
        _pc3 hi3 _mem3 hhi3 _hmem3 _h1 _h2 ha1 ha2 ha3 =>
      have hhi3_eq : hi3.size = 2048 :=
        (stepSafeAux_base_sizes ha3).1.trans
          ((stepSafeAux_base_sizes ha2).1.trans ((stepSafeAux_base_sizes ha1).1.trans hhi))
      Frame.get hi3 3 (by unfold Frame.SlotOk; rw [hhi3_eq]; decide) hhi3

private def testProbeHi0 : ByteArray :=
  let hi0 : ByteArray := ByteArray.mk (Array.replicate 2048 0)
  have h0 : hi0.size = 2048 := by show (Array.replicate 2048 (0 : UInt8)).size = 2048; simp
  have hlt0 : hi0.size < USize.size :=
    Nat.lt_of_lt_of_le (by rw [h0]; decide) USize.le_size
  let hi1 := Frame.set hi0 0 5 (by unfold Frame.SlotOk; rw [h0]; decide) hlt0
  have h1 : hi1.size = 2048 := by rw [Frame.set_size, h0]
  have hlt1 : hi1.size < USize.size :=
    Nat.lt_of_lt_of_le (by rw [h1]; decide) USize.le_size
  Frame.set hi1 2 7 (by unfold Frame.SlotOk; rw [h1]; decide) hlt1

private theorem testProbeHi0_sz : testProbeHi0.size = 2048 := by
  unfold testProbeHi0
  rw [Frame.set_size, Frame.set_size]
  show (Array.replicate 2048 (0 : UInt8)).size = 2048
  simp

private theorem empty_mem_lt : ByteArray.empty.size < USize.size :=
  Nat.lt_of_lt_of_le (by decide) USize.le_size

#guard runTripleProbe testProbeHi0 ByteArray.empty testProbeHi0_sz empty_mem_lt == 147

/-! ## 4. Kernel Axiom Footprint Audits (`<= std3`) -/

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

/-- info:
'LeanQbe.T.FastInterp.withBaseStep_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.withBaseStep_spec

/-- info:
'LeanQbe.T.FastInterp.stepSafeAux_base_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSafeAux_base_sizes

/-- info:
'LeanQbe.T.FastInterp.stepLoop_of_baseAux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepLoop_of_baseAux

/-- info:
'LeanQbe.T.FastInterp.stepSafe_of_baseAux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSafe_of_baseAux

/-- info:
'LeanQbe.T.FastInterp.execSuperPair_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSuperPair_spec

/-- info:
'LeanQbe.T.FastInterp.execSuperTriple_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSuperTriple_spec

end LeanQbeTest.T.FastInterpSuperOpTest
