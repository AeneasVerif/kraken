/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelRefLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas

import LeanQbe.T.OpsLemmas

/-!
# Bytecode Soundness for `scanU8ParseDec` (`LeanQbe.T.FastInterp.ScanKernelDecLemmas`)

Establishes `checkScanU8DecAt_sound` and `scanU8Dec_concrete_equiv` (`<= std3`, `0` sorry).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 5. Bytecode Soundness for `scanU8ParseDec` (`checkScanU8DecAt_sound`) -/

private structure ScanU8DecIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU8DecDesc) : Prop where
  sPLt : desc.sP.toNat < fn.numSlots.toNat
  sValLt : desc.sVal.toNat < fn.numSlots.toNat
  sCLt : desc.sC.toNat < fn.numSlots.toNat
  sDLt : desc.sD.toNat < fn.numSlots.toNat
  sPNeVal : desc.sP ≠ desc.sVal
  sPNeC : desc.sP ≠ desc.sC
  sPNeD : desc.sP ≠ desc.sD
  sValNeC : desc.sVal ≠ desc.sC
  sValNeD : desc.sVal ≠ desc.sD
  sCNeD : desc.sC ≠ desc.sD
  nonDigLiveSz : (liveIn.getD desc.nonDigOff #[]).size = fn.numSlots.toNat
  ovfLiveSz : (liveIn.getD desc.ovfOff #[]).size = fn.numSlots.toNat
  eofLiveSz : (liveIn.getD desc.eofOff #[]).size = fn.numSlots.toNat
  eofStep : desc.isRotated = false → ∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd →
    ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
      s1.pc = fn.entry.toNat + desc.eofOff ∧ s1.mem = s.mem ∧
      s1.stk = s.stk ∧ s1.retCount = s.retCount ∧ s1.frame = s.frame
  iter : ∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP ≠ AVM.frameGet s.frame desc.sEnd →
    match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some c =>
      let d := c - 48
      if d < 10 then
        let val' := AVM.frameGet s.frame desc.sVal * 10 + d
        if val' < desc.lim then
          let p' := AVM.frameGet s.frame desc.sP + 1
          let isEofNext := desc.isRotated && (p' == AVM.frameGet s.frame desc.sEnd)
          ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
            s1.pc = fn.entry.toNat + (if isEofNext then desc.eofOff else desc.headerOff) ∧
            s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
            s1.frame.length = fn.numSlots.toNat ∧
            AVM.frameGet s1.frame desc.sP = p' ∧
            AVM.frameGet s1.frame desc.sEnd = AVM.frameGet s.frame desc.sEnd ∧
            AVM.frameGet s1.frame desc.sVal = val' ∧
            ((liveIn.getD desc.eofOff #[]).getD desc.sC.toNat false = true →
              AVM.frameGet s1.frame desc.sC = c) ∧
            ((liveIn.getD desc.eofOff #[]).getD desc.sD.toNat false = true →
              AVM.frameGet s1.frame desc.sD = d) ∧
            (∀ u, u < fn.numSlots.toNat →
              u ≠ desc.sP.toNat → u ≠ desc.sVal.toNat → u ≠ desc.sC.toNat → u ≠ desc.sD.toNat →
              ((liveIn.getD desc.nonDigOff #[]).getD u false = true ∨
               (liveIn.getD desc.ovfOff #[]).getD u false = true ∨
               (liveIn.getD desc.eofOff #[]).getD u false = true) →
              s1.frame.getD u 0 = s.frame.getD u 0)
        else
          ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
            s1.pc = fn.entry.toNat + desc.ovfOff ∧
            s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
            s1.frame.length = fn.numSlots.toNat ∧
            AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP ∧
            AVM.frameGet s1.frame desc.sVal = val' ∧
            ((liveIn.getD desc.ovfOff #[]).getD desc.sC.toNat false = true →
              AVM.frameGet s1.frame desc.sC = c) ∧
            ((liveIn.getD desc.ovfOff #[]).getD desc.sD.toNat false = true →
              AVM.frameGet s1.frame desc.sD = d) ∧
            (∀ u, u < fn.numSlots.toNat →
              u ≠ desc.sP.toNat → u ≠ desc.sVal.toNat → u ≠ desc.sC.toNat → u ≠ desc.sD.toNat →
              (liveIn.getD desc.ovfOff #[]).getD u false = true →
              s1.frame.getD u 0 = s.frame.getD u 0)
      else
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.nonDigOff ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP ∧
          AVM.frameGet s1.frame desc.sVal = AVM.frameGet s.frame desc.sVal ∧
          AVM.frameGet s1.frame desc.sC = c ∧
          AVM.frameGet s1.frame desc.sD = d ∧
          (∀ u, u < fn.numSlots.toNat →
            u ≠ desc.sP.toNat → u ≠ desc.sVal.toNat → u ≠ desc.sC.toNat → u ≠ desc.sD.toNat →
            (liveIn.getD desc.nonDigOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0)

private theorem step_dec_hdr3 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdrOff : Nat} {sC sP sD t1 : Slot} {sh1 : UInt8} {s : AVM.State} {c : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : hdrOff + 3 < slice.size)
    (h0 : slice[hdrOff]? = some (.ld1 sC sP 255))
    (h1 : slice[hdrOff + 1]? = some (.subI sD sC 48 0xffffffffffffffff))
    (h2 : slice[hdrOff + 2]? = some (.cmpI 2 t1 sD 10 sh1))
    (hpc : s.pc = fn.entry.toNat + hdrOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hCLt : sC.toNat < fn.numSlots.toNat) (hDLt : sD.toNat < fn.numSlots.toNat)
    (ht1Lt : t1.toNat < fn.numSlots.toNat)
    (hCD : sC ≠ sD) (ht1C : sC ≠ t1) (ht1D : sD ≠ t1)
    (hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff = some c) :
    let d := c - 48
    let v1 := evalCmp 2 sh1 d 10
    let f3 := AVM.frameSet (AVM.frameSet (AVM.frameSet s.frame sC c) sD d) t1 v1
    (∀ r, AVM.run P (3 + r) s =
      AVM.run P r { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }) ∧
    f3.length = fn.numSlots.toNat ∧
    AVM.frameGet f3 t1 = v1 ∧ AVM.frameGet f3 sC = c ∧ AVM.frameGet f3 sD = d ∧
    (∀ u, u ≠ sC.toNat → u ≠ sD.toNat → u ≠ t1.toNat → f3.getD u 0 = s.frame.getD u 0) := by
  let f1 := AVM.frameSet s.frame sC c
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode hdrOff (by omega), h0]
    dsimp only [Instr.sem, AVM.dstep]; rw [hld]; simp [f1, s1, hpc, Nat.add_assoc]
  let d := c - 48
  let f2 := AVM.frameSet f1 sD d
  let s2 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (hdrOff + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_frameSet_self _ (by rw [hlen]; exact hCLt), u64_and_allOnes_eq]
    simp [d, f2, s2,
      show fn.entry.toNat + (hdrOff + 1) + 1 = fn.entry.toNat + (hdrOff + 2) by omega]
  let v1 := evalCmp 2 sh1 d 10
  let f3 := AVM.frameSet f2 t1 v1
  let s3 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }
  have hs2 : AVM.step P s2 = .next s3 := by
    unfold AVM.step; dsimp only [s2]; rw [hcode (hdrOff + 2) (by omega), h2]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, hDLt])]
    simp [v1, f3, s3,
      show fn.entry.toNat + (hdrOff + 2) + 1 = fn.entry.toNat + (hdrOff + 3) by omega]
  refine ⟨fun r => ?_, by simp [AVM.frameSet, hlen],
    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, ht1Lt]), ?_, ?_, ?_⟩
  · rw [show 3 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs2]
  · rw [frameGet_set_ne _ ht1C, frameGet_set_ne _ hCD,
      frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)]
  · rw [frameGet_set_ne _ ht1D,
      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hDLt])]
  · intro u huC huD hu1
    rw [frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huC]

private theorem step_dec_body4 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdrOff : Nat} {t1 sVal a1 b1 sD t2 : Slot} {bodyPc : UInt32} {lim : UInt64} {sh2 : UInt8}
    {s : AVM.State} {f3 : List UInt64} {v1 val0 d : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hhdr4 : hdrOff + 4 < slice.size) (hBodyLe : fn.entry.toNat ≤ bodyPc.toNat)
    (hBt5 : bodyPc.toNat - fn.entry.toNat + 5 < slice.size)
    (h3 : slice[hdrOff + 3]? = some (.jnz t1 bodyPc))
    (hb0 : slice[bodyPc.toNat - fn.entry.toNat]? = some (.mulI sVal sVal 10 0xffffffffffffffff))
    (hb1 : slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.addM sVal a1 b1 0xffffffffffffffff))
    (hb2 : slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.cmpI 2 t2 sVal lim sh2))
    (hAddArgs : (a1 = sVal ∧ b1 = sD) ∨ (a1 = sD ∧ b1 = sVal))
    (hlen3 : f3.length = fn.numSlots.toNat)
    (hValLt : sVal.toNat < fn.numSlots.toNat) (ht2Lt : t2.toNat < fn.numSlots.toNat)
    (hValD : sVal ≠ sD) (ht2Val : t2 ≠ sVal)
    (hf3t1 : AVM.frameGet f3 t1 = v1) (hv1nz : (v1 != 0) = true)
    (hf3Val : AVM.frameGet f3 sVal = val0) (hf3D : AVM.frameGet f3 sD = d) :
    let bt := bodyPc.toNat - fn.entry.toNat
    let val' := val0 * 10 + d
    let v2 := evalCmp 2 sh2 val' lim
    let fB3 := AVM.frameSet (AVM.frameSet (AVM.frameSet f3 sVal (val0 * 10)) sVal val') t2 v2
    (∀ r, AVM.run P (4 + r) { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 } =
      AVM.run P r { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }) ∧
    fB3.length = fn.numSlots.toNat ∧
    AVM.frameGet fB3 t2 = v2 ∧ AVM.frameGet fB3 sVal = val' ∧
    (∀ u, u ≠ sVal.toNat → u ≠ t2.toNat → fB3.getD u 0 = f3.getD u 0) := by
  let bt := bodyPc.toNat - fn.entry.toNat
  let s3 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }
  let sB0 : AVM.State := { s with pc := fn.entry.toNat + bt, frame := f3 }
  have hs3 : AVM.step P s3 = .next sB0 := by
    unfold AVM.step; dsimp only [s3]; rw [hcode (hdrOff + 3) (by omega), h3]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf3t1, hv1nz]
    simp [sB0, bt, Nat.add_sub_of_le hBodyLe]
  let fB1 := AVM.frameSet f3 sVal (val0 * 10)
  let sB1 : AVM.State := { s with pc := fn.entry.toNat + (bt + 1), frame := fB1 }
  have hsb0 : AVM.step P sB0 = .next sB1 := by
    unfold AVM.step; dsimp only [sB0]; rw [hcode bt (by omega), hb0]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf3Val, u64_and_allOnes_eq]
    simp [fB1, sB1, Nat.add_assoc]
  let val' := val0 * 10 + d
  let fB2 := AVM.frameSet fB1 sVal val'
  let sB2 : AVM.State := { s with pc := fn.entry.toNat + (bt + 2), frame := fB2 }
  have haddVal : (AVM.frameGet fB1 a1 + AVM.frameGet fB1 b1) &&& 0xffffffffffffffff = val' := by
    have hVal1 : AVM.frameGet fB1 sVal = val0 * 10 :=
      frameGet_frameSet_self _ (by rw [hlen3]; exact hValLt)
    have hD1 : AVM.frameGet fB1 sD = d := by rw [frameGet_set_ne _ hValD.symm, hf3D]
    rcases hAddArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hVal1, hD1, u64_and_allOnes_eq]
    · rw [hVal1, hD1, u64_and_allOnes_eq, UInt64.add_comm]
  have hsb1 : AVM.step P sB1 = .next sB2 := by
    unfold AVM.step; dsimp only [sB1]; rw [hcode (bt + 1) (by omega), hb1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [haddVal, show fn.entry.toNat + (bt + 1) + 1 = fn.entry.toNat + (bt + 2) by omega]
  let v2 := evalCmp 2 sh2 val' lim
  let fB3 := AVM.frameSet fB2 t2 v2
  let sB3 : AVM.State := { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }
  have hfB2Val : AVM.frameGet fB2 sVal = val' :=
    frameGet_frameSet_self _ (by simp [fB1, AVM.frameSet, hlen3, hValLt])
  have hsb2 : AVM.step P sB2 = .next sB3 := by
    unfold AVM.step; dsimp only [sB2]; rw [hcode (bt + 2) (by omega), hb2]
    dsimp only [Instr.sem, AVM.dstep]; rw [hfB2Val]
    simp [v2, fB3, sB3, show fn.entry.toNat + (bt + 2) + 1 = fn.entry.toNat + (bt + 3) by omega]
  refine ⟨fun r => ?_, by simp [AVM.frameSet, hlen3],
    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen3, ht2Lt]),
    by rw [frameGet_set_ne _ ht2Val.symm, hfB2Val], fun u huV hu2 => ?_⟩
  · rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega, Nat.add_comm 1 (1 + (1 + (1 + r)))]
    dsimp only [AVM.run]; rw [hs3, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hsb0, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hsb1, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb2]
  · rw [frameSet_getD_ne _ _ _ hu2, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huV]

private theorem checkScanU8DecBody_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st hdrOff : Nat} {topEof? : Option (Slot × Nat)}
    {desc : ScanU8DecDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (htop : match topEof? with
      | none => hdrOff = st
      | some (sEndTop, eofOffTop) =>
        hdrOff = st + 1 ∧ st < slice.size ∧
        ∃ a0 b0 eofPc, slice[st]? = some (.jeq a0 b0 eofPc) ∧
          fn.entry.toNat ≤ eofPc.toNat ∧ eofOffTop = eofPc.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 desc.sP = some sEndTop)
    (hchk : checkScanU8DecBody fn slice liveIn st hdrOff topEof? = some desc) :
    ScanU8DecIterContract P fn liveIn desc := by
  unfold checkScanU8DecBody at hchk
  dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || hdrOff + 4 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || hdrOff + 4 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hhdr4 : hdrOff + 4 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i sC sP sD sC1 t1 sD2 sh1 t1' bodyPc h0 h1 h2 h3
    split at hchk <;> try cases hchk
    rename_i hHdrCond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrCond
    rcases hHdrCond with ⟨⟨⟨heqC1, heqD2⟩, heqT1'⟩, hBodyLe⟩
    subst sC1; subst sD2; subst t1'
    split at hchk <;> try cases hchk
    rename_i hBt5
    split at hchk <;> try cases hchk
    rename_i sVal sVal0 sVal1 a1 b1 t2 sVal2 lim sh2 t2' ovfPc sP4d sP4s i5
      hb0 hb1 hb2 hb3 hb4 hb5
    split at hchk <;> try cases hchk
    rename_i hBdyCond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBdyCond
    rcases hBdyCond with ⟨⟨⟨⟨⟨⟨⟨heqV0, heqV1⟩, heqV2⟩, hAddArgs⟩, heqT2'⟩, heqP4d⟩, heqP4s⟩, hOvfLe⟩
    subst sVal0; subst sVal1; subst sVal2; subst t2'; subst sP4d; subst sP4s
    split at hchk <;> try cases hchk
    rename_i sEnd eofOff isRotated hLatch
    split at hchk <;> try cases hchk
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn,
      Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨hPcs, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨⟨hOvfLt, hEofLt⟩, hNdSz⟩, hOvfSz⟩, hEofSz⟩
    rcases hBds with ⟨⟨⟨hPLt, hEndLt, hValLt, hCLt, hDLt⟩, ht1Lt⟩, ht2Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPEnd, hPVal⟩, hPC⟩, hPD⟩, hEndVal⟩, hEndC⟩, hEndD⟩,
      hValC⟩, hValD⟩, hCD⟩, ⟨ht1P, ht1End, ht1Val, ht1C, ht1D⟩⟩, ht2P⟩, ht2End⟩, ht2Val⟩
    rcases hDead with ⟨⟨⟨⟨⟨ht1Nd, ht1Ovf⟩, ht1Eof⟩, ht2Ovf⟩, ht2Eof⟩, ht2Nd⟩
    -- Prove topEof / rotated flag correspondence
    have hRotSpec : (isRotated = false →
        ∃ (eofOffTop : Nat) (a0 b0 : Slot) (eofPc : UInt32),
          topEof? = some (sEnd, eofOffTop) ∧ eofOff = eofOffTop ∧ hdrOff = st + 1 ∧
          st < slice.size ∧ slice[st]? = some (.jeq a0 b0 eofPc) ∧
          fn.entry.toNat ≤ eofPc.toNat ∧ eofOffTop = eofPc.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 sP = some sEnd) := by
      intro hRotF
      cases htopEq : topEof? with
      | none =>
        simp only [htopEq] at hLatch
        cases i5 <;> simp only at hLatch <;> try cases hLatch
        · split at hLatch <;> try cases hLatch
          split at hLatch <;> try cases hLatch
          split at hLatch <;> try cases hLatch
          cases hRotF
        · split at hLatch <;> try cases hLatch
          split at hLatch <;> try cases hLatch
          cases hRotF
      | some pTop =>
        obtain ⟨sEndTop, eofOffTop⟩ := pTop
        simp only [htopEq] at hLatch htop
        cases i5 <;> simp only at hLatch <;> try cases hLatch
        split at hLatch <;> try cases hLatch
        obtain ⟨hhdr, hstLt, a0, b0, eofPc, hstEq, heofLe, heofEq, hm⟩ := htop
        exact ⟨eofOff, a0, b0, eofPc, rfl, rfl, hhdr, hstLt, hstEq, heofLe, heofEq, hm⟩
    -- Shared helper for executing from `hdrOff` (4-op check + body + latch)
    have hFromHdr : ∀ s : AVM.State,
        s.pc = fn.entry.toNat + hdrOff →
        s.frame.length = fn.numSlots.toNat →
        match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
        | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
        | some c =>
          let d := c - 48
          if d < 10 then
            let val' := AVM.frameGet s.frame sVal * 10 + d
            if val' < lim then
              let p' := AVM.frameGet s.frame sP + 1
              let isEofNext := isRotated && (p' == AVM.frameGet s.frame sEnd)
              ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
                s1.pc = fn.entry.toNat + (if isEofNext then eofOff else st) ∧
                s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
                s1.frame.length = fn.numSlots.toNat ∧
                AVM.frameGet s1.frame sP = p' ∧
                AVM.frameGet s1.frame sEnd = AVM.frameGet s.frame sEnd ∧
                AVM.frameGet s1.frame sVal = val' ∧
                ((liveIn.getD eofOff #[]).getD sC.toNat false = true →
                  AVM.frameGet s1.frame sC = c) ∧
                ((liveIn.getD eofOff #[]).getD sD.toNat false = true →
                  AVM.frameGet s1.frame sD = d) ∧
                (∀ u, u < fn.numSlots.toNat →
                  u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
                  ((liveIn.getD (hdrOff + 4) #[]).getD u false = true ∨
                   (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD u false = true ∨
                   (liveIn.getD eofOff #[]).getD u false = true) →
                  s1.frame.getD u 0 = s.frame.getD u 0)
            else
              ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
                s1.pc = fn.entry.toNat + (ovfPc.toNat - fn.entry.toNat) ∧
                s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
                s1.frame.length = fn.numSlots.toNat ∧
                AVM.frameGet s1.frame sP = AVM.frameGet s.frame sP ∧
                AVM.frameGet s1.frame sVal = val' ∧
                ((liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD sC.toNat false = true →
                  AVM.frameGet s1.frame sC = c) ∧
                ((liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD sD.toNat false = true →
                  AVM.frameGet s1.frame sD = d) ∧
                (∀ u, u < fn.numSlots.toNat →
                  u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
                  (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD u false = true →
                  s1.frame.getD u 0 = s.frame.getD u 0)
          else
            ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
              s1.pc = fn.entry.toNat + (hdrOff + 4) ∧
              s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
              s1.frame.length = fn.numSlots.toNat ∧
              AVM.frameGet s1.frame sP = AVM.frameGet s.frame sP ∧
              AVM.frameGet s1.frame sVal = AVM.frameGet s.frame sVal ∧
              AVM.frameGet s1.frame sC = c ∧
              AVM.frameGet s1.frame sD = d ∧
              (∀ u, u < fn.numSlots.toNat →
                u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
                (liveIn.getD (hdrOff + 4) #[]).getD u false = true →
                s1.frame.getD u 0 = s.frame.getD u 0) := by
      intro s hpc hlen
      cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
      | none =>
        refine ⟨0, fun r => ?_⟩
        rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]
        have htrap : AVM.step P s = .trap := by
          unfold AVM.step; rw [hpc, hcode hdrOff (by omega), h0]
          dsimp only [Instr.sem, AVM.dstep]; rw [hld]
        rw [htrap]
      | some c =>
        let d := c - 48
        let v1 := evalCmp 2 sh1 d 10
        let f1 := AVM.frameSet s.frame sC c
        let f2 := AVM.frameSet f1 sD d
        let f3 := AVM.frameSet f2 t1 v1
        let s3 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }
        obtain ⟨hrun3, hlen3, hf3t1, hf3C, hf3D, hpres3⟩ :=
          step_dec_hdr3 hcode (by omega) h0 h1 h2 hpc hlen hCLt hDLt ht1Lt hCD ht1C ht1D hld
        have hf3P : AVM.frameGet f3 sP = AVM.frameGet s.frame sP :=
          hpres3 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne hPD)
            (slot_toNat_ne_of_ne ht1P)
        have hf3End : AVM.frameGet f3 sEnd = AVM.frameGet s.frame sEnd :=
          hpres3 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne hEndD)
            (slot_toNat_ne_of_ne ht1End)
        have hf3Val : AVM.frameGet f3 sVal = AVM.frameGet s.frame sVal :=
          hpres3 _ (slot_toNat_ne_of_ne hValC) (slot_toNat_ne_of_ne hValD)
            (slot_toNat_ne_of_ne ht1Val)
        dsimp only
        by_cases hdig : c - 48 < 10
        · simp only [hdig, ↓reduceIte]
          have hv1nz : (v1 != 0) = true := by unfold v1 evalCmp evalCmpBool; simp [d, hdig]
          let bt := bodyPc.toNat - fn.entry.toNat
          let val' := AVM.frameGet s.frame sVal * 10 + d
          let v2 := evalCmp 2 sh2 val' lim
          let fB1 := AVM.frameSet f3 sVal (AVM.frameGet s.frame sVal * 10)
          let fB2 := AVM.frameSet fB1 sVal val'
          let fB3 := AVM.frameSet fB2 t2 v2
          let sB3 : AVM.State := { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }
          obtain ⟨hrunB4, (hlenB3 : fB3.length = fn.numSlots.toNat),
              (hfB3t2 : AVM.frameGet fB3 t2 = v2),
              (hfB3Val : AVM.frameGet fB3 sVal = val'), hpresB4⟩ :=
            step_dec_body4 hcode hhdr4 hBodyLe hBt5 h3 hb0 hb1 hb2 hAddArgs hlen3
              hValLt ht2Lt hValD ht2Val hf3t1 hv1nz hf3Val hf3D (s := s)
          have hrunB3 : ∀ r, AVM.run P (7 + r) s = AVM.run P r sB3 := fun r => by
            rw [show 7 + r = 3 + (4 + r) by omega, hrun3, hrunB4]
          have hfB3P : AVM.frameGet fB3 sP = AVM.frameGet s.frame sP :=
            (hpresB4 _ (slot_toNat_ne_of_ne hPVal) (slot_toNat_ne_of_ne ht2P.symm)).trans hf3P
          have hfB3End : AVM.frameGet fB3 sEnd = AVM.frameGet s.frame sEnd :=
            (hpresB4 _ (slot_toNat_ne_of_ne hEndVal) (slot_toNat_ne_of_ne ht2End.symm)).trans hf3End
          have hpresB3 : ∀ u, u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
              u ≠ t1.toNat → u ≠ t2.toNat → fB3.getD u 0 = s.frame.getD u 0 :=
            fun u huV huC huD hu1 hu2 => (hpresB4 u huV hu2).trans (hpres3 u huC huD hu1)
          by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
          · simp only [hovf, ↓reduceIte]
            have hv2ne0 : (v2 == 0) = false := by
              unfold v2 evalCmp evalCmpBool; simp [val', d, hovf]
            let sB4 : AVM.State := { s with pc := fn.entry.toNat + (bt + 4), frame := fB3 }
            have hsb3 : AVM.step P sB3 = .next sB4 := by
              unfold AVM.step; dsimp only [sB3]; rw [hcode (bt + 3) (by omega), hb3]
              dsimp only [Instr.sem, AVM.dstep]; simp only [hfB3t2, hv2ne0]
              simp [sB4, show fn.entry.toNat + (bt + 3) + 1 = fn.entry.toNat + (bt + 4) by omega]
            let p' := AVM.frameGet s.frame sP + 1
            let fB5 := AVM.frameSet fB3 sP p'
            let sB5 : AVM.State := { s with pc := fn.entry.toNat + (bt + 5), frame := fB5 }
            have hsb4 : AVM.step P sB4 = .next sB5 := by
              unfold AVM.step; dsimp only [sB4]; rw [hcode (bt + 4) (by omega), hb4]
              dsimp only [Instr.sem, AVM.dstep]; rw [hfB3P, u64_and_allOnes_eq]
              simp [p', fB5, sB5,
                show fn.entry.toNat + (bt + 4) + 1 = fn.entry.toNat + (bt + 5) by omega]
            have hrunB5 : ∀ r, AVM.run P (9 + r) s = AVM.run P r sB5 := fun r => by
              rw [show 9 + r = 7 + (1 + (1 + r)) by omega, hrunB3, Nat.add_comm 1 (1 + r)]
              dsimp only [AVM.run]; rw [hsb3, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb4]
            have hlenB5 : fB5.length = fn.numSlots.toNat := by simp [fB5, AVM.frameSet, hlenB3]
            have hfB5P : AVM.frameGet fB5 sP = p' :=
              frameGet_frameSet_self _ (by rw [hlenB3]; exact hPLt)
            have hfB5End : AVM.frameGet fB5 sEnd = AVM.frameGet s.frame sEnd :=
              (frameGet_set_ne _ hPEnd.symm _).trans hfB3End
            have hfB5Val : AVM.frameGet fB5 sVal = val' :=
              (frameGet_set_ne _ hPVal.symm _).trans hfB3Val
            have hfB5C : (liveIn.getD eofOff #[]).getD sC.toNat false = true →
                AVM.frameGet fB5 sC = c := fun hCLive => by
              have hneT2 : sC ≠ t2 := fun heq => by subst heq; rw [ht2Eof] at hCLive; cases hCLive
              rw [frameGet_set_ne _ hPC.symm, frameGet_set_ne _ hneT2,
                frameGet_set_ne _ hValC.symm, frameGet_set_ne _ hValC.symm, hf3C]
            have hfB5D : (liveIn.getD eofOff #[]).getD sD.toNat false = true →
                AVM.frameGet fB5 sD = d := fun hDLive => by
              have hneT2 : sD ≠ t2 := fun heq => by subst heq; rw [ht2Eof] at hDLive; cases hDLive
              rw [frameGet_set_ne _ hPD.symm, frameGet_set_ne _ hneT2,
                frameGet_set_ne _ hValD.symm, frameGet_set_ne _ hValD.symm, hf3D]
            have hpresB5 : ∀ u, u < fn.numSlots.toNat →
                u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
                ((liveIn.getD (hdrOff + 4) #[]).getD u false = true ∨
                 (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD u false = true ∨
                 (liveIn.getD eofOff #[]).getD u false = true) →
                fB5.getD u 0 = s.frame.getD u 0 := fun u _ huP huV huC huD huLive => by
              have hu1 : u ≠ t1.toNat := fun heq => by
                subst heq; rcases huLive with hl | hl | hl
                · rw [ht1Nd] at hl; cases hl
                · rw [ht1Ovf] at hl; cases hl
                · rw [ht1Eof] at hl; cases hl
              have hu2 : u ≠ t2.toNat := fun heq => by
                subst heq; rcases huLive with hl | hl | hl
                · rcases ht2Nd with (rfl | rfl) | hd
                  · exact huC rfl
                  · exact huD rfl
                  · rw [hd] at hl; cases hl
                · rw [ht2Ovf] at hl; cases hl
                · rw [ht2Eof] at hl; cases hl
              rw [frameSet_getD_ne _ _ _ huP]
              exact hpresB3 u huV huC huD hu1 hu2
            -- Dispatch on the 3 latch variants
            cases htopEq : topEof? with
            | some pTop =>
              obtain ⟨sEndTop, eofOffTop⟩ := pTop
              simp only [htopEq] at hLatch
              cases i5 <;> simp only at hLatch <;> try cases hLatch
              rename_i backPc
              split at hLatch <;> try cases hLatch
              rename_i hBackEq
              simp only [beq_iff_eq] at hBackEq
              let sEndLoop : AVM.State := { s with pc := fn.entry.toNat + st, frame := fB5 }
              have hsb5 : AVM.step P sB5 = .next sEndLoop := by
                unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hBt5, hb5]
                dsimp only [Instr.sem, AVM.dstep]; simp [hBackEq, sEndLoop]
              refine ⟨10, sEndLoop, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenB5,
                hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
              rw [show 10 + r = 9 + (1 + r) by omega, hrunB5, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hsb5]
            | none =>
              simp only [htopEq] at hLatch
              cases i5 <;> simp only at hLatch <;> try cases hLatch
              · rename_i a5 b5 eofPc
                split at hLatch <;> try cases hLatch
                rename_i hEofCond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hEofCond
                split at hLatch <;> try cases hLatch
                rename_i sEndM backPc hmEnd5 hbt6
                split at hLatch <;> try cases hLatch
                rename_i hBackEq
                simp only [beq_iff_eq] at hBackEq
                have hjeq5 : (AVM.frameGet fB5 a5 == AVM.frameGet fB5 b5) =
                    (p' == AVM.frameGet s.frame sEnd) := by
                  rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                  · rw [hfB5P, hfB5End]
                  · rw [hfB5P, hfB5End, u64_beq_comm]
                by_cases heof : (p' == AVM.frameGet s.frame sEnd) = true
                · let sOut : AVM.State :=
                    { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat), frame := fB5 }
                  have hsb5 : AVM.step P sB5 = .next sOut := by
                    unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hBt5, hb5]
                    dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq5, heof]
                    simp [sOut, Nat.add_sub_of_le hEofCond.1]
                  refine ⟨10, sOut, by omega, fun r => ?_, by simp [sOut, p', heof], rfl, rfl, rfl,
                    hlenB5, hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
                  rw [show 10 + r = 9 + (1 + r) by omega, hrunB5, Nat.add_comm 1 r]
                  dsimp only [AVM.run]; rw [hsb5]
                · have heofF : (p' == AVM.frameGet s.frame sEnd) = false :=
                    Bool.eq_false_iff.mpr heof
                  let sB6 : AVM.State := { s with pc := fn.entry.toNat + (bt + 6), frame := fB5 }
                  have hsb5 : AVM.step P sB5 = .next sB6 := by
                    unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hBt5, hb5]
                    dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq5, heofF]
                    simp [sB6,
                      show fn.entry.toNat + (bt + 5) + 1 = fn.entry.toNat + (bt + 6) by omega]
                  let sOut : AVM.State := { s with pc := fn.entry.toNat + st, frame := fB5 }
                  have hsb6 : AVM.step P sB6 = .next sOut := by
                    unfold AVM.step; dsimp only [sB6]; rw [hcode (bt + 6) hEofCond.2, hbt6]
                    dsimp only [Instr.sem, AVM.dstep]; simp [hBackEq, sOut]
                  refine ⟨11, sOut, by omega, fun r => ?_, by simp [sOut, p', heofF], rfl, rfl, rfl,
                    hlenB5, hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
                  rw [show 11 + r = 9 + (1 + (1 + r)) by omega, hrunB5, Nat.add_comm 1 (1 + r)]
                  dsimp only [AVM.run]; rw [hsb5, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb6]
              · rename_i a5 b5 backPc
                split at hLatch <;> try cases hLatch
                rename_i hBackCond
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBackCond
                split at hLatch <;> try cases hLatch
                rename_i sEndM hmEnd5
                have hjne5 : (AVM.frameGet fB5 a5 != AVM.frameGet fB5 b5) =
                    !(p' == AVM.frameGet s.frame sEnd) := by
                  rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                  · rw [hfB5P, hfB5End]; rfl
                  · rw [hfB5P, hfB5End, u64_bne_comm]; rfl
                let sOut : AVM.State :=
                  { s with
                    pc := fn.entry.toNat +
                      (if (p' == AVM.frameGet s.frame sEnd) then bt + 6 else st)
                    frame := fB5 }
                have hsb5 : AVM.step P sB5 = .next sOut := by
                  unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hBt5, hb5]
                  dsimp only [Instr.sem, AVM.dstep]; simp only [hjne5]
                  by_cases heof : (p' == AVM.frameGet s.frame sEnd) = true
                  · simp [heof, sOut,
                      show fn.entry.toNat + (bt + 5) + 1 = fn.entry.toNat + (bt + 6) by omega]
                  · have heofF : (p' == AVM.frameGet s.frame sEnd) = false :=
                      Bool.eq_false_iff.mpr heof
                    simp [heofF, hBackCond.1, sOut]
                refine ⟨10, sOut, by omega, fun r => ?_, by simp [sOut, p', bt], rfl, rfl, rfl,
                  hlenB5, hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
                rw [show 10 + r = 9 + (1 + r) by omega, hrunB5, Nat.add_comm 1 r]
                dsimp only [AVM.run]; rw [hsb5]
          · simp only [hovf, ↓reduceIte]
            have hv2eq0 : (v2 == 0) = true := by unfold v2 evalCmp evalCmpBool; simp [val', d, hovf]
            let sOvf : AVM.State :=
              { s with pc := fn.entry.toNat + (ovfPc.toNat - fn.entry.toNat), frame := fB3 }
            have hsb3 : AVM.step P sB3 = .next sOvf := by
              unfold AVM.step; dsimp only [sB3]; rw [hcode (bt + 3) (by omega), hb3]
              dsimp only [Instr.sem, AVM.dstep]; simp only [hfB3t2, hv2eq0]
              simp [sOvf, Nat.add_sub_of_le hOvfLe]
            refine ⟨8, sOvf, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenB3,
              hfB3P, hfB3Val, ?_, ?_, ?_⟩
            · rw [show 8 + r = 7 + (1 + r) by omega, hrunB3, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hsb3]
            · intro hCLive
              have hneT2 : sC ≠ t2 := fun heq => by subst heq; rw [ht2Ovf] at hCLive; cases hCLive
              rw [frameGet_set_ne _ hneT2, frameGet_set_ne _ hValC.symm,
                frameGet_set_ne _ hValC.symm, hf3C]
            · intro hDLive
              have hneT2 : sD ≠ t2 := fun heq => by subst heq; rw [ht2Ovf] at hDLive; cases hDLive
              rw [frameGet_set_ne _ hneT2, frameGet_set_ne _ hValD.symm,
                frameGet_set_ne _ hValD.symm, hf3D]
            · intro u _ _ huV huC huD huLive
              have hu1 : u ≠ t1.toNat := fun heq => by rw [heq, ht1Ovf] at huLive; cases huLive
              have hu2 : u ≠ t2.toNat := fun heq => by rw [heq, ht2Ovf] at huLive; cases huLive
              exact hpresB3 u huV huC huD hu1 hu2
        · simp only [hdig, ↓reduceIte]
          have hv1z : (v1 != 0) = false := by unfold v1 evalCmp evalCmpBool; simp [d, hdig]
          let sNd : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 4), frame := f3 }
          have hs3 : AVM.step P s3 = .next sNd := by
            unfold AVM.step; dsimp only [s3]; rw [hcode (hdrOff + 3) (by omega), h3]
            dsimp only [Instr.sem, AVM.dstep]; rw [hf3t1, hv1z]
            simp [sNd,
              show fn.entry.toNat + (hdrOff + 3) + 1 = fn.entry.toNat + (hdrOff + 4) by omega]
          refine ⟨4, sNd, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
            by simp [sNd, f3, f2, f1, AVM.frameSet, hlen], hf3P, hf3Val, hf3C, hf3D, ?_⟩
          · rw [show 4 + r = 3 + (1 + r) by omega, hrun3, Nat.add_comm 1 r]
            dsimp only [AVM.run]; rw [hs3]
          · intro u _ _ _ huC huD huLive
            have hu1 : u ≠ t1.toNat := fun heq => by rw [heq, ht1Nd] at huLive; cases huLive
            exact hpres3 u huC huD hu1
    -- Assemble `ScanU8DecIterContract` from `hRotSpec` and `hFromHdr`
    refine ⟨hPLt, hValLt, hCLt, hDLt, hPVal, hPC, hPD, hValC, hValD, hCD,
      hNdSz, hOvfSz, hEofSz, ?_, ?_⟩
    · intro hRotF s hpc hlen heq
      obtain ⟨eofOffTop, a0, b0, eofPc, _, rfl, _, hstLt, hstEq, heofLe, rfl, hm⟩ := hRotSpec hRotF
      have hjeq : (AVM.frameGet s.frame a0 == AVM.frameGet s.frame b0) =
          (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) := by
        rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rfl
        · exact u64_beq_comm _ _
      let sEof : AVM.State := { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat) }
      refine ⟨1, sEof, by omega, fun r => ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
      have hs0 : AVM.step P s = .next sEof := by
        unfold AVM.step; rw [hpc, hcode st hstLt, hstEq]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq, heq]
        simp [sEof, Nat.add_sub_of_le heofLe]
      rw [hs0]
    · intro s hpc hlen hne
      cases hRot : isRotated with
      | true =>
        have hhdrEq : hdrOff = st := by
          cases htopEq : topEof? with
          | none => simpa [htopEq] using htop
          | some pTop =>
            simp only [htopEq] at hLatch
            cases i5 <;> simp only at hLatch <;> try cases hLatch
            split at hLatch <;> try cases hLatch
            cases hRot
        simpa [hRot, hhdrEq] using hFromHdr s (hhdrEq.symm ▸ hpc) hlen
      | false =>
        obtain ⟨eofOffTop, a0, b0, eofPc, _, rfl, hhdrEq, hstLt, hstEq, _, _, hm⟩ := hRotSpec hRot
        have hjeq : (AVM.frameGet s.frame a0 == AVM.frameGet s.frame b0) =
            (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) := by
          rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rfl
          · exact u64_beq_comm _ _
        let sHdr : AVM.State := { s with pc := fn.entry.toNat + hdrOff }
        have hs0 : AVM.step P s = .next sHdr := by
          unfold AVM.step; rw [hpc, hcode st hstLt, hstEq]
          dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq]
          have hneB : (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) = false :=
            beq_false_of_ne hne
          simp [hneB, sHdr, hhdrEq, hpc, Nat.add_assoc]
        have hMain := hFromHdr sHdr rfl hlen
        dsimp only [sHdr] at hMain
        cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
        | none =>
          simp only [hld] at hMain ⊢
          obtain ⟨kt, hkt⟩ := hMain
          refine ⟨1 + kt, fun r => ?_⟩
          rw [show 1 + kt + 1 + r = 1 + (kt + 1 + r) by omega, Nat.add_comm 1 (kt + 1 + r)]
          dsimp only [AVM.run]; rw [hs0]; exact hkt r
        | some c =>
          have prepend1 : ∀ {Q : AVM.State → Prop},
              (∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) sHdr = AVM.run P r s1) ∧ Q s1) →
              ∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) s = AVM.run P r s1) ∧ Q s1 := by
            rintro Q ⟨k1, s1, hk1Pos, hrun1, hq⟩
            refine ⟨1 + k1, s1, by omega, fun r => ?_, hq⟩
            rw [show 1 + k1 + r = 1 + (k1 + r) by omega, Nat.add_comm 1 (k1 + r)]
            dsimp only [AVM.run]; rw [hs0]; exact hrun1 r
          simp only [hld] at hMain ⊢
          by_cases hdig : c - 48 < 10
          · simp only [hdig, ↓reduceIte] at hMain ⊢
            by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
            · simp only [hovf, ↓reduceIte, hRot, Bool.false_and] at hMain ⊢
              exact prepend1 hMain
            · simp only [hovf, ↓reduceIte] at hMain ⊢; exact prepend1 hMain
          · simp only [hdig, ↓reduceIte] at hMain ⊢; exact prepend1 hMain

private theorem scanU8DecLoopMem64_congr_cd {pEnd lim : UInt64} {m : Mem 64}
    (n : Nat) (p val cA dA cB dB : UInt64) (hPos : 0 < n) (hlt : p < pEnd) :
    scanU8DecLoopMem64 pEnd lim m n p val cA dA =
      scanU8DecLoopMem64 pEnd lim m n p val cB dB := by
  cases n with
  | zero => omega
  | succ k =>
    have hne : (p == pEnd) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact UInt64.lt_irrefl p hlt
    unfold scanU8DecLoopMem64
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

private theorem scanU8Dec_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU8DecDesc} (hc : ScanU8DecIterContract P fn liveIn desc) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      (if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
       else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) →
      (AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat = n →
      (execScanU8DecAVM desc fn.entry.toNat s = none →
        ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execScanU8DecAVM desc fn.entry.toNat s = some sExec →
        ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          sExec.pc = fn.entry.toNat + exitOff ∧
          s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
          s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  intro n
  induction n with
  | zero =>
    intro s hpc hlen hbd hdiff
    have hRotF : desc.isRotated = false := by
      cases hr : desc.isRotated
      · rfl
      · simp only [hr, ↓reduceIte] at hbd
        have : (AVM.frameGet s.frame desc.sP).toNat < (AVM.frameGet s.frame desc.sEnd).toNat := hbd
        omega
    simp only [hRotF, Bool.false_eq_true, ↓reduceIte] at hbd
    have heq : AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
        (show (AVM.frameGet s.frame desc.sP).toNat = (AVM.frameGet s.frame desc.sEnd).toNat by
          have : (AVM.frameGet s.frame desc.sP).toNat ≤
              (AVM.frameGet s.frame desc.sEnd).toNat := hbd
          omega))
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hf1⟩ := hc.eofStep hRotF s hpc hlen heq
    unfold execScanU8DecAVM
    simp only [hdiff, scanU8DecLoopMem64, Option.some.injEq]
    refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
    subst hsEq
    refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
      by simp [AVM.frameSet, hlen], by rw [hf1, hlen], hc.eofLiveSz, fun u huLt _ => ?_⟩
    rw [hf1]
    by_cases huD : u = desc.sD.toNat
    · subst huD; exact frameSet_getD_eq (by simp [AVM.frameSet, hlen, hc.sDLt]) _
    · rw [frameSet_getD_ne _ _ _ huD]
      by_cases huC : u = desc.sC.toNat
      · subst huC; exact frameSet_getD_eq (by simp [AVM.frameSet, hlen, hc.sCLt]) _
      · rw [frameSet_getD_ne _ _ _ huC]
        by_cases huV : u = desc.sVal.toNat
        · subst huV; exact frameSet_getD_eq (by simp [AVM.frameSet, hlen, hc.sValLt]) _
        · rw [frameSet_getD_ne _ _ _ huV]
          by_cases huP : u = desc.sP.toNat
          · subst huP; exact frameSet_getD_eq (by rw [hlen]; exact hc.sPLt) _
          · exact frameSet_getD_ne _ _ _ huP
  | succ m ih =>
    intro s hpc hlen hbd hdiff
    have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
      cases hr : desc.isRotated <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hbd
      · exact hbd
      · exact UInt64.le_of_lt hbd
    have hlt : AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd := by
      show (AVM.frameGet s.frame desc.sP).toNat < (AVM.frameGet s.frame desc.sEnd).toNat
      have : (AVM.frameGet s.frame desc.sP).toNat ≤ (AVM.frameGet s.frame desc.sEnd).toNat := hle
      omega
    have hne : AVM.frameGet s.frame desc.sP ≠ AVM.frameGet s.frame desc.sEnd := by
      intro heq; rw [heq] at hlt; exact UInt64.lt_irrefl _ hlt
    have hneB : (AVM.frameGet s.frame desc.sP == AVM.frameGet s.frame desc.sEnd) = false :=
      beq_false_of_ne hne
    have h1 := hc.iter s hpc hlen hne
    unfold execScanU8DecAVM
    simp only [hdiff, scanU8DecLoopMem64, hneB, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none =>
      simp only [hld] at h1 ⊢
      exact ⟨fun _ => h1, fun _ h => by cases h⟩
    | some c =>
      simp only [hld] at h1 ⊢
      by_cases hdig : c - 48 < 10
      · simp only [hdig, ↓reduceIte] at h1 ⊢
        by_cases hovf : AVM.frameGet s.frame desc.sVal * 10 + (c - 48) < desc.lim
        · simp only [hovf, ↓reduceIte] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hEnd1, hVal1, hC1, hD1, hLive1⟩ := h1
          have hno : (AVM.frameGet s.frame desc.sP).toNat + 1 < 2 ^ 64 := by
            have := (AVM.frameGet s.frame desc.sEnd).toNat_lt
            have : (AVM.frameGet s.frame desc.sP).toNat <
              (AVM.frameGet s.frame desc.sEnd).toNat := hlt
            omega
          have hinc : (AVM.frameGet s.frame desc.sP + 1).toNat =
              (AVM.frameGet s.frame desc.sP).toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
          cases m with
          | zero =>
            have heqEnd : AVM.frameGet s.frame desc.sP + 1 = AVM.frameGet s.frame desc.sEnd :=
              UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
                (show (AVM.frameGet s.frame desc.sP + 1).toNat =
                  (AVM.frameGet s.frame desc.sEnd).toNat by
                  have : (AVM.frameGet s.frame desc.sP).toNat <
                    (AVM.frameGet s.frame desc.sEnd).toNat := hlt
                  omega))
            simp only [scanU8DecLoopMem64, Option.some.injEq]
            refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
            subst hsEq
            cases hRot : desc.isRotated with
            | true =>
              simp only [hRot, heqEnd, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hpc1
              refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
                by simp [AVM.frameSet, hlen], hlen1, hc.eofLiveSz, fun u huLt huLive => ?_⟩
              by_cases huD : u = desc.sD.toNat
              · rw [list_getD_eq_frameGet _ desc.sD huD, list_getD_eq_frameGet _ desc.sD huD,
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sDLt]),
                  hD1 (huD ▸ huLive)]
              · rw [frameSet_getD_ne _ _ _ huD]
                by_cases huC : u = desc.sC.toNat
                · rw [list_getD_eq_frameGet _ desc.sC huC, list_getD_eq_frameGet _ desc.sC huC,
                    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCLt]),
                    hC1 (huC ▸ huLive)]
                · rw [frameSet_getD_ne _ _ _ huC]
                  by_cases huV : u = desc.sVal.toNat
                  · rw [list_getD_eq_frameGet _ desc.sVal huV,
                      list_getD_eq_frameGet _ desc.sVal huV,
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
                  · rw [frameSet_getD_ne _ _ _ huV]
                    by_cases huP : u = desc.sP.toNat
                    · rw [list_getD_eq_frameGet _ desc.sP huP, list_getD_eq_frameGet _ desc.sP huP,
                        frameGet_frameSet_self _ (by rw [hlen]; exact hc.sPLt), hP1]
                    · rw [frameSet_getD_ne _ _ _ huP]
                      exact (hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive))).symm
            | false =>
              simp only [hRot, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc1
              obtain ⟨k2, s2, hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hf2⟩ :=
                hc.eofStep hRot s1 hpc1 hlen1 (by rw [hP1, hEnd1, heqEnd])
              refine ⟨k1 + k2, s2, desc.eofOff, by omega, fun r => ?_, rfl, hpc2,
                hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                by simp [AVM.frameSet, hlen], by rw [hf2, hlen1], hc.eofLiveSz,
                fun u huLt huLive => ?_⟩
              · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
              · rw [hf2]
                by_cases huD : u = desc.sD.toNat
                · rw [list_getD_eq_frameGet _ desc.sD huD, list_getD_eq_frameGet _ desc.sD huD,
                    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sDLt]),
                    hD1 (huD ▸ huLive)]
                · rw [frameSet_getD_ne _ _ _ huD]
                  by_cases huC : u = desc.sC.toNat
                  · rw [list_getD_eq_frameGet _ desc.sC huC, list_getD_eq_frameGet _ desc.sC huC,
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCLt]),
                      hC1 (huC ▸ huLive)]
                  · rw [frameSet_getD_ne _ _ _ huC]
                    by_cases huV : u = desc.sVal.toNat
                    · rw [list_getD_eq_frameGet _ desc.sVal huV,
                        list_getD_eq_frameGet _ desc.sVal huV,
                        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
                    · rw [frameSet_getD_ne _ _ _ huV]
                      by_cases huP : u = desc.sP.toNat
                      · rw [list_getD_eq_frameGet _ desc.sP huP,
                          list_getD_eq_frameGet _ desc.sP huP,
                          frameGet_frameSet_self _ (by rw [hlen]; exact hc.sPLt), hP1]
                      · rw [frameSet_getD_ne _ _ _ huP]
                        exact (hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive))).symm
          | succ m' =>
            have hlt1 : AVM.frameGet s.frame desc.sP + 1 < AVM.frameGet s.frame desc.sEnd := by
              show (AVM.frameGet s.frame desc.sP + 1).toNat < (AVM.frameGet s.frame desc.sEnd).toNat
              have : (AVM.frameGet s.frame desc.sP).toNat <
                (AVM.frameGet s.frame desc.sEnd).toNat := hlt
              omega
            have hne1B :
                (AVM.frameGet s.frame desc.sP + 1 == AVM.frameGet s.frame desc.sEnd) = false := by
              simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hlt1
              exact UInt64.lt_irrefl _ hlt1
            simp only [hne1B, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpc1
            have hbd1 :
                (if desc.isRotated then
                  AVM.frameGet s1.frame desc.sP < AVM.frameGet s1.frame desc.sEnd
                else AVM.frameGet s1.frame desc.sP ≤ AVM.frameGet s1.frame desc.sEnd) := by
              rw [hP1, hEnd1]
              cases desc.isRotated
              · exact UInt64.le_of_lt hlt1
              · exact hlt1
            have hdiff1 : (AVM.frameGet s1.frame desc.sEnd).toNat -
                (AVM.frameGet s1.frame desc.sP).toNat = m' + 1 := by
              rw [hEnd1, hP1, hinc]; omega
            obtain ⟨ihNone, ihSome⟩ := ih s1 hpc1 hlen1 hbd1 hdiff1
            have hloopEq :
                scanU8DecLoopMem64 (AVM.frameGet s.frame desc.sEnd) desc.lim s.mem (m' + 1)
                  (AVM.frameGet s.frame desc.sP + 1)
                  (AVM.frameGet s.frame desc.sVal * 10 + (c - 48)) c (c - 48) =
                scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem (m' + 1)
                  (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) := by
              rw [hEnd1, hmem1, hP1, hVal1]
              exact scanU8DecLoopMem64_congr_cd (m' + 1) _ _ _ _ _ _ (by omega) hlt1
            rw [hloopEq]
            constructor
            · intro hnone
              have hloopN : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                  (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) = none := by
                cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                    (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                    (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) <;>
                  simp_all
              have hnone1 : execScanU8DecAVM desc fn.entry.toNat s1 = none := by
                unfold execScanU8DecAVM; dsimp only; rw [hdiff1, hloopN]
              obtain ⟨k2, hk2⟩ := ihNone hnone1
              refine ⟨k1 + k2, fun r => ?_⟩
              rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
            · intro sExec hexec
              cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                  (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) with
              | none => rw [htl] at hexec; cases hexec
              | some p2 =>
                obtain ⟨ex, pF, valF, cF, dF⟩ := p2
                simp only [htl, Option.some.injEq] at hexec; subst hexec
                let nextOff := match ex with
                  | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff
                let sExec1 : AVM.State :=
                  { s1 with
                    pc := fn.entry.toNat + nextOff
                    frame := AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet s1.frame
                      desc.sP pF) desc.sVal valF) desc.sC cF) desc.sD dF }
                have hexec1 : execScanU8DecAVM desc fn.entry.toNat s1 = some sExec1 := by
                  unfold execScanU8DecAVM; dsimp only; rw [hdiff1, htl]; rfl
                obtain ⟨k2, s', exitOff, hk2Pos, hrun2, hpcE1, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
                  ihSome sExec1 hexec1
                have hexitEq : exitOff = nextOff := by dsimp only [sExec1] at hpcE1; omega
                subst hexitEq
                refine ⟨k1 + k2, s', nextOff, by omega, fun r => ?_, rfl, hpc2,
                  hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                  by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
                · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
                · have h2u := hag2.2.2.2 u huLt huLive
                  dsimp only [sExec1] at h2u
                  by_cases huD : u = desc.sD.toNat
                  · rw [← h2u, list_getD_eq_frameGet _ desc.sD huD,
                      list_getD_eq_frameGet _ desc.sD huD,
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sDLt]),
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sDLt])]
                  · rw [← h2u, frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huD]
                    by_cases huC : u = desc.sC.toNat
                    · rw [list_getD_eq_frameGet _ desc.sC huC, list_getD_eq_frameGet _ desc.sC huC,
                        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCLt]),
                        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sCLt])]
                    · rw [frameSet_getD_ne _ _ _ huC, frameSet_getD_ne _ _ _ huC]
                      by_cases huV : u = desc.sVal.toNat
                      · rw [list_getD_eq_frameGet _ desc.sVal huV,
                          list_getD_eq_frameGet _ desc.sVal huV,
                          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]),
                          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])]
                      · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huV]
                        by_cases huP : u = desc.sP.toNat
                        · rw [list_getD_eq_frameGet _ desc.sP huP,
                            list_getD_eq_frameGet _ desc.sP huP,
                            frameGet_frameSet_self _ (by rw [hlen]; exact hc.sPLt),
                            frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sPLt)]
                        · rw [frameSet_getD_ne _ _ _ huP, frameSet_getD_ne _ _ _ huP]
                          have hOr : (liveIn.getD desc.nonDigOff #[]).getD u false = true ∨
                              (liveIn.getD desc.ovfOff #[]).getD u false = true ∨
                              (liveIn.getD desc.eofOff #[]).getD u false = true := by
                            cases ex
                            · exact Or.inl huLive
                            · exact Or.inr (Or.inl huLive)
                            · exact Or.inr (Or.inr huLive)
                          exact (hLive1 u huLt huP huV huC huD hOr).symm
        · simp only [hovf, ↓reduceIte, Option.some.injEq] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hVal1, hC1, hD1, hLive1⟩ := h1
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
          subst hsEq
          refine ⟨k1, s1, desc.ovfOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
            by simp [AVM.frameSet, hlen], hlen1, hc.ovfLiveSz, fun u huLt huLive => ?_⟩
          by_cases huD : u = desc.sD.toNat
          · rw [list_getD_eq_frameGet _ desc.sD huD, list_getD_eq_frameGet _ desc.sD huD,
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sDLt]),
              hD1 (huD ▸ huLive)]
          · rw [frameSet_getD_ne _ _ _ huD]
            by_cases huC : u = desc.sC.toNat
            · rw [list_getD_eq_frameGet _ desc.sC huC, list_getD_eq_frameGet _ desc.sC huC,
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCLt]),
                hC1 (huC ▸ huLive)]
            · rw [frameSet_getD_ne _ _ _ huC]
              by_cases huV : u = desc.sVal.toNat
              · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
              · rw [frameSet_getD_ne _ _ _ huV]
                by_cases huP : u = desc.sP.toNat
                · rw [list_getD_eq_frameGet _ desc.sP huP, list_getD_eq_frameGet _ desc.sP huP,
                    frameGet_frameSet_self _ (by rw [hlen]; exact hc.sPLt), hP1]
                · rw [frameSet_getD_ne _ _ _ huP]
                  exact (hLive1 u huLt huP huV huC huD huLive).symm
      · simp only [hdig, ↓reduceIte, Option.some.injEq] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hVal1, hC1, hD1, hLive1⟩ := h1
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq
        refine ⟨k1, s1, desc.nonDigOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.nonDigLiveSz, fun u huLt huLive => ?_⟩
        by_cases huD : u = desc.sD.toNat
        · rw [list_getD_eq_frameGet _ desc.sD huD, list_getD_eq_frameGet _ desc.sD huD,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sDLt]), hD1]
        · rw [frameSet_getD_ne _ _ _ huD]
          by_cases huC : u = desc.sC.toNat
          · rw [list_getD_eq_frameGet _ desc.sC huC, list_getD_eq_frameGet _ desc.sC huC,
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCLt]), hC1]
          · rw [frameSet_getD_ne _ _ _ huC]
            by_cases huV : u = desc.sVal.toNat
            · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
            · rw [frameSet_getD_ne _ _ _ huV]
              by_cases huP : u = desc.sP.toNat
              · rw [list_getD_eq_frameGet _ desc.sP huP, list_getD_eq_frameGet _ desc.sP huP,
                  frameGet_frameSet_self _ (by rw [hlen]; exact hc.sPLt), hP1]
              · rw [frameSet_getD_ne _ _ _ huP]
                exact (hLive1 u huLt huP huV huC huD huLive).symm

/-- End-to-end bytecode soundness for `scanU8ParseDec` (`checkScanU8DecAt_sound`, `<= std3`). -/
public theorem checkScanU8DecAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8DecAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hbd : if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
           else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8DecAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8DecAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  unfold checkScanU8DecAt at hchk
  cases h1 : checkScanU8DecBody fn slice liveIn st st none with
  | some d =>
    simp only [h1, Option.some.injEq] at hchk; subst hchk
    exact scanU8Dec_contract_sound (checkScanU8DecBody_contract hcode rfl h1) _ s hpc hlen hbd rfl
  | none =>
    simp only [h1] at hchk
    split at hchk <;> try cases hchk
    rename_i a0 b0 eofPc sC0 sP0 hst0 hst1
    split at hchk <;> try cases hchk
    rename_i heLe
    split at hchk <;> try cases hchk
    rename_i sEnd0 hmEnd
    have hspEq : desc.sP = sP0 := by
      unfold checkScanU8DecBody at hchk
      dsimp only at hchk
      split at hchk <;> try cases hchk
      rw [hst1] at hchk
      split at hchk <;> try cases hchk
      rename_i sC' sP' _ _ _ _ _ _ _ heq0 _ _ _
      injection heq0 with heq0'
      injection heq0' with _ hsp' _
      split at hchk <;> try cases hchk
      split at hchk <;> try cases hchk
      split at hchk <;> try cases hchk
      split at hchk <;> try cases hchk
      split at hchk <;> try cases hchk
      split at hchk <;> try cases hchk
      exact hsp'.symm
    have hstLt : st < slice.size := by
      rcases Nat.lt_or_ge st slice.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at hst0; cases hst0
    have htop : st + 1 = st + 1 ∧ st < slice.size ∧
        ∃ a0 b0 eofPc', slice[st]? = some (.jeq a0 b0 eofPc') ∧
          fn.entry.toNat ≤ eofPc'.toNat ∧
          eofPc.toNat - fn.entry.toNat = eofPc'.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 desc.sP = some sEnd0 :=
      ⟨rfl, hstLt, a0, b0, eofPc, hst0, heLe, rfl, hspEq ▸ hmEnd⟩
    exact scanU8Dec_contract_sound (checkScanU8DecBody_contract hcode htop hchk) _ s hpc hlen
      hbd rfl


public theorem scanU8Dec_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8DecAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execScanU8DecAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU8DecBounds desc.isRotated (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ k s' exitOff, 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU8DecFrame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hbd : if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
      else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hbds
      cases hr : desc.isRotated <;>
        simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbds ⊢ <;>
        exact hbds.1
    · simp [checkScanU8DecBounds, hsz] at hbds
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU8DecAt_sound hwf hfn hslice hchk hpc hlen hbd).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU8DecFrame_refines_AVM href hexec hbds
  have hoffEq : nextOff = exitOff := by omega
  subst hoffEq
  obtain ⟨_, _, _, _, _, _, hsEq⟩ := scanU8ParseDec_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, by rw [hmem', hsEq],
    by rw [hstk', hsEq], by rw [hrc', hsEq], hag⟩

end LeanQbe.T.FastInterp
