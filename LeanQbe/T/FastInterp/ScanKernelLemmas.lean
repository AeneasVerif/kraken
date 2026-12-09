/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelRefLemmas
public import LeanQbe.T.FastInterp.ScanKernelDecLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.IndirectScanKernel

import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas

/-!
# Soundness & Refinement Proofs for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLemmas`)

Re-exports `ScanKernelRefLemmas` (concrete `ByteArray` ↔ `Mem 64` refinement,
`checkScanU64AndNzAt_sound`, `scanU64_concrete_equiv`) and `ScanKernelDecLemmas`
(`checkScanU8DecAt_sound`, `scanU8Dec_concrete_equiv`, `checkScanU8WsRotAt_sound`), and proves
`checkScanU8WsAt_sound`, `scanU8Ws_concrete_equiv`, `checkScanU32OrEqAt_sound`, and
`checkScanU32ShlEqAt_sound` (`<= std3`, `0` sorry, `0` warnings).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 4. Bytecode Soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`) -/

/-- End-to-end bytecode soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`, `<= std3`). -/
private structure ScanU8WsIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU8WsDesc) : Prop where
  sPLt : desc.sP.toNat < fn.numSlots.toNat
  sCLt : ∀ sc, desc.sC? = some sc → sc.toNat < fn.numSlots.toNat ∧ sc ≠ desc.sP
  sP1Lt : ∀ sp1, desc.sP1? = some sp1 → sp1.toNat < fn.numSlots.toNat ∧ sp1 ≠ desc.sP ∧
    ∀ sc, desc.sC? = some sc → sp1 ≠ sc
  eofLiveSz : (liveIn.getD desc.eofOff #[]).size = fn.numSlots.toNat
  nonWsLiveSz : (liveIn.getD desc.nonWsOff #[]).size = fn.numSlots.toNat
  eofStep : ∀ s : AVM.State,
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
      if isAsciiWs c then
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.headerOff ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP + 1 ∧
          AVM.frameGet s1.frame desc.sEnd = AVM.frameGet s.frame desc.sEnd ∧
          (∀ sc, desc.sC? = some sc → AVM.frameGet s1.frame sc = c) ∧
          (∀ sp1, desc.sP1? = some sp1 →
            AVM.frameGet s1.frame sp1 = AVM.frameGet s.frame desc.sP + 1) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sP.toNat →
            (∀ sc, desc.sC? = some sc → u ≠ sc.toNat) →
            (∀ sp1, desc.sP1? = some sp1 → u ≠ sp1.toNat) →
            ((liveIn.getD desc.eofOff #[]).getD u false = true ∨
             (liveIn.getD desc.nonWsOff #[]).getD u false = true) →
            s1.frame.getD u 0 = s.frame.getD u 0)
      else
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.nonWsOff ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP ∧
          (∀ sc, desc.sC? = some sc → AVM.frameGet s1.frame sc = c) ∧
          (∀ sp1, desc.sP1? = some sp1 →
            AVM.frameGet s1.frame sp1 = AVM.frameGet s.frame desc.sP + 1) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sP.toNat →
            (∀ sc, desc.sC? = some sc → u ≠ sc.toNat) →
            (∀ sp1, desc.sP1? = some sp1 → u ≠ sp1.toNat) →
            (liveIn.getD desc.nonWsOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0)

private theorem step_ws_pred {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sC t5 t6 t7 t8 a b : Slot} {sh1 sh2 : UInt8} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 3 < slice.size)
    (h0 : slice[st]? = some (.cmpI 0 t5 sC 32 sh1))
    (h1 : slice[st + 1]? = some (.subI t6 sC 9 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.cmpI 2 t7 t6 5 sh2))
    (h3 : slice[st + 3]? = some (.or t8 a b))
    (hor : (a = t5 ∧ b = t7) ∨ (a = t7 ∧ b = t5))
    (hlen : s.frame.length = ns) (ht5Lt : t5.toNat < ns) (ht6Lt : t6.toNat < ns)
    (ht7Lt : t7.toNat < ns) (ht8Lt : t8.toNat < ns)
    (ht5NeC : t5 ≠ sC) (ht6Ne5 : t6 ≠ t5) (ht7Ne5 : t7 ≠ t5)
    (hpc : s.pc = fn.entry.toNat + st) :
    ∃ f',
      (∀ r, AVM.run P (4 + r) s =
        AVM.run P r { s with pc := fn.entry.toNat + (st + 4), frame := f' }) ∧
      f'.length = ns ∧
      (AVM.frameGet f' t8 != 0) = isAsciiWs (AVM.frameGet s.frame sC) ∧
      ∀ u, u ≠ t5.toNat → u ≠ t6.toNat → u ≠ t7.toNat → u ≠ t8.toNat →
        f'.getD u 0 = s.frame.getD u 0 := by
  let c := AVM.frameGet s.frame sC
  let v5 := evalCmp 0 sh1 c 32
  let f1 := AVM.frameSet s.frame t5 v5
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode st (by omega), h0]
    dsimp only [Instr.sem, AVM.dstep]; simp [c, v5, f1, s1, hpc, Nat.add_assoc]
  let f2 := AVM.frameSet f1 t6 (c - 9)
  let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_set_ne _ ht5NeC.symm, u64_and_allOnes_eq,
      show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
  let v7 := evalCmp 2 sh2 (c - 9) 5
  let f3 := AVM.frameSet f2 t7 v7
  let s3 : AVM.State := { s2 with pc := fn.entry.toNat + (st + 3), frame := f3 }
  have hs2 : AVM.step P s2 = .next s3 := by
    unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht6Lt]),
      show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
  have hf35 : AVM.frameGet f3 t5 = v5 := by
    rw [frameGet_set_ne _ ht7Ne5.symm, frameGet_set_ne _ ht6Ne5.symm,
      frameGet_frameSet_self _ (by rw [hlen]; exact ht5Lt)]
  have hf37 : AVM.frameGet f3 t7 = v7 :=
    frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht7Lt])
  let v8 := AVM.frameGet f3 a ||| AVM.frameGet f3 b
  let f4 := AVM.frameSet f3 t8 v8
  let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f4 }
  have hs3 : AVM.step P s3 = .next s4 := by
    unfold AVM.step; dsimp only [s3, s2, s1]; rw [hcode (st + 3) hbd, h3]
    dsimp only [Instr.sem, AVM.dstep]
    rw [show fn.entry.toNat + (st + 3) + 1 = fn.entry.toNat + (st + 4) by omega]
  have hv8Eq : (v8 != 0) = isAsciiWs c := by
    dsimp only [v8]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf35, hf37]; exact (isAsciiWs_or_evalCmp sh1 sh2 c).1
    · rw [hf35, hf37]; exact (isAsciiWs_or_evalCmp sh1 sh2 c).2
  refine ⟨f4, fun r => ?_, by simp [f4, f3, f2, f1, AVM.frameSet, hlen], ?_, ?_⟩
  · rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega,
      Nat.add_comm 1 (1 + (1 + (1 + r)))]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs3]
  · rw [frameGet_frameSet_self _ (by simp [f3, f2, f1, AVM.frameSet, hlen, ht8Lt]), hv8Eq]
  · intro u hu5 hu6 hu7 hu8
    simp only [f4, f3, f2, f1]
    rw [frameSet_getD_ne _ _ _ hu8, frameSet_getD_ne _ _ _ hu7,
      frameSet_getD_ne _ _ _ hu6, frameSet_getD_ne _ _ _ hu5]

private theorem checkScanU8WsFormAAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU8WsFormAAt fn slice liveIn st = some desc) :
    ScanU8WsIterContract P fn liveIn desc := by
  unfold checkScanU8WsFormAAt at hchk
  dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 8 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 8 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst8 : st + 8 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i a0 b0 eofPc sC sP sP1 sP2 t5 sC3 sh1 t6 sC4 t7 t6' sh2 t8 a6 b6 t8' contPc
      h0 h1 h2 h3 h4 h5 h6 h7
    split at hchk <;> try cases hchk
    rename_i sEnd hmEnd
    split at hchk <;> try cases hchk
    rename_i heLe
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heLe
    split at hchk <;> try cases hchk
    rename_i hContBd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hContBd
    split at hchk <;> try cases hchk
    rename_i sPm sP1m backPc hCont0 hCont1
    split at hchk <;> try cases hchk
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn,
      Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨hBackPc, hEofSz⟩, hNonWsSz⟩
    rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨heqP2, heqC3⟩, heqC4⟩, heqT6'⟩, heqT8'⟩, heqPm⟩, heqP1m⟩, hOr⟩
    subst sP2; subst sC3; subst sC4; subst t6'; subst t8'; subst sPm; subst sP1m
    rcases hBds with ⟨⟨hPLt, hEndLt, hCLt, hP1Lt⟩, ht5Lt, ht6Lt, ht7Lt, ht8Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨hPEnd, hPC⟩, hPP1⟩, hEndC⟩, hEndP1⟩, hCP1⟩, ht65⟩, ht75⟩,
      ⟨ht5P, ht5End, ht5C, ht5P1⟩,
      ⟨ht6P, ht6End, ht6C, ht6P1⟩,
      ⟨ht7P, ht7End, ht7C, ht7P1⟩,
      ⟨ht8P, ht8End, ht8C, ht8P1⟩⟩
    rcases hDead with ⟨⟨ht5Eof, ht5Nw⟩, ⟨ht6Eof, ht6Nw⟩, ⟨ht7Eof, ht7Nw⟩, ⟨ht8Eof, ht8Nw⟩⟩
    have hjeqEval : ∀ f : List UInt64,
        (AVM.frameGet f a0 == AVM.frameGet f b0) = (AVM.frameGet f sP == AVM.frameGet f sEnd) := by
      intro f
      rcases matchCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rfl
      · exact u64_beq_comm _ _
    refine ⟨hPLt, fun sc h => by cases h; exact ⟨hCLt, hPC.symm⟩,
      fun sp1 h => by cases h; exact ⟨hP1Lt, hPP1.symm, fun sc h2 => by cases h2; exact hCP1.symm⟩,
      hEofSz, hNonWsSz, ?_, ?_⟩
    · intro s hpc hlen heq
      let sEof : AVM.State := { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat) }
      refine ⟨1, sEof, by omega, fun r => ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
      have hs0 : AVM.step P s = .next sEof := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeqEval, heq]
        simp [sEof, Nat.add_sub_of_le heLe.1]
      rw [hs0]
    · intro s hpc hlen hne
      let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
      have hs0 : AVM.step P s = .next s1 := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeqEval]
        have hneB : (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) = false :=
          beq_false_of_ne hne
        simp [hneB, s1, hpc, Nat.add_assoc]
      cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
      | none =>
        refine ⟨1, fun r => ?_⟩
        rw [show 1 + 1 + r = 1 + (1 + r) by omega, Nat.add_comm 1 (1 + r)]
        dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 r]; dsimp only [AVM.run]
        have htrap : AVM.step P s1 = .trap := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]; rw [hld]
        rw [htrap]
      | some c =>
        let f2 := AVM.frameSet s.frame sC c
        let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
        have hs1 : AVM.step P s1 = .next s2 := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]
          rw [hld, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
        let f3 := AVM.frameSet f2 sP1 (AVM.frameGet s.frame sP + 1)
        let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
        have hs2 : AVM.step P s2 = .next s3 := by
          unfold AVM.step; dsimp only [s2]; rw [hcode (st + 2) (by omega), h2]
          dsimp only [Instr.sem, AVM.dstep]
          rw [frameGet_set_ne _ hPC, u64_and_allOnes_eq,
            show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
        have hf3C : AVM.frameGet f3 sC = c := by
          rw [frameGet_set_ne _ hCP1, frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)]
        obtain ⟨f7, hrun7, hlen7, ht8Eq, hpres7⟩ :=
          step_ws_pred (st := st + 3) hcode (by omega) h3 h4 h5 h6 hOr
            (by simp [s3, f3, f2, AVM.frameSet, hlen]) ht5Lt ht6Lt ht7Lt ht8Lt ht5C.symm ht65 ht75
            rfl (s := s3)
        rw [show s3.frame = f3 from rfl, hf3C] at ht8Eq
        let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f7 }
        have hrunTo7 : ∀ r, AVM.run P (7 + r) s = AVM.run P r s7 := fun r => by
          rw [show 7 + r = 1 + (1 + (1 + (4 + r))) by omega, Nat.add_comm 1 (1 + (1 + (4 + r)))]
          dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (4 + r))]
          dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (4 + r)]
          dsimp only [AVM.run]; rw [hs2]
          simpa [s3, s7, show st + 3 + 4 = st + 7 by omega] using hrun7 r
        have hpres3 : ∀ u, u ≠ sC.toNat → u ≠ sP1.toNat → f3.getD u 0 = s.frame.getD u 0 :=
          fun u huC huP1 => by
            simp only [f3, f2]; rw [frameSet_getD_ne _ _ _ huP1, frameSet_getD_ne _ _ _ huC]
        have hf7P : AVM.frameGet f7 sP = AVM.frameGet s.frame sP :=
          (hpres7 _ (slot_toNat_ne_of_ne ht5P) (slot_toNat_ne_of_ne ht6P)
            (slot_toNat_ne_of_ne ht7P) (slot_toNat_ne_of_ne ht8P)).trans
            (hpres3 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne hPP1))
        have hf7End : AVM.frameGet f7 sEnd = AVM.frameGet s.frame sEnd :=
          (hpres7 _ (slot_toNat_ne_of_ne ht5End) (slot_toNat_ne_of_ne ht6End)
            (slot_toNat_ne_of_ne ht7End) (slot_toNat_ne_of_ne ht8End)).trans
            (hpres3 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne hEndP1))
        have hf7C : AVM.frameGet f7 sC = c :=
          (hpres7 _ (slot_toNat_ne_of_ne ht5C) (slot_toNat_ne_of_ne ht6C)
            (slot_toNat_ne_of_ne ht7C) (slot_toNat_ne_of_ne ht8C)).trans hf3C
        have hf7P1 : AVM.frameGet f7 sP1 = AVM.frameGet s.frame sP + 1 :=
          (hpres7 _ (slot_toNat_ne_of_ne ht5P1) (slot_toNat_ne_of_ne ht6P1)
            (slot_toNat_ne_of_ne ht7P1) (slot_toNat_ne_of_ne ht8P1)).trans
            (frameGet_frameSet_self _ (by simp [f2, AVM.frameSet, hlen, hP1Lt]))
        by_cases hws : isAsciiWs c = true
        · simp only [hws, ↓reduceIte]
          let contOff := contPc.toNat - fn.entry.toNat
          let s8 : AVM.State := { s with pc := fn.entry.toNat + contOff, frame := f7 }
          have hs7 : AVM.step P s7 = .next s8 := by
            unfold AVM.step; dsimp only [s7]; rw [hcode (st + 7) (by omega), h7]
            dsimp only [Instr.sem, AVM.dstep]; rw [ht8Eq, hws]
            simp [s8, contOff, Nat.add_sub_of_le heLe.2]
          let f9 := AVM.frameSet f7 sP (AVM.frameGet s.frame sP + 1)
          let s9 : AVM.State := { s with pc := fn.entry.toNat + (contOff + 1), frame := f9 }
          have hs8 : AVM.step P s8 = .next s9 := by
            unfold AVM.step; dsimp only [s8]; rw [hcode contOff (by omega), hCont0]
            dsimp only [Instr.sem, AVM.dstep]; rw [hf7P1]
            simp [f9, s9, Nat.add_assoc]
          let s10 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f9 }
          have hs9 : AVM.step P s9 = .next s10 := by
            unfold AVM.step; dsimp only [s9]; rw [hcode (contOff + 1) hContBd.1, hCont1]
            dsimp only [Instr.sem, AVM.dstep]; simp [hBackPc, s10]
          refine ⟨10, s10, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
            by simp [s10, f9, AVM.frameSet, hlen7],
            frameGet_frameSet_self _ (by rw [hlen7]; exact hPLt),
            (frameGet_set_ne _ hPEnd.symm _).trans hf7End,
            fun sc h => by cases h; exact (frameGet_set_ne _ hPC.symm _).trans hf7C,
            fun sp1 h => by cases h; exact (frameGet_set_ne _ hPP1.symm _).trans hf7P1, ?_⟩
          · rw [show 10 + r = 7 + (1 + (1 + (1 + r))) by omega, hrunTo7,
              Nat.add_comm 1 (1 + (1 + r))]
            dsimp only [AVM.run]; rw [hs7, Nat.add_comm 1 (1 + r)]
            dsimp only [AVM.run]; rw [hs8, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs9]
          · intro u _ huP huC huP1 huLive
            have neOfD : ∀ t : Slot,
                (liveIn.getD (eofPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false →
                (liveIn.getD (st + 8) #[]).getD t.toNat false = false → u ≠ t.toNat := by
              intro t h1t h2t heq
              rcases huLive with hl | hl <;> (rw [heq] at hl; simp_all)
            rw [frameSet_getD_ne _ _ _ huP]
            exact (hpres7 u (neOfD t5 ht5Eof ht5Nw) (neOfD t6 ht6Eof ht6Nw)
              (neOfD t7 ht7Eof ht7Nw) (neOfD t8 ht8Eof ht8Nw)).trans
              (hpres3 u (huC sC rfl) (huP1 sP1 rfl))
        · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
          simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
          let s8 : AVM.State := { s with pc := fn.entry.toNat + (st + 8), frame := f7 }
          have hs7 : AVM.step P s7 = .next s8 := by
            unfold AVM.step; dsimp only [s7]; rw [hcode (st + 7) (by omega), h7]
            dsimp only [Instr.sem, AVM.dstep]; rw [ht8Eq, hwsF]
            simp [s8, show fn.entry.toNat + (st + 7) + 1 = fn.entry.toNat + (st + 8) by omega]
          refine ⟨8, s8, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlen7, hf7P,
            fun sc h => by cases h; exact hf7C,
            fun sp1 h => by cases h; exact hf7P1, ?_⟩
          · rw [show 8 + r = 7 + (1 + r) by omega, hrunTo7, Nat.add_comm 1 r]
            dsimp only [AVM.run]; rw [hs7]
          · intro u _ _ huC huP1 huLive
            have neOfD : ∀ t : Slot, (liveIn.getD (st + 8) #[]).getD t.toNat false = false →
                u ≠ t.toNat := fun t hd heq => by rw [heq, hd] at huLive; cases huLive
            exact (hpres7 u (neOfD t5 ht5Nw) (neOfD t6 ht6Nw)
              (neOfD t7 ht7Nw) (neOfD t8 ht8Nw)).trans (hpres3 u (huC sC rfl) (huP1 sP1 rfl))

private theorem checkScanU8WsFormBAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU8WsFormBAt fn slice liveIn st = some desc) :
    ScanU8WsIterContract P fn liveIn desc := by
  unfold checkScanU8WsFormBAt at hchk
  dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 7 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 7 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst7 : st + 7 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i a0 b0 eofPc sC sP t5 sC2 sh1 t6 sC3 t7 t6' sh2 t8 a5 b5 i6
      h0 h1 h2 h3 h4 h5 h6
    split at hchk <;> try cases hchk
    rename_i sEnd hmEnd
    split at hchk <;> try cases hchk
    rename_i heLe
    split at hchk <;> try cases hchk
    rename_i nonWsOff hNonWsDef
    split at hchk <;> try cases hchk
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨hEofLt, hNwLt⟩, hEofSz⟩, hNwSz⟩
    rcases hRegs with ⟨⟨⟨heqC2, heqC3⟩, heqT6'⟩, hOr⟩
    subst sC2; subst sC3; subst t6'
    rcases hBds with ⟨⟨hPLt, hEndLt⟩, hCLt, ht5Lt, ht6Lt, ht7Lt, ht8Lt⟩
    rcases hDisj with ⟨⟨⟨⟨hPEnd, ht5C⟩, ht65⟩, ht75⟩,
      ⟨hCP, hCEnd⟩, ⟨ht5P, ht5End⟩, ⟨ht6P, ht6End⟩, ⟨ht7P, ht7End⟩, ⟨ht8P, ht8End⟩⟩
    rcases hDead with ⟨⟨hCEof, hCNw⟩, ⟨ht5Eof, ht5Nw⟩, ⟨ht6Eof, ht6Nw⟩,
      ⟨ht7Eof, ht7Nw⟩, ⟨ht8Eof, ht8Nw⟩⟩
    have hjeqEval : ∀ f : List UInt64,
        (AVM.frameGet f a0 == AVM.frameGet f b0) = (AVM.frameGet f sP == AVM.frameGet f sEnd) := by
      intro f
      rcases matchCommArg?_spec hmEnd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rfl
      · exact u64_beq_comm _ _
    refine ⟨hPLt, (fun _ h => by cases h), (fun _ h => by cases h), hEofSz, hNwSz, ?_, ?_⟩
    · intro s hpc hlen heq
      let sEof : AVM.State := { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat) }
      refine ⟨1, sEof, by omega, fun r => ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
      have hs0 : AVM.step P s = .next sEof := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeqEval, heq]
        simp [sEof, Nat.add_sub_of_le heLe]
      rw [hs0]
    · intro s hpc hlen hne
      let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
      have hs0 : AVM.step P s = .next s1 := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeqEval]
        have hneB : (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) = false :=
          beq_false_of_ne hne
        simp [hneB, s1, hpc, Nat.add_assoc]
      cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
      | none =>
        refine ⟨1, fun r => ?_⟩
        rw [show 1 + 1 + r = 1 + (1 + r) by omega, Nat.add_comm 1 (1 + r)]
        dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 r]; dsimp only [AVM.run]
        have htrap : AVM.step P s1 = .trap := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]; rw [hld]
        rw [htrap]
      | some c =>
        let f2 := AVM.frameSet s.frame sC c
        let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
        have hs1 : AVM.step P s1 = .next s2 := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]
          rw [hld, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
        have hf2C : AVM.frameGet f2 sC = c := frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)
        obtain ⟨f6, hrun6, hlen6, ht8Eq, hpres6⟩ :=
          step_ws_pred (st := st + 2) hcode (by omega) h2 h3 h4 h5 hOr
            (by simp [s2, f2, AVM.frameSet, hlen]) ht5Lt ht6Lt ht7Lt ht8Lt ht5C ht65 ht75
            rfl (s := s2)
        rw [show s2.frame = f2 from rfl, hf2C] at ht8Eq
        let s6 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f6 }
        have hrunTo6 : ∀ r, AVM.run P (6 + r) s = AVM.run P r s6 := fun r => by
          rw [show 6 + r = 1 + (1 + (4 + r)) by omega, Nat.add_comm 1 (1 + (4 + r))]
          dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (4 + r)]
          dsimp only [AVM.run]; rw [hs1]
          simpa [s2, s6, show st + 2 + 4 = st + 6 by omega] using hrun6 r
        have hf6P : AVM.frameGet f6 sP = AVM.frameGet s.frame sP :=
          (hpres6 _ (slot_toNat_ne_of_ne ht5P.symm) (slot_toNat_ne_of_ne ht6P.symm)
            (slot_toNat_ne_of_ne ht7P.symm) (slot_toNat_ne_of_ne ht8P.symm)).trans
            (frameGet_set_ne _ hCP.symm _)
        have hf6End : AVM.frameGet f6 sEnd = AVM.frameGet s.frame sEnd :=
          (hpres6 _ (slot_toNat_ne_of_ne ht5End.symm) (slot_toNat_ne_of_ne ht6End.symm)
            (slot_toNat_ne_of_ne ht7End.symm) (slot_toNat_ne_of_ne ht8End.symm)).trans
            (frameGet_set_ne _ hCEnd.symm _)
        have hpres6All : ∀ u, u ≠ sC.toNat → u ≠ t5.toNat → u ≠ t6.toNat → u ≠ t7.toNat →
            u ≠ t8.toNat → f6.getD u 0 = s.frame.getD u 0 :=
          fun u huC hu5 hu6 hu7 hu8 => (hpres6 u hu5 hu6 hu7 hu8).trans (frameSet_getD_ne _ _ _ huC)
        split at hNonWsDef <;> try cases hNonWsDef
        · rename_i t8' backPc
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i hB1
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB1
          rcases hB1 with ⟨⟨ht8', hstPos⟩, hBackEq⟩
          subst t8'
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i sPa sPb hPrev
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i hPaPb
          simp only [Bool.and_eq_true, beq_iff_eq] at hPaPb
          rcases hPaPb with ⟨hPa, hPb⟩
          subst sPa; subst sPb
          by_cases hws : isAsciiWs c = true
          · simp only [hws, ↓reduceIte]
            let sPre : AVM.State := { s with pc := fn.entry.toNat + (st - 1), frame := f6 }
            have hs6 : AVM.step P s6 = .next sPre := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; rw [ht8Eq, hws]; simp [hBackEq, sPre]
            let f7 := AVM.frameSet f6 sP (AVM.frameGet s.frame sP + 1)
            let s7 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f7 }
            have hsPre : AVM.step P sPre = .next s7 := by
              unfold AVM.step; dsimp only [sPre]; rw [hcode (st - 1) (by omega), hPrev]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf6P, u64_and_allOnes_eq]
              simp [f7, s7, show fn.entry.toNat + (st - 1) + 1 = fn.entry.toNat + st by omega]
            refine ⟨8, s7, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [s7, f7, AVM.frameSet, hlen6],
              frameGet_frameSet_self _ (by rw [hlen6]; exact hPLt),
              (frameGet_set_ne _ hPEnd.symm _).trans hf6End,
              (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
            · rw [show 8 + r = 6 + (1 + (1 + r)) by omega, hrunTo6, Nat.add_comm 1 (1 + r)]
              dsimp only [AVM.run]; rw [hs6, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsPre]
            · intro u _ huP _ _ huLive
              have neOfD : ∀ t : Slot,
                  (liveIn.getD (eofPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false →
                  (liveIn.getD (st + 7) #[]).getD t.toNat false = false → u ≠ t.toNat := by
                intro t h1t h2t heq
                rcases huLive with hl | hl <;> (rw [heq] at hl; simp_all)
              rw [frameSet_getD_ne _ _ _ huP]
              exact hpres6All u (neOfD sC hCEof hCNw) (neOfD t5 ht5Eof ht5Nw)
                (neOfD t6 ht6Eof ht6Nw) (neOfD t7 ht7Eof ht7Nw) (neOfD t8 ht8Eof ht8Nw)
          · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
            simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
            let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f6 }
            have hs6 : AVM.step P s6 = .next s7 := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; rw [ht8Eq, hwsF]
              simp [s7, show fn.entry.toNat + (st + 6) + 1 = fn.entry.toNat + (st + 7) by omega]
            refine ⟨7, s7, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlen6, hf6P,
              (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
            · rw [show 7 + r = 6 + (1 + r) by omega, hrunTo6, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hs6]
            · intro u _ _ _ _ huLive
              have neOfD : ∀ t : Slot, (liveIn.getD (st + 7) #[]).getD t.toNat false = false →
                  u ≠ t.toNat := fun t hd heq => by rw [heq, hd] at huLive; cases huLive
              exact hpres6All u (neOfD sC hCNw) (neOfD t5 ht5Nw) (neOfD t6 ht6Nw)
                (neOfD t7 ht7Nw) (neOfD t8 ht8Nw)
        · rename_i t8' nonWsPc
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i hB2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB2
          rcases hB2 with ⟨⟨ht8', hNwLe⟩, hst8⟩
          subst t8'
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i sPa sPb backPc h7 h8
          split at hNonWsDef <;> try cases hNonWsDef
          rename_i hTail
          simp only [Bool.and_eq_true, beq_iff_eq] at hTail
          rcases hTail with ⟨⟨hPa, hPb⟩, hBackEq⟩
          subst sPa; subst sPb
          by_cases hws : isAsciiWs c = true
          · simp only [hws, ↓reduceIte]
            have hzeroF : (AVM.frameGet f6 t8 == 0) = false := by
              have hne0 : AVM.frameGet f6 t8 ≠ 0 := by
                have h := ht8Eq.trans hws; simpa [bne_iff_ne] using h
              exact beq_false_of_ne hne0
            let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f6 }
            have hs6 : AVM.step P s6 = .next s7 := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; simp only [hzeroF]
              simp [s7, show fn.entry.toNat + (st + 6) + 1 = fn.entry.toNat + (st + 7) by omega]
            let f8 := AVM.frameSet f6 sP (AVM.frameGet s.frame sP + 1)
            let s8 : AVM.State := { s with pc := fn.entry.toNat + (st + 8), frame := f8 }
            have hs7 : AVM.step P s7 = .next s8 := by
              unfold AVM.step; dsimp only [s7]; rw [hcode (st + 7) (by omega), h7]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf6P, u64_and_allOnes_eq]
              simp [f8, s8, show fn.entry.toNat + (st + 7) + 1 = fn.entry.toNat + (st + 8) by omega]
            let s9 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f8 }
            have hs8 : AVM.step P s8 = .next s9 := by
              unfold AVM.step; dsimp only [s8]; rw [hcode (st + 8) hst8, h8]
              dsimp only [Instr.sem, AVM.dstep]; simp [hBackEq, s9]
            refine ⟨9, s9, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [s9, f8, AVM.frameSet, hlen6],
              frameGet_frameSet_self _ (by rw [hlen6]; exact hPLt),
              (frameGet_set_ne _ hPEnd.symm _).trans hf6End,
              (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
            · rw [show 9 + r = 6 + (1 + (1 + (1 + r))) by omega, hrunTo6,
                Nat.add_comm 1 (1 + (1 + r))]
              dsimp only [AVM.run]; rw [hs6, Nat.add_comm 1 (1 + r)]
              dsimp only [AVM.run]; rw [hs7, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs8]
            · intro u _ huP _ _ huLive
              have neOfD : ∀ t : Slot,
                  (liveIn.getD (eofPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false →
                  (liveIn.getD (nonWsPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false →
                  u ≠ t.toNat := by
                intro t h1t h2t heq
                rcases huLive with hl | hl <;> (rw [heq] at hl; simp_all)
              rw [frameSet_getD_ne _ _ _ huP]
              exact hpres6All u (neOfD sC hCEof hCNw) (neOfD t5 ht5Eof ht5Nw)
                (neOfD t6 ht6Eof ht6Nw) (neOfD t7 ht7Eof ht7Nw) (neOfD t8 ht8Eof ht8Nw)
          · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
            simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
            have hzeroT : (AVM.frameGet f6 t8 == 0) = true := by
              have h := ht8Eq.trans hwsF; simpa [bne_eq_false_iff_eq] using h
            let s7 : AVM.State :=
              { s with pc := fn.entry.toNat + (nonWsPc.toNat - fn.entry.toNat), frame := f6 }
            have hs6 : AVM.step P s6 = .next s7 := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; simp only [hzeroT]
              simp [s7, Nat.add_sub_of_le hNwLe]
            refine ⟨7, s7, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlen6, hf6P,
              (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
            · rw [show 7 + r = 6 + (1 + r) by omega, hrunTo6, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hs6]
            · intro u _ _ _ _ huLive
              have neOfD : ∀ t : Slot,
                  (liveIn.getD (nonWsPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false →
                  u ≠ t.toNat := fun t hd heq => by rw [heq, hd] at huLive; cases huLive
              exact hpres6All u (neOfD sC hCNw) (neOfD t5 ht5Nw) (neOfD t6 ht6Nw)
                (neOfD t7 ht7Nw) (neOfD t8 ht8Nw)

private theorem frameSetOpt_length (f : List UInt64) (s? : Option Slot) (v : UInt64) :
    (frameSetOpt f s? v).length = f.length := by
  cases s? <;> simp [frameSetOpt, AVM.frameSet]

private theorem frameSetOpt_getD_ne (f : List UInt64) (s? : Option Slot) (v : UInt64) {u : Nat}
    (hne : ∀ sl, s? = some sl → u ≠ sl.toNat) :
    (frameSetOpt f s? v).getD u 0 = f.getD u 0 := by
  cases s? with
  | none => rfl
  | some sl => exact frameSet_getD_ne f sl v (hne sl rfl)

private theorem scanU8Ws_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU8WsDesc} (hc : ScanU8WsIterContract P fn liveIn desc) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd →
      (AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat = n →
      (execScanU8WsAVM desc fn.entry.toNat s = none →
        ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
        ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          sExec.pc = fn.entry.toNat + exitOff ∧
          s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
          s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  intro n
  induction n with
  | zero =>
    intro s hpc hlen hle hdiff
    have heq : AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
        (show (AVM.frameGet s.frame desc.sP).toNat = (AVM.frameGet s.frame desc.sEnd).toNat by
          have : (AVM.frameGet s.frame desc.sP).toNat ≤
              (AVM.frameGet s.frame desc.sEnd).toNat := hle
          omega))
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hf1⟩ := hc.eofStep s hpc hlen heq
    unfold execScanU8WsAVM
    simp only [hdiff, scanU8WsLoopMem64, ↓reduceIte, Option.some.injEq]
    refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
    subst hsEq
    refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
      by simp [frameSetOpt_length, AVM.frameSet, hlen], by rw [hf1, hlen], hc.eofLiveSz,
      fun u huLt _ => ?_⟩
    rw [hf1]
    by_cases huP1 : ∃ sp1, desc.sP1? = some sp1 ∧ u = sp1.toNat
    · rcases huP1 with ⟨sp1, hsp1, rfl⟩
      cases desc.sC? <;> simp only [frameSetOpt, hsp1] <;>
        exact frameSet_getD_eq (by simp [AVM.frameSet, hlen, (hc.sP1Lt sp1 hsp1).1]) _
    · rw [frameSetOpt_getD_ne _ _ _ (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩)]
      by_cases huC : ∃ sc, desc.sC? = some sc ∧ u = sc.toNat
      · rcases huC with ⟨sc, hsc, rfl⟩
        simp only [frameSetOpt, hsc]
        exact frameSet_getD_eq (by simp [AVM.frameSet, hlen, (hc.sCLt sc hsc).1]) _
      · rw [frameSetOpt_getD_ne _ _ _ (fun sc h heq => huC ⟨sc, h, heq⟩)]
        by_cases huP : u = desc.sP.toNat
        · subst huP; exact frameSet_getD_eq (by rw [hlen]; exact hc.sPLt) _
        · exact frameSet_getD_ne _ _ _ huP
  | succ m ih =>
    intro s hpc hlen hle hdiff
    have hlt : AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd := by
      show (AVM.frameGet s.frame desc.sP).toNat < (AVM.frameGet s.frame desc.sEnd).toNat
      have : (AVM.frameGet s.frame desc.sP).toNat ≤ (AVM.frameGet s.frame desc.sEnd).toNat := hle
      omega
    have hne : AVM.frameGet s.frame desc.sP ≠ AVM.frameGet s.frame desc.sEnd := by
      intro heq; rw [heq] at hlt; exact UInt64.lt_irrefl _ hlt
    have hneB : (AVM.frameGet s.frame desc.sP == AVM.frameGet s.frame desc.sEnd) = false :=
      beq_false_of_ne hne
    have h1 := hc.iter s hpc hlen hne
    unfold execScanU8WsAVM
    simp only [hdiff, scanU8WsLoopMem64, hneB, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none =>
      simp only [hld] at h1 ⊢
      exact ⟨fun _ => h1, fun _ h => by cases h⟩
    | some c =>
      simp only [hld] at h1 ⊢
      by_cases hws : isAsciiWs c = true
      · simp only [hws, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hEnd1, hC1, hP11, hLive1⟩ := h1
        have hno : (AVM.frameGet s.frame desc.sP).toNat + 1 < 2 ^ 64 := by
          have := (AVM.frameGet s.frame desc.sEnd).toNat_lt
          have : (AVM.frameGet s.frame desc.sP).toNat <
            (AVM.frameGet s.frame desc.sEnd).toNat := hlt
          omega
        have hinc : (AVM.frameGet s.frame desc.sP + 1).toNat =
            (AVM.frameGet s.frame desc.sP).toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
        have hdiff1 : (AVM.frameGet s1.frame desc.sEnd).toNat -
            (AVM.frameGet s1.frame desc.sP).toNat = m := by
          rw [hEnd1, hP1, hinc]; omega
        have hle1 : AVM.frameGet s1.frame desc.sP ≤ AVM.frameGet s1.frame desc.sEnd := by
          show (AVM.frameGet s1.frame desc.sP).toNat ≤ (AVM.frameGet s1.frame desc.sEnd).toNat
          rw [hEnd1, hP1, hinc]
          have : (AVM.frameGet s.frame desc.sP).toNat <
            (AVM.frameGet s.frame desc.sEnd).toNat := hlt
          omega
        obtain ⟨ihNone, ihSome⟩ := ih s1 hpc1 hlen1 hle1 hdiff1
        have hloopRel : ∀ (k : Nat) (p cA p1A cB p1B : UInt64),
            (desc.sC?.isSome → cA = cB) → (desc.sP1?.isSome → p1A = p1B) →
            (scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem k p cA p1A = none ↔
             scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem k p cB p1B = none) ∧
            (∀ isEof pF cF p1F,
              scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem k p cA p1A =
                some (isEof, pF, cF, p1F) →
              ∃ cF' p1F',
                scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem k p cB p1B =
                  some (isEof, pF, cF', p1F') ∧
                (desc.sC?.isSome → cF = cF') ∧ (desc.sP1?.isSome → p1F = p1F')) := by
          intro k; induction k with
          | zero =>
            intro p cA p1A cB p1B hcE hpE
            refine ⟨by simp [scanU8WsLoopMem64], fun isEof pF cF p1F h => ?_⟩
            simp only [scanU8WsLoopMem64, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨cB, p1B, rfl, hcE, hpE⟩
          | succ k' ihk =>
            intro p cA p1A cB p1B hcE hpE
            unfold scanU8WsLoopMem64
            by_cases hpe : (p == AVM.frameGet s.frame desc.sEnd) = true
            · simp only [hpe, ↓reduceIte]
              refine ⟨by simp, fun isEof pF cF p1F h => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨cB, p1B, rfl, hcE, hpE⟩
            · have hpeF : (p == AVM.frameGet s.frame desc.sEnd) = false := Bool.eq_false_iff.mpr hpe
              simp only [hpeF, Bool.false_eq_true, ↓reduceIte]
              cases hld' : AVM.memLoad s.mem 1 false p 0xff with
              | none => simp
              | some c' =>
                simp only
                by_cases hws' : isAsciiWs c' = true
                · simp only [hws', ↓reduceIte]
                  exact ⟨trivial, fun isEof pF cF p1F h => ⟨cF, p1F, h, fun _ => rfl, fun _ => rfl⟩⟩
                · have hws'F : isAsciiWs c' = false := Bool.eq_false_iff.mpr hws'
                  simp only [hws'F, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨by simp, fun isEof pF cF p1F h => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨c', p + 1, rfl, fun _ => rfl, fun _ => rfl⟩
        have hRel := hloopRel m (AVM.frameGet s.frame desc.sP + 1) c
          (AVM.frameGet s.frame desc.sP + 1)
          (match desc.sC? with | some sc => AVM.frameGet s1.frame sc | none => 0)
          (match desc.sP1? with | some sp1 => AVM.frameGet s1.frame sp1 | none => 0)
          (by cases hsc : desc.sC? with
            | none => simp | some sc => intro _; exact (hC1 sc hsc).symm)
          (by cases hsp : desc.sP1? with
            | none => simp | some sp1 => intro _; exact (hP11 sp1 hsp).symm)
        constructor
        · intro hnone
          have hloopN : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
              (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) = none := by
            cases htl : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
                (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) <;>
              simp_all
          have hnone1 : execScanU8WsAVM desc fn.entry.toNat s1 = none := by
            unfold execScanU8WsAVM; dsimp only
            have hN' := hRel.1.mp hloopN
            cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
              simp only [hsc, hsp] at hN' ⊢ <;> rw [hdiff1, hEnd1, hmem1, hP1, hN']
          obtain ⟨k2, hk2⟩ := ihNone hnone1
          refine ⟨k1 + k2, fun r => ?_⟩
          rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
        · intro sExec hexec
          cases htl : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
              (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) with
          | none => rw [htl] at hexec; cases hexec
          | some p2 =>
            obtain ⟨isEof, pF, cF, p1F⟩ := p2
            simp only [htl, Option.some.injEq] at hexec; subst hexec
            obtain ⟨cF', p1F', htl1, hcFEq, hp1FEq⟩ := hRel.2 isEof pF cF p1F htl
            let sExec1 : AVM.State :=
              { s1 with
                pc := fn.entry.toNat + (if isEof then desc.eofOff else desc.nonWsOff)
                frame := frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                  desc.sP1? p1F' }
            have hexec1 : execScanU8WsAVM desc fn.entry.toNat s1 = some sExec1 := by
              unfold execScanU8WsAVM; dsimp only
              cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
                simp only [hsc, hsp] at htl1 ⊢ <;> rw [hdiff1, hEnd1, hmem1, hP1, htl1] <;>
                simp [sExec1, frameSetOpt, hsc, hsp, hmem1]
            obtain ⟨k2, s', exitOff, hk2Pos, hrun2, hpcE1, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
              ihSome sExec1 hexec1
            have hexitEq : exitOff = if isEof then desc.eofOff else desc.nonWsOff := by
              dsimp only [sExec1] at hpcE1; omega
            subst hexitEq
            refine ⟨k1 + k2, s', if isEof then desc.eofOff else desc.nonWsOff,
              by omega, fun r => ?_, rfl, hpc2, hmem2.trans hmem1,
              hstk2.trans hstk1, hrc2.trans hrc1,
              by simp [frameSetOpt_length, AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1,
              fun u huLt huLive => ?_⟩
            · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
            · have h2u := hag2.2.2.2 u huLt huLive
              dsimp only [sExec1] at h2u
              by_cases huP1 : ∃ sp1, desc.sP1? = some sp1 ∧ u = sp1.toNat
              · rcases huP1 with ⟨sp1, hsp1, rfl⟩
                rw [← h2u]
                rw [show frameSetOpt (frameSetOpt (AVM.frameSet s.frame desc.sP pF) desc.sC? cF)
                    desc.sP1? p1F =
                      AVM.frameSet (frameSetOpt (AVM.frameSet s.frame desc.sP pF) desc.sC? cF)
                    sp1 p1F by simp [frameSetOpt, hsp1],
                  show frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                    desc.sP1? p1F' =
                      AVM.frameSet (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                    sp1 p1F' by simp [frameSetOpt, hsp1]]
                rw [frameSet_getD_eq
                      (by simp [frameSetOpt_length, AVM.frameSet, hlen, (hc.sP1Lt sp1 hsp1).1]),
                  frameSet_getD_eq
                    (by simp [frameSetOpt_length, AVM.frameSet, hlen1, (hc.sP1Lt sp1 hsp1).1])]
                exact hp1FEq (by simp [hsp1])
              · rw [← h2u, frameSetOpt_getD_ne _ _ _ (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩),
                  frameSetOpt_getD_ne _ _ _ (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩)]
                by_cases huC : ∃ sc, desc.sC? = some sc ∧ u = sc.toNat
                · rcases huC with ⟨sc, hsc, rfl⟩
                  rw [show frameSetOpt (AVM.frameSet s.frame desc.sP pF) desc.sC? cF =
                      AVM.frameSet (AVM.frameSet s.frame desc.sP pF) sc cF
                      by simp [frameSetOpt, hsc],
                    show frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF' =
                      AVM.frameSet (AVM.frameSet s1.frame desc.sP pF) sc cF'
                      by simp [frameSetOpt, hsc]]
                  rw [frameSet_getD_eq (by simp [AVM.frameSet, hlen, (hc.sCLt sc hsc).1]),
                    frameSet_getD_eq (by simp [AVM.frameSet, hlen1, (hc.sCLt sc hsc).1])]
                  exact hcFEq (by simp [hsc])
                · rw [frameSetOpt_getD_ne _ _ _ (fun sc h heq => huC ⟨sc, h, heq⟩),
                    frameSetOpt_getD_ne _ _ _ (fun sc h heq => huC ⟨sc, h, heq⟩)]
                  by_cases huP : u = desc.sP.toNat
                  · subst huP
                    rw [frameSet_getD_eq (by rw [hlen]; exact hc.sPLt),
                      frameSet_getD_eq (by rw [hlen1]; exact hc.sPLt)]
                  · rw [frameSet_getD_ne _ _ _ huP, frameSet_getD_ne _ _ _ huP]
                    have hOr : (liveIn.getD desc.eofOff #[]).getD u false = true ∨
                        (liveIn.getD desc.nonWsOff #[]).getD u false = true := by
                      cases isEof
                      · exact Or.inr huLive
                      · exact Or.inl huLive
                    exact (hLive1 u huLt huP (fun sc h heq => huC ⟨sc, h, heq⟩)
                      (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩) hOr).symm
      · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
        simp only [hwsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hC1, hP11, hLive1⟩ := h1
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq
        refine ⟨k1, s1, desc.nonWsOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          by simp [frameSetOpt_length, AVM.frameSet, hlen], hlen1, hc.nonWsLiveSz,
          fun u huLt huLive => ?_⟩
        by_cases huP1 : ∃ sp1, desc.sP1? = some sp1 ∧ u = sp1.toNat
        · rcases huP1 with ⟨sp1, hsp1, rfl⟩
          rw [show frameSetOpt
                (frameSetOpt (AVM.frameSet s.frame desc.sP (AVM.frameGet s.frame desc.sP))
                  desc.sC? c) desc.sP1? (AVM.frameGet s.frame desc.sP + 1) =
              AVM.frameSet
                (frameSetOpt (AVM.frameSet s.frame desc.sP (AVM.frameGet s.frame desc.sP))
                  desc.sC? c) sp1 (AVM.frameGet s.frame desc.sP + 1) by simp [frameSetOpt, hsp1]]
          rw [frameSet_getD_eq
                (by simp [frameSetOpt_length, AVM.frameSet, hlen, (hc.sP1Lt sp1 hsp1).1])]
          exact (hP11 sp1 hsp1).symm
        · rw [frameSetOpt_getD_ne _ _ _ (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩)]
          by_cases huC : ∃ sc, desc.sC? = some sc ∧ u = sc.toNat
          · rcases huC with ⟨sc, hsc, rfl⟩
            rw [show frameSetOpt (AVM.frameSet s.frame desc.sP (AVM.frameGet s.frame desc.sP))
                desc.sC? c =
                  AVM.frameSet (AVM.frameSet s.frame desc.sP (AVM.frameGet s.frame desc.sP))
                sc c by simp [frameSetOpt, hsc]]
            rw [frameSet_getD_eq (by simp [AVM.frameSet, hlen, (hc.sCLt sc hsc).1])]
            exact (hC1 sc hsc).symm
          · rw [frameSetOpt_getD_ne _ _ _ (fun sc h heq => huC ⟨sc, h, heq⟩)]
            by_cases huP : u = desc.sP.toNat
            · subst huP
              rw [frameSet_getD_eq (by rw [hlen]; exact hc.sPLt)]; exact hP1.symm
            · rw [frameSet_getD_ne _ _ _ huP]
              exact (hLive1 u huLt huP (fun sc h heq => huC ⟨sc, h, heq⟩)
                (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩) huLive).symm

public theorem checkScanU8WsAt_sound_impl {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8WsAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  unfold checkScanU8WsAt at hchk
  cases h1 : checkScanU8WsFormAAt fn slice liveIn st with
  | some d =>
    simp only [h1, Option.some.injEq] at hchk; subst hchk
    exact scanU8Ws_contract_sound (checkScanU8WsFormAAt_contract hcode h1) _ s hpc hlen hle rfl
  | none =>
    simp only [h1] at hchk
    exact scanU8Ws_contract_sound (checkScanU8WsFormBAt_contract hcode hchk) _ s hpc hlen hle rfl


public theorem checkScanU8WsAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8WsAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) :=
  checkScanU8WsAt_sound_impl hwf hfn hslice hchk hpc hlen hle

/-! ## 6. End-to-End Concrete `ByteArray` Equivalence (`scanU8Ws_concrete_equiv`) -/

public theorem scanU8Ws_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execScanU8WsAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU8WsBounds (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ k s' exitOff, 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU8WsFrame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hbds
      exact hbds.1
    · simp [checkScanU8WsBounds, hsz] at hbds
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU8WsAt_sound hwf hfn hslice hchk hpc hlen hle).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU8WsFrame_refines_AVM href hexec hbds
  have hoffEq : nextOff = exitOff := by omega
  subst hoffEq
  obtain ⟨_, _, _, _, _, hsEq⟩ := scanU8SkipWs_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, by rw [hmem', hsEq],
    by rw [hstk', hsEq], by rw [hrc', hsEq], hag⟩


/-! ## 7. Concrete `LocalSteps` Soundness for `scanU32OrEq` & `scanU32ShlEq` (`ScanKernel v2`) -/

/-- Soundness of `checkScanU32OrEqAt` + `execScanU32OrEqHi` (`<= std3`). -/
public theorem checkScanU32OrEqAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32OrEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU32OrEqAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execScanU32OrEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkScanU32OrEqAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 5 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 5 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst5 : st + 5 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i t0 sBase sIdx t1 a1 b1 sh1 sAcc a2 b2 sIdx3d sIdx3s maskIdx sIdx4 sLim backPc
      hs0 hs1 hs2 hs3 hs4
    split at hchk <;> try cases hchk
    rename_i idx32 sTarget sAccIn hidx32 hm1 hm2
    split at hchk <;> try cases hchk
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨hBackEq, hExSz⟩
    rcases hRegs with ⟨⟨⟨heqAccIn, heq3d⟩, heq3s⟩, heq4⟩
    subst sAccIn; subst sIdx3d; subst sIdx3s; subst sIdx4
    rcases hBds with ⟨⟨⟨hIdxLt, hLimLt, hBaseLt, hTgtLt, hAccLt⟩, ht0Lt⟩, ht1Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILim, hIBase⟩, hITgt⟩, hIAcc⟩, hLimBase⟩, hLimTgt⟩,
      hLimAcc⟩, hBaseTgt⟩, hBaseAcc⟩, hTgtAcc⟩,
      ⟨ht0I, ht0Lim, ht0Base, ht0Tgt, ht0Acc⟩⟩,
      ⟨ht1I, ht1Lim, ht1Base, ht1Tgt, ht1Acc⟩⟩
    rcases hDead with ⟨ht0Dead, ht1Dead⟩
    have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
    have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
    have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
    have hOkTgt : sTarget.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hTgtLt
    have hOkAcc : sAcc.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hAccLt
    have hstep := fun (pcC : USize) (hiC : ByteArray) (hszC : hiC.size = hi.size) hpcC hnw hfitC =>
      scanU32OrEq_step1 hwf hcode hst5 hBackEq hs0 hs1 hs2 hs3 hs4 hidx32 hm1 hm2
        ⟨hIdxLt, hLimLt, hBaseLt, hTgtLt, hAccLt, ht0Lt, ht1Lt⟩
        ⟨hILim, hIBase, hITgt, hIAcc, hLimAcc, hBaseAcc, hTgtAcc,
          ht0I.symm, ht0Lim.symm, ht0Base.symm, ht0Tgt.symm, ht0Acc.symm,
          ht1I.symm, ht1Lim.symm, ht1Base.symm, ht1Tgt.symm, ht1Acc.symm⟩
        (pcC := pcC) (hiC := hiC) hsz (by rw [hszC]; exact hhi) (by rw [hszC]; exact hns)
        hpcC hnw hfitC
    rw [execScanU32OrEqHi_eq_scan] at hexec; dsimp only at hexec
    simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, hOkAcc, ↓reduceDIte] at hexec
    cases hrun : scanU32OrEq idx32 (Frame.get hi sIdx hOkIdx hhi) (Frame.get hi sLim hOkLim hhi)
        (Frame.get hi sBase hOkBase hhi) (Frame.get hi sTarget hOkTgt hhi)
        (Frame.get hi sAcc hOkAcc hhi) mem with
    | none => rw [hrun] at hexec; cases hexec
    | some res =>
      obtain ⟨iFinal, accFinal⟩ := res
      rw [hrun] at hexec; simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      unfold scanU32OrEq at hrun
      split at hrun; rotate_left; cases hrun
      rename_i hBdsChk
      have hBdsParts : scanIdxNoWrapB idx32 (getSlotD hi sIdx) (getSlotD hi sLim) = true ∧
          scanAddr4OkU64 mem.size.toUInt64
            (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)) = true ∧
          scanRange4OkU64 mem.size.toUInt64 (getSlotD hi sIdx + 1) (getSlotD hi sLim)
            (getSlotD hi sBase) = true := by
        simpa [checkScanU32OrEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
          getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
          Bool.and_eq_true, and_assoc] using hBdsChk
      have hnw0 := (scanIdxNoWrapB_iff ..).mp hBdsParts.1
      have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := by
        intro h32; unfold scanIdxNoWrap at hnw0; simp only [h32, ↓reduceIte] at hnw0; exact hnw0.2
      have hDrain : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray)
          (hfit : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
          getSlotD hiC sTarget = getSlotD hi sTarget →
          ((getSlotD hiC sAcc &&& 1) != 0) = true →
          getSlotD hiC sIdx < getSlotD hi sLim →
          (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat = n →
          ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (st + 5) ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sIdx = getSlotD hi sLim ∧ getSlotD hiEnd sAcc = getSlotD hiC sAcc ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
              getSlotD hiEnd s = getSlotD hiC s) := by
        intro n; induction n with
        | zero => intro _ _ _ _ _ _ _ _ _ hltC hdiff; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
        | succ m ih =>
          intro pcC hiC hfit hszC hpcC hLimC hBaseC hTgtC hBit1 hltC hdiff
          have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
          obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIdxN, hAccN, hLimN, hBaseN, hTgtN, hPresN⟩ :=
            hstep pcC hiC hszC hpcC hnwC hfitC
          have hAccStay : getSlotD hiN sAcc = getSlotD hiC sAcc := by
            rw [hAccN]
            split
            · exact sc_u64_or1_of_bit0 hBit1
            · rfl
          have hinc := (stepScanIdx_eq_add1 hnwC).2
          have hltNat := UInt64.lt_iff_toNat_lt.mp hltC
          cases m with
          | zero =>
            have heqLim : getSlotD hiC sIdx + 1 = getSlotD hi sLim :=
              UInt64.toNat_inj.mp (by rw [hinc]; omega)
            have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
              rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
            simp only [hnlt, ↓reduceIte] at hpcN
            exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN.trans heqLim, hAccStay, hPresN⟩
          | succ m' =>
            have hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim :=
              UInt64.lt_iff_toNat_lt.mpr (by rw [hinc]; omega)
            have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
            simp only [hlt1C, ↓reduceIte] at hpcN
            obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
              ih pcN hiN hfit (hszN.trans hszC) hpcN (hLimN.trans hLimC) (hBaseN.trans hBaseC)
                (hTgtN.trans hTgtC) (hAccStay.symm ▸ hBit1) (hIdxN.symm ▸ hlt1)
                (by rw [hIdxN, hinc]; omega)
            exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE.trans hAccStay,
              fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
      have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray)
          (hfit : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
          getSlotD hiC sTarget = getSlotD hi sTarget → getSlotD hiC sIdx < getSlotD hi sLim →
          (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat = n →
          let res := scanU32OrEqCore (getSlotD hi sBase) (getSlotD hi sTarget)
            (getSlotD hi sLim) mem hsz hfit (getSlotD hiC sIdx) (getSlotD hiC sAcc)
          ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (st + 5) ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sIdx = res.1 ∧ getSlotD hiEnd sAcc = res.2 ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
              getSlotD hiEnd s = getSlotD hiC s) := by
        intro n; induction n with
        | zero => intro _ _ _ _ _ _ _ _ hltC hdiff; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
        | succ m ih =>
          intro pcC hiC hfit hszC hpcC hLimC hBaseC hTgtC hltC hdiff
          have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
          obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIdxN, hAccN, hLimN, hBaseN, hTgtN, hPresN⟩ :=
            hstep pcC hiC hszC hpcC hnwC hfitC
          have hinc := (stepScanIdx_eq_add1 hnwC).2
          have hltNat := UInt64.lt_iff_toNat_lt.mp hltC
          have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
              hfitC hsz = ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
              (scanRange4_addr_ok hfit hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
          rw [hldEq, hTgtC] at hAccN
          have hUnf : scanU32OrEqCore (getSlotD hi sBase) (getSlotD hi sTarget)
              (getSlotD hi sLim) mem hsz hfit (getSlotD hiC sIdx) (getSlotD hiC sAcc) =
              if ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                  (scanRange4_addr_ok hfit hsz hltC) hsz == getSlotD hi sTarget
              then (getSlotD hi sLim, getSlotD hiC sAcc ||| 1)
              else scanU32OrEqCore (getSlotD hi sBase) (getSlotD hi sTarget) (getSlotD hi sLim)
                mem hsz hfit (getSlotD hiC sIdx + 1) (getSlotD hiC sAcc) := by
            conv => lhs; rw [scanU32OrEqCore_eq_unfold]
            simp only [hltC, ↓reduceDIte]
          dsimp only; rw [hUnf]
          by_cases hhit : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
              (scanRange4_addr_ok hfit hsz hltC) hsz == getSlotD hi sTarget) = true
          · simp only [hhit, ↓reduceIte] at hAccN ⊢
            cases m with
            | zero =>
              have heqLim : getSlotD hiC sIdx + 1 = getSlotD hi sLim :=
                UInt64.toNat_inj.mp (by rw [hinc]; omega)
              have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
                rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
              simp only [hnlt, ↓reduceIte] at hpcN
              exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN.trans heqLim, hAccN, hPresN⟩
            | succ m' =>
              have hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim :=
                UInt64.lt_iff_toNat_lt.mpr (by rw [hinc]; omega)
              have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
              simp only [hlt1C, ↓reduceIte] at hpcN
              have hBit1 : ((getSlotD hiN sAcc &&& 1) != 0) = true := by
                rw [hAccN]
                have hne : ((getSlotD hiC sAcc ||| 1) &&& 1) ≠ 0 := by
                  intro h0; have hlsb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) h0
                  simp at hlsb
                simpa using hne
              obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
                hDrain (m' + 1) pcN hiN hfit (hszN.trans hszC) hpcN (hLimN.trans hLimC)
                  (hBaseN.trans hBaseC) (hTgtN.trans hTgtC) hBit1 (hIdxN.symm ▸ hlt1)
                  (by rw [hIdxN, hinc]; omega)
              exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE.trans hAccN,
                fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
          · have hhitF : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfit hsz hltC) hsz == getSlotD hi sTarget) = false :=
              Bool.eq_false_iff.mpr hhit
            simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at hAccN ⊢
            cases m with
            | zero =>
              have heqLim : getSlotD hiC sIdx + 1 = getSlotD hi sLim :=
                UInt64.toNat_inj.mp (by rw [hinc]; omega)
              have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
                rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
              simp only [hnlt, ↓reduceIte] at hpcN
              have hDone : scanU32OrEqCore (getSlotD hi sBase) (getSlotD hi sTarget)
                  (getSlotD hi sLim) mem hsz hfit (getSlotD hiC sIdx + 1) (getSlotD hiC sAcc) =
                  (getSlotD hiC sIdx + 1, getSlotD hiC sAcc) := by
                conv => lhs; rw [scanU32OrEqCore_eq_unfold]
                simp only [show ¬ (getSlotD hiC sIdx + 1 < getSlotD hi sLim) from by
                  rw [heqLim]; exact UInt64.lt_irrefl _, ↓reduceDIte]
              rw [hDone]
              exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN, hAccN, hPresN⟩
            | succ m' =>
              have hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim :=
                UInt64.lt_iff_toNat_lt.mpr (by omega)
              have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
              simp only [hlt1C, ↓reduceIte] at hpcN
              have hih := ih pcN hiN hfit (hszN.trans hszC) hpcN (hLimN.trans hLimC)
                (hBaseN.trans hBaseC) (hTgtN.trans hTgtC) (hIdxN.symm ▸ hlt1)
                (by rw [hIdxN, hinc]; omega)
              rw [hIdxN, hAccN] at hih
              obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ := hih
              exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE,
                fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
      have hfit0 : (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize.toNat + 3 <
          mem.size := scanAddr4OkU64_lt hsz hBdsParts.2.1
      obtain ⟨pc1, hi1, hpc1, hst0, hsz1, hIdx1, hAcc1, hLim1, hBase1, hTgt1, hPres1⟩ :=
        hstep pc hi rfl hpc hnw0 hfit0
      have hfinish : ∀ (pcEnd : USize) (hiEnd : ByteArray),
          pcEnd.toNat = fn.entry.toNat + (st + 5) →
          LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
          getSlotD hiEnd sIdx = iFinal → getSlotD hiEnd sAcc = accFinal →
          (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
            getSlotD hiEnd s = getSlotD hi s) →
          ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (st + 5) ∧
            PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
            FrameLiveAgree fn.numSlots (liveIn.getD (st + 5) #[]) hiEnd
              (frameSetSzHi hi.size hhi (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1
                (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).2 sAcc accFinal hOkAcc).1 := by
        intro pcEnd hiEnd hpcE hstE hszE hIE hAE hPE
        let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
        let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 sAcc accFinal hOkAcc
        refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
          sc_frameLiveAgree_of_getSlotD hExSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
            (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s _ hlv => ?_⟩
        by_cases hA : s = sAcc
        · subst hA; rw [hAE]; dsimp only [r2, frameSetSzHi]; exact (getSlotD_set_same _ _).symm
        · dsimp only [r2, frameSetSzHi]; rw [getSlotD_set_ne _ _ hA]
          by_cases hI : s = sIdx
          · subst hI; rw [hIE]; exact (getSlotD_set_same hOkIdx hhi).symm
          · rw [getSlotD_set_ne hOkIdx hhi hI]
            have h0 : s ≠ t0 := fun h => by subst h; rw [ht0Dead] at hlv; cases hlv
            have h1 : s ≠ t1 := fun h => by subst h; rw [ht1Dead] at hlv; cases hlv
            exact hPE s hI hA h0 h1
      have hfit0' : (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize.toNat + 3 < mem.size := by
        rw [← getSlotD_eq hOkBase hhi, ← getSlotD_eq hOkIdx hhi]; exact hfit0
      have hld0Eq : ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
          hfit0 hsz = ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
            (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz :=
        ld4_off_congr (by rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkIdx hhi]) hfit0 hfit0'
      simp only [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
        getSlotD_eq hOkTgt hhi, getSlotD_eq hOkAcc hhi]
        at hpc1 hIdx1 hAcc1 hLim1 hBase1 hTgt1 hBdsParts
      by_cases hlt1 : Frame.get hi sIdx hOkIdx hhi + 1 < Frame.get hi sLim hOkLim hhi
      · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at hpc1
        have hfitT : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size := by
          rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi]
          exact scanRange4OkU64_fit hsz hlt1 hBdsParts.2.2
        have hAcc1' : getSlotD hi1 sAcc =
            if ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
                (Frame.get hi sIdx hOkIdx hhi)).toUSize
                (scanAddr4OkU64_lt hsz hBdsParts.2.1) hsz == Frame.get hi sTarget hOkTgt hhi
            then Frame.get hi sAcc hOkAcc hhi ||| 1 else Frame.get hi sAcc hOkAcc hhi := by
          simpa [hld0Eq] using hAcc1
        by_cases hbit : ((getSlotD hi1 sAcc &&& 1) != 0) = true
        · have hbit' : (((if ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
                (Frame.get hi sIdx hOkIdx hhi)).toUSize
                (scanAddr4OkU64_lt hsz hBdsParts.2.1) hsz == Frame.get hi sTarget hOkTgt hhi
              then Frame.get hi sAcc hOkAcc hhi ||| 1 else
                Frame.get hi sAcc hOkAcc hhi) &&& 1) != 0)
              = true := hAcc1' ▸ hbit
          simp only [hbit', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
            hDrain _ pc1 hi1 hfitT hsz1 hpc1 (by rw [hLim1, getSlotD_eq hOkLim hhi])
              (by rw [hBase1, getSlotD_eq hOkBase hhi]) (by rw [hTgt1, getSlotD_eq hOkTgt hhi])
              hbit (by rw [hIdx1, getSlotD_eq hOkLim hhi]; exact hlt1) rfl
          exact hfinish pcE hiE hpcE (hst0.trans hst2) hszE
            (by rw [hIE, getSlotD_eq hOkLim hhi, hrun.1]) (by rw [hAE, hAcc1', hrun.2])
            (fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPres1 s hI hA h0 h1))
        · have hbitF : (((if ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
                (Frame.get hi sIdx hOkIdx hhi)).toUSize
                (scanAddr4OkU64_lt hsz hBdsParts.2.1) hsz == Frame.get hi sTarget hOkTgt hhi
              then Frame.get hi sAcc hOkAcc hhi ||| 1 else
                Frame.get hi sAcc hOkAcc hhi) &&& 1) != 0)
              = false := Bool.eq_false_iff.mpr (hAcc1' ▸ hbit)
          simp only [hbitF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrun
          obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
            hCore _ pc1 hi1 hfitT hsz1 hpc1 (by rw [hLim1, getSlotD_eq hOkLim hhi])
              (by rw [hBase1, getSlotD_eq hOkBase hhi]) (by rw [hTgt1, getSlotD_eq hOkTgt hhi])
              (by rw [hIdx1, getSlotD_eq hOkLim hhi]; exact hlt1) rfl
          refine hfinish pcE hiE hpcE (hst0.trans hst2) hszE ?_ ?_
            (fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPres1 s hI hA h0 h1))
          · simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
              hIdx1, hAcc1'] using hIE.trans (by
                simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
                  hIdx1, hAcc1'] using congrArg Prod.fst hrun)
          · simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
              hIdx1, hAcc1'] using hAE.trans (by
                simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
                  hIdx1, hAcc1'] using congrArg Prod.snd hrun)
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
        simp only [hlt1, ↓reduceIte] at hpc1
        exact hfinish pc1 hi1 hpc1 hst0 hsz1 (hIdx1.trans hrun.1)
          (by simpa [hld0Eq] using hAcc1.trans (by simpa [hld0Eq] using hrun.2)) hPres1

private theorem checkScanU32ShlEqForm1_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hform1 : (if st + 1 < slice.size then
        match slice[st]? with
        | some (.jult sIdx sLim bodyPc) =>
          if fn.entry.toNat ≤ bodyPc.toNat then
            let bt := bodyPc.toNat - fn.entry.toNat
            if bt + 4 < slice.size then
              match slice[bt]?, slice[bt + 1]?, slice[bt + 2]?, slice[bt + 3]?, slice[bt + 4]? with
              | some (.ld4x t0 sBase sIdx0 0 0xffffffff),
                some (.shlI t1 t0' sh maskSh),
                some (.jeq a2 b2 foundPc),
                some (.addI sIdx3d sIdx3s 1 maskIdx),
                some (.jmp backPc) =>
                let idx32? : Option Bool :=
                  if maskIdx == 0xffffffff then some true
                  else if maskIdx == 0xffffffffffffffff then some false
                  else none
                match idx32?, matchCommArg? a2 b2 t1 with
                | some idx32, some sTarget =>
                  if fn.entry.toNat ≤ foundPc.toNat then
                    let foundOff := foundPc.toNat - fn.entry.toNat
                    let exitOff := st + 1
                    let foundLive := liveIn.getD foundOff #[]
                    let exitLive := liveIn.getD exitOff #[]
                    let core : List Slot := [sIdx, sLim, sBase, sTarget]
                    let pcsOk :=
                      foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
                      foundLive.size == fn.numSlots.toNat && exitLive.size == fn.numSlots.toNat &&
                      sh.toNat < 64
                    let regsOk :=
                      sIdx0 == sIdx && t0' == t0 && sIdx3d == sIdx && sIdx3s == sIdx
                    let boundsOk :=
                      core.all (·.toNat < fn.numSlots.toNat) &&
                      t0.toNat < fn.numSlots.toNat && t1.toNat < fn.numSlots.toNat
                    let disjointOk :=
                      sIdx != sLim && sIdx != sBase && sIdx != sTarget &&
                      sLim != sBase && sLim != sTarget && sBase != sTarget &&
                      scanSlotNotIn t0 core && scanSlotNotIn t1 core
                    let deadOk :=
                      !(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false) &&
                      !(foundLive.getD t1.toNat false) && !(exitLive.getD t1.toNat false)
                    if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                      some {
                        sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
                        sh := sh, maskSh := maskSh, idx32 := idx32, isRotated := false,
                        headerOff := st, foundOff := foundOff, exitOff := exitOff
                      }
                    else none
                  else none
                | _, _ => none
              | _, _, _, _, _ => none
            else none
          else none
        | _ => none
      else none) = some desc)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  split at hform1; rotate_left; cases hform1
  rename_i hst1
  split at hform1 <;> try cases hform1
  rename_i sIdx sLim bodyPc hsHdr
  split at hform1; rotate_left; cases hform1
  rename_i hBodyLe
  dsimp only at hform1
  split at hform1; rotate_left; cases hform1
  rename_i hBt4
  split at hform1 <;> try cases hform1
  rename_i t0 sBase sIdx0 t1 t0' sh maskSh a2 b2 foundPc sIdx3d sIdx3s maskIdx backPc
    hb0 hb1 hb2 hb3 hb4
  generalize hidxDef : (if maskIdx == 0xffffffff then some true
    else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hform1
  cases hidx32 : idx32? with
  | none => rw [hidx32] at hform1; cases hform1
  | some idx32 =>
  cases hm2 : matchCommArg? a2 b2 t1 with
  | none => rw [hidx32, hm2] at hform1; cases hform1
  | some sTarget =>
  rw [hidx32, hm2] at hform1; dsimp only at hform1
  have hidx32' : (if maskIdx == 0xffffffff then some true
    else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 :=
    hidxDef.trans hidx32
  split at hform1; rotate_left; cases hform1
  rename_i hFndLe
  split at hform1; rotate_left; cases hform1
  rename_i hcond
  simp only [Option.some.injEq] at hform1; subst hform1
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
  rcases hPcs with ⟨⟨⟨⟨hFndLt, hBackEq⟩, hFndSz⟩, hExSz⟩, hShLt⟩
  rcases hRegs with ⟨⟨⟨heqIdx0, heqT0'⟩, heq3d⟩, heq3s⟩
  subst sIdx0; subst t0'; subst sIdx3d; subst sIdx3s
  rcases hBds with ⟨⟨⟨hIdxLt, hLimLt, hBaseLt, hTgtLt⟩, ht0Lt⟩, ht1Lt⟩
  rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨hILim, hIBase⟩, hITgt⟩, hLimBase⟩, hLimTgt⟩, hBaseTgt⟩,
    ⟨ht0I, ht0Lim, ht0Base, ht0Tgt⟩⟩, ⟨ht1I, ht1Lim, ht1Base, ht1Tgt⟩⟩
  rcases hDead with ⟨⟨⟨ht0Fnd, ht0Ex⟩, ht1Fnd⟩, ht1Ex⟩
  have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
  have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
  have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
  have hOkTgt : sTarget.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hTgtLt
  unfold execScanU32ShlEqHi execScanU32ShlEqStep at hexec
  have hnotAnd : ((sh &&& 0x80) != 0) = false :=
    sk_isAndNz_false_of_lt64 (d := ⟨0, 0, 0, 0, sh, 0, false, false, 0, 0, 0, false⟩) hShLt
  have hnotNe : (sh == 0x40) = false :=
    sk_isNeSent_false_of_lt64 (d := ⟨0, 0, 0, 0, sh, 0, false, false, 0, 0, 0, false⟩) hShLt
  dsimp only [ScanU32ShlEqDesc.isAndNz, ScanU32ShlEqDesc.isNeSent] at hexec
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, hnotAnd, hnotNe, Bool.false_eq_true, ↓reduceDIte,
    ↓reduceIte] at hexec
  cases hrun : scanU32ShlEq idx32 false sh maskSh (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi)
      (Frame.get hi sTarget hOkTgt hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iFinal⟩ := res
    rw [hrun] at hexec
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    unfold scanU32ShlEq at hrun
    split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
    by_cases hlt0 : Frame.get hi sIdx hOkIdx hhi < Frame.get hi sLim hOkLim hhi
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq] at hrun
      have hBdsP : (idx32 = false ∨ Frame.get hi sLim hOkLim hhi ≤ 0xffffffff) ∧
          scanRange4OkU64 mem.size.toUInt64 (Frame.get hi sIdx hOkIdx hhi)
            (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) = true := by
        have hltD : decide (Frame.get hi sIdx hOkIdx hhi < Frame.get hi sLim hOkLim hhi) = true :=
          decide_eq_true hlt0
        simpa [checkScanU32ShlEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz, hltD,
          Bool.and_eq_true] using hBdsChk
      have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := by
        intro h32; rw [getSlotD_eq hOkLim hhi]
        rcases hBdsP.1 with h | h
        · rw [h32] at h; cases h
        · exact h
      have hfit : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size := by
        rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi]
        exact scanRange4OkU64_fit hsz hlt0 hBdsP.2
      have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
          getSlotD hiC sTarget = getSlotD hi sTarget →
          (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat = n →
          let res := scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
            (getSlotD hi sLim) sh mem hsz hfit (getSlotD hiC sIdx)
          ∃ pcEnd hiEnd,
            pcEnd.toNat = fn.entry.toNat +
              (if res.1 then foundPc.toNat - fn.entry.toNat else st + 1) ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sIdx = res.2 ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hiEnd s = getSlotD hiC s) := by
        intro n; induction n with
        | zero =>
          intro pcC hiC hszC hpcC hLimC _ _ hdiff
          have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
          have hnlt : ¬ (getSlotD hiC sIdx < getSlotD hi sLim) := by
            intro h; have : (getSlotD hiC sIdx).toNat < (getSlotD hi sLim).toNat := h; omega
          have hDone : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
              (getSlotD hi sLim) sh mem hsz hfit (getSlotD hiC sIdx) = (false,
                getSlotD hiC sIdx) := by
            conv => lhs; rw [scanU32ShlEqCore_eq_unfold]
            simp only [hnlt, ↓reduceDIte]
          dsimp only; rw [hDone]
          obtain ⟨stJ, hpc1⟩ := sc_step_jult hwf hcode hsHdr hpcC hst1 hsz hhiC
            (slotOk_of_lt hnsC hIdxLt) (slotOk_of_lt hnsC hLimLt)
          rw [hLimC] at stJ; simp only [hnlt, ↓reduceIte] at stJ
          exact ⟨pcC + 1, hiC, hpc1, stJ, hszC, rfl, fun _ _ _ _ => rfl⟩
        | succ m ih =>
          intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hdiff
          have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
          have hltC : getSlotD hiC sIdx < getSlotD hi sLim := UInt64.lt_iff_toNat_lt.mpr (by omega)
          obtain ⟨stJ, _⟩ := sc_step_jult hwf hcode hsHdr hpcC hst1 hsz hhiC
            (slotOk_of_lt hnsC hIdxLt) (slotOk_of_lt hnsC hLimLt)
          rw [hLimC] at stJ; simp only [hltC, ↓reduceIte] at stJ
          have hpcB0 : bodyPc.toUSize.toNat = fn.entry.toNat + (bodyPc.toNat - fn.entry.toNat) := by
            rw [UInt32.toNat_toUSize]; omega
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
          have ok0 := slotOk_of_lt hnsC ht0Lt
          obtain ⟨stb0, hpcB1⟩ := sc_step_ld4x hwf hcode hb0 hpcB0 (by omega) hsz hhiC
            ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
          let vC := ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
            (scanRange4_addr_ok hfit hsz hltC) hsz
          have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
              hfitC hsz = vC := ld4_off_congr (by rw [hBaseC]) hfitC _
          let hi1 := Frame.set hiC t0 vC ok0 hhiC
          have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
          have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
          have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
          have stb0' : LocalSteps P bodyPc.toUSize hiC mem (bodyPc.toUSize + 1) hi1 mem := by
            rw [hldEq] at stb0; exact stb0
          have ok1_1 := slotOk_of_lt hns1 ht1Lt
          obtain ⟨stb1, hpcB2⟩ := sc_step_shlI hwf hcode hb1 hpcB1 (by omega) hsz hhi1
            ok1_1 (slotOk_of_lt hns1 ht0Lt)
          let wC := (vC <<< sh.toUInt64) &&& maskSh
          let hi2 := Frame.set hi1 t1 wC ok1_1 hhi1
          have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
          have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
          have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
          have stb1' : LocalSteps P (bodyPc.toUSize + 1) hi1 mem (bodyPc.toUSize + 1 + 1) hi2
              mem := by rw [getSlotD_set_same ok0 hhiC] at stb1; exact stb1
          have ok1_2 := slotOk_of_lt hns2 ht1Lt; have okTgt_2 := slotOk_of_lt hns2 hTgtLt
          have okA2 : Frame.SlotOk hi2 a2 := by
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB2 : Frame.SlotOk hi2 b2 := by
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨stb2, hpcB3⟩ := sc_step_jeq hwf hcode hb2 hpcB2 (by omega) hsz hhi2 okA2 okB2
          have hjeqV : (getSlotD hi2 a2 == getSlotD hi2 b2) = (wC == getSlotD hi sTarget) := by
            have hTgt2 : getSlotD hi2 sTarget = getSlotD hi sTarget := by
              rw [getSlotD_set_ne ok1_1 hhi1 ht1Tgt, getSlotD_set_ne ok0 hhiC ht0Tgt, hTgtC]
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [getSlotD_set_same ok1_1 hhi1, hTgt2]
            · rw [getSlotD_set_same ok1_1 hhi1, hTgt2, u64_beq_comm]
          rw [hjeqV] at stb2
          have hpres2 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hi2 s = getSlotD hiC s :=
            fun s h0 h1 => by rw [getSlotD_set_ne ok1_1 hhi1 h1, getSlotD_set_ne ok0 hhiC h0]
          have hUnf : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
              (getSlotD hi sLim) sh mem hsz hfit (getSlotD hiC sIdx) =
              if wC == getSlotD hi sTarget then (true, getSlotD hiC sIdx)
              else scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
                (getSlotD hi sLim) sh mem hsz hfit (getSlotD hiC sIdx + 1) := by
            conv => lhs; rw [scanU32ShlEqCore_eq_unfold]
            simp only [hltC, ↓reduceDIte]; rfl
          dsimp only; rw [hUnf]
          by_cases hhit : (wC == getSlotD hi sTarget) = true
          · simp only [hhit, ↓reduceIte] at stb2 ⊢
            refine ⟨foundPc.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
              ((stJ.trans stb0').trans stb1').trans stb2, hsz2,
              hpres2 sIdx ht0I ht1I, fun s _ h0 h1 => hpres2 s h0 h1⟩
          · have hhitF : (wC == getSlotD hi sTarget) = false := Bool.eq_false_iff.mpr hhit
            simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at stb2 ⊢
            have okIdx_2 := slotOk_of_lt hns2 hIdxLt
            obtain ⟨stb3, hpcB4⟩ := sc_step_addI1 hwf hcode hb3 hpcB3 (by omega) hsz hhi2
              okIdx_2 okIdx_2
            have hnwC := scanIdxNoWrap_of_lt hlim32 hltC
            have hStepEq := (stepScanIdx_eq_add1 hnwC).1
            have hinc := (stepScanIdx_eq_add1 hnwC).2
            let hi3 := Frame.set hi2 sIdx (getSlotD hiC sIdx + 1) okIdx_2 hhi2
            have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
            have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
            have stb3' : LocalSteps P (bodyPc.toUSize + 1 + 1 + 1) hi2 mem
                (bodyPc.toUSize + 1 + 1 + 1 + 1) hi3 mem := by
              rw [hpres2 sIdx ht0I ht1I, sc_mask_step hidx32', hStepEq] at stb3; exact stb3
            have stb4 := sc_step_jmp hcode hb4 hpcB4 hsz hhi3
            have h3Idx : getSlotD hi3 sIdx = getSlotD hiC sIdx + 1 :=
              getSlotD_set_same okIdx_2 hhi2
            have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 →
                getSlotD hi3 s = getSlotD hiC s := fun s hI h0 h1 => by
              rw [getSlotD_set_ne okIdx_2 hhi2 hI, hpres2 s h0 h1]
            have hih := ih backPc.toUSize hi3 hsz3 (by rw [UInt32.toNat_toUSize, hBackEq])
              ((hpres3 sLim hILim.symm ht0Lim ht1Lim).trans hLimC)
              ((hpres3 sBase hIBase.symm ht0Base ht1Base).trans hBaseC)
              ((hpres3 sTarget hITgt.symm ht0Tgt ht1Tgt).trans hTgtC)
              (by rw [h3Idx, hinc]; omega)
            rw [h3Idx] at hih
            obtain ⟨pcEnd, hiEnd, hpcE, hstRest, hszE, hIE, hPE⟩ := hih
            exact ⟨pcEnd, hiEnd, hpcE,
              (((((stJ.trans stb0').trans stb1').trans stb2).trans stb3').trans stb4).trans hstRest,
              hszE, hIE, fun s hI h0 h1 => (hPE s hI h0 h1).trans (hpres3 s hI h0 h1)⟩
      have hmain := hCore _ pc hi rfl hpc rfl rfl rfl rfl
      have hresEq : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
          (getSlotD hi sLim) sh mem hsz hfit (getSlotD hi sIdx) = (found, iFinal) := by
        simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
          getSlotD_eq hOkIdx hhi]
        exact hrun
      rw [hresEq] at hmain
      obtain ⟨pcEnd, hiEnd, hpcE, hstE, hszE, hIE, hPE⟩ := hmain
      let hiOut := Frame.set hi sIdx iFinal hOkIdx hhi
      have hszOut : hiOut.size = hi.size := Frame.set_size ..
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sc_frameLiveAgree_of_getSlotD (by cases found <;> assumption)
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [hszOut]; exact hns) (by rw [hszOut]; exact hhi) fun s _ hlv => ?_⟩
      by_cases hI : s = sIdx
      · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
        have h0 : s ≠ t0 := fun h => by
          subst h; cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; rw [ht0Ex] at hlv; cases hlv
          · simp only [↓reduceIte] at hlv; rw [ht0Fnd] at hlv; cases hlv
        have h1 : s ≠ t1 := fun h => by
          subst h; cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; rw [ht1Ex] at hlv; cases hlv
          · simp only [↓reduceIte] at hlv; rw [ht1Fnd] at hlv; cases hlv
        exact hPE s hI h0 h1
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨stJ, hpc1⟩ := sc_step_jult hwf hcode hsHdr hpc hst1 hsz hhi hOkIdx hOkLim
      rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi] at stJ
      simp only [hlt0, ↓reduceIte] at stJ
      let hiOut := Frame.set hi sIdx (Frame.get hi sIdx hOkIdx hhi) hOkIdx hhi
      have hszOut : hiOut.size = hi.size := Frame.set_size ..
      refine ⟨pc + 1, hi, hpc1, stJ.toPackedStepRel hbank,
        sc_frameLiveAgree_of_getSlotD hExSz hns hhi
          (by rw [hszOut]; exact hns) (by rw [hszOut]; exact hhi) fun s _ _ => ?_⟩
      by_cases hI : s = sIdx
      · subst hI; rw [getSlotD_set_same hOkIdx hhi, getSlotD_eq hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]

private theorem checkScanU32ShlEqForm2_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hform2 : (if st + 4 < slice.size then
        match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
        | some (.ld4x t0 sBase sIdx 0 0xffffffff),
          some (.jeq a1 b1 foundPc),
          some (.addI sIdx2d sIdx2s 1 maskIdx),
          some (.jult sIdx3 sLim backPc) =>
          let idx32? : Option Bool :=
            if maskIdx == 0xffffffff then some true
            else if maskIdx == 0xffffffffffffffff then some false
            else none
          match idx32?, matchCommArg? a1 b1 t0 with
          | some idx32, some sTarget =>
            if fn.entry.toNat ≤ foundPc.toNat then
              let foundOff := foundPc.toNat - fn.entry.toNat
              let exitOff := st + 4
              let foundLive := liveIn.getD foundOff #[]
              let exitLive := liveIn.getD exitOff #[]
              let core : List Slot := [sIdx, sLim, sBase, sTarget]
              let pcsOk :=
                foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
                foundLive.size == fn.numSlots.toNat && exitLive.size == fn.numSlots.toNat
              let regsOk := sIdx2d == sIdx && sIdx2s == sIdx && sIdx3 == sIdx
              let boundsOk := core.all (·.toNat < fn.numSlots.toNat) && t0.toNat < fn.numSlots.toNat
              let disjointOk :=
                sIdx != sLim && sIdx != sBase && sIdx != sTarget &&
                sLim != sBase && sLim != sTarget && sBase != sTarget &&
                scanSlotNotIn t0 core
              let deadOk :=
                !(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false)
              if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                some {
                  sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
                  sh := 0, maskSh := 0xffffffff, idx32 := idx32, isRotated := true,
                  headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false
                }
              else none
            else none
          | _, _ => none
        | some (.ld4x t0 sBase sIdx 0 0xffffffff),
          some (.addI sIdx1d sIdx1s 1 maskIdx),
          some (.jeq a2 b2 foundPc),
          some (.jult sIdx3 sLim backPc) =>
          let idx32? : Option Bool :=
            if maskIdx == 0xffffffff then some true
            else if maskIdx == 0xffffffffffffffff then some false
            else none
          match idx32?, matchCommArg? a2 b2 t0 with
          | some idx32, some sTarget =>
            if fn.entry.toNat ≤ foundPc.toNat then
              let foundOff := foundPc.toNat - fn.entry.toNat
              let exitOff := st + 4
              let foundLive := liveIn.getD foundOff #[]
              let exitLive := liveIn.getD exitOff #[]
              let core : List Slot := [sIdx, sLim, sBase, sTarget]
              let pcsOk :=
                foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
                foundLive.size == fn.numSlots.toNat && exitLive.size == fn.numSlots.toNat
              let regsOk := sIdx1d == sIdx && sIdx1s == sIdx && sIdx3 == sIdx
              let boundsOk := core.all (·.toNat < fn.numSlots.toNat) && t0.toNat < fn.numSlots.toNat
              let disjointOk :=
                sIdx != sLim && sIdx != sBase && sIdx != sTarget &&
                sLim != sBase && sLim != sTarget && sBase != sTarget &&
                scanSlotNotIn t0 core
              let deadOk :=
                !(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false)
              if pcsOk && regsOk && boundsOk && disjointOk && deadOk then
                some {
                  sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
                  sh := 0, maskSh := 0xffffffff, idx32 := idx32, isRotated := true,
                  headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := true
                }
              else none
            else none
          | _, _ => none
        | _, _, _, _ => none
      else none) = some desc)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  split at hform2; rotate_left; cases hform2
  rename_i hst4
  split at hform2 <;> try cases hform2
  · rename_i t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc hs0 hs1 hs2 hs3
    generalize hidxDef : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hform2
    dsimp only at hform2
    cases hidx32 : idx32? with
    | none => rw [hidx32] at hform2; cases hform2
    | some idx32 =>
    cases hm1 : matchCommArg? a1 b1 t0 with
    | none => rw [hidx32, hm1] at hform2; cases hform2
    | some sTarget =>
    rw [hidx32, hm1] at hform2; dsimp only at hform2
    have hidx32' : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 :=
      hidxDef.trans hidx32
    split at hform2; rotate_left; cases hform2
    rename_i hFndLe
    split at hform2; rotate_left; cases hform2
    rename_i hcond
    simp only [Option.some.injEq] at hform2; subst hform2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨hFndLt, hBackEq⟩, hFndSz⟩, hExSz⟩
    rcases hRegs with ⟨⟨heq2d, heq2s⟩, heq3⟩; subst sIdx2d; subst sIdx2s; subst sIdx3
    rcases hBds with ⟨⟨hIdxLt, hLimLt, hBaseLt, hTgtLt⟩, ht0Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨hILim, hIBase⟩, hITgt⟩, hLimBase⟩, hLimTgt⟩, hBaseTgt⟩,
      ⟨ht0I, ht0Lim, ht0Base, ht0Tgt⟩⟩
    rcases hDead with ⟨ht0Fnd, ht0Ex⟩
    refine checkScanU32EqRot_loop (postInc := false) hsz hhi hns hbank hpc hFndSz hExSz
      hIdxLt hLimLt hBaseLt hTgtLt ht0Fnd ht0Ex (fun pcC hiC hszC hpcC hnw hfitC => ?_) hexec
    have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
    have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    have ok0 := slotOk_of_lt hnsC ht0Lt
    obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
      ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
    let hi1 := Frame.set hiC t0 vC ok0 hhiC
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
    have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
    have ok0_1 := slotOk_of_lt hns1 ht0Lt; have okTgt_1 := slotOk_of_lt hns1 hTgtLt
    have okA1 : Frame.SlotOk hi1 a1 := by
      rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have okB1 : Frame.SlotOk hi1 b1 := by
      rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    obtain ⟨st1, hpc2⟩ := sc_step_jeq hwf hcode hs1 hpc1 (by omega) hsz hhi1 okA1 okB1
    have hjeqV : (getSlotD hi1 a1 == getSlotD hi1 b1) = (vC == getSlotD hiC sTarget) := by
      rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [getSlotD_set_same ok0 hhiC, getSlotD_set_ne ok0 hhiC ht0Tgt]
      · rw [getSlotD_set_same ok0 hhiC, getSlotD_set_ne ok0 hhiC ht0Tgt, u64_beq_comm]
    rw [hjeqV] at st1
    constructor
    · intro hhit; rw [hhit] at st1; simp only [↓reduceIte] at st1
      exact ⟨foundPc.toUSize, hi1, by rw [UInt32.toNat_toUSize]; omega, st0.trans st1, hsz1,
        by simp only [Bool.false_eq_true, ↓reduceIte]; exact getSlotD_set_ne ok0 hhiC ht0I,
        fun s _ h0 => getSlotD_set_ne ok0 hhiC h0⟩
    · intro hhitF; rw [hhitF] at st1
      simp only [Bool.false_eq_true, ↓reduceIte] at st1
      have okIdx_1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ := sc_step_addI1 hwf hcode hs2 hpc2 (by omega) hsz hhi1 okIdx_1 okIdx_1
      have hStepEq := (stepScanIdx_eq_add1 hnw).1
      let hi2 := Frame.set hi1 sIdx (iC + 1) okIdx_1 hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
      have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
      have st2' : LocalSteps P (pcC + 1 + 1) hi1 mem (pcC + 1 + 1 + 1) hi2 mem := by
        rw [getSlotD_set_ne ok0 hhiC ht0I, sc_mask_step hidx32', hStepEq] at st2; exact st2
      obtain ⟨st3, hpc4⟩ := sc_step_jult hwf hcode hs3 hpc3 (by omega) hsz hhi2
        (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
      have h2Idx : getSlotD hi2 sIdx = iC + 1 := getSlotD_set_same okIdx_1 hhi1
      have hpres2 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hi2 s = getSlotD hiC s :=
        fun s hI h0 => by rw [getSlotD_set_ne okIdx_1 hhi1 hI, getSlotD_set_ne ok0 hhiC h0]
      have h2Lim : getSlotD hi2 sLim = getSlotD hiC sLim := hpres2 sLim hILim.symm ht0Lim
      rw [h2Idx, h2Lim] at st3
      refine ⟨if iC + 1 < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1,
        hi2, ?_, ((st0.trans st1).trans st2').trans st3, hsz2, h2Idx, h2Lim,
        hpres2 sBase hIBase.symm ht0Base, hpres2 sTarget hITgt.symm ht0Tgt, hpres2⟩
      by_cases hlt : iC + 1 < getSlotD hiC sLim
      · simp [iC, hlt, UInt32.toNat_toUSize, hBackEq]
      · simp [iC, hlt, hpc4]
  · rename_i t0 sBase sIdx sIdx1d sIdx1s maskIdx a2 b2 foundPc sIdx3 sLim backPc hs0 hs1 hs2 hs3
    generalize hidxDef : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hform2
    dsimp only at hform2
    cases hidx32 : idx32? with
    | none => rw [hidx32] at hform2; cases hform2
    | some idx32 =>
    cases hm2 : matchCommArg? a2 b2 t0 with
    | none => rw [hidx32, hm2] at hform2; cases hform2
    | some sTarget =>
    rw [hidx32, hm2] at hform2; dsimp only at hform2
    have hidx32' : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 :=
      hidxDef.trans hidx32
    split at hform2; rotate_left; cases hform2
    rename_i hFndLe
    split at hform2; rotate_left; cases hform2
    rename_i hcond
    simp only [Option.some.injEq] at hform2; subst hform2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨hFndLt, hBackEq⟩, hFndSz⟩, hExSz⟩
    rcases hRegs with ⟨⟨heq1d, heq1s⟩, heq3⟩; subst sIdx1d; subst sIdx1s; subst sIdx3
    rcases hBds with ⟨⟨hIdxLt, hLimLt, hBaseLt, hTgtLt⟩, ht0Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨hILim, hIBase⟩, hITgt⟩, hLimBase⟩, hLimTgt⟩, hBaseTgt⟩,
      ⟨ht0I, ht0Lim, ht0Base, ht0Tgt⟩⟩
    rcases hDead with ⟨ht0Fnd, ht0Ex⟩
    refine checkScanU32EqRot_loop (postInc := true) hsz hhi hns hbank hpc hFndSz hExSz
      hIdxLt hLimLt hBaseLt hTgtLt ht0Fnd ht0Ex (fun pcC hiC hszC hpcC hnw hfitC => ?_) hexec
    have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
    have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    have ok0 := slotOk_of_lt hnsC ht0Lt
    obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
      ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
    let hi1 := Frame.set hiC t0 vC ok0 hhiC
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
    have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
    have okIdx_1 := slotOk_of_lt hns1 hIdxLt
    obtain ⟨st1, hpc2⟩ := sc_step_addI1 hwf hcode hs1 hpc1 (by omega) hsz hhi1 okIdx_1 okIdx_1
    have hStepEq := (stepScanIdx_eq_add1 hnw).1
    let hi2 := Frame.set hi1 sIdx (iC + 1) okIdx_1 hhi1
    have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
    have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
    have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
    have st1' : LocalSteps P (pcC + 1) hi1 mem (pcC + 1 + 1) hi2 mem := by
      rw [getSlotD_set_ne ok0 hhiC ht0I, sc_mask_step hidx32', hStepEq] at st1; exact st1
    have ok0_2 := slotOk_of_lt hns2 ht0Lt; have okTgt_2 := slotOk_of_lt hns2 hTgtLt
    have okA2 : Frame.SlotOk hi2 a2 := by
      rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have okB2 : Frame.SlotOk hi2 b2 := by
      rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    obtain ⟨st2, hpc3⟩ := sc_step_jeq hwf hcode hs2 hpc2 (by omega) hsz hhi2 okA2 okB2
    have h2t0 : getSlotD hi2 t0 = vC := by
      rw [getSlotD_set_ne okIdx_1 hhi1 ht0I.symm, getSlotD_set_same ok0 hhiC]
    have h2Tgt : getSlotD hi2 sTarget = getSlotD hiC sTarget := by
      rw [getSlotD_set_ne okIdx_1 hhi1 hITgt.symm, getSlotD_set_ne ok0 hhiC ht0Tgt]
    have hjeqV : (getSlotD hi2 a2 == getSlotD hi2 b2) = (vC == getSlotD hiC sTarget) := by
      rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [h2t0, h2Tgt]
      · rw [h2t0, h2Tgt, u64_beq_comm]
    rw [hjeqV] at st2
    have h2Idx : getSlotD hi2 sIdx = iC + 1 := getSlotD_set_same okIdx_1 hhi1
    have hpres2 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hi2 s = getSlotD hiC s :=
      fun s hI h0 => by rw [getSlotD_set_ne okIdx_1 hhi1 hI, getSlotD_set_ne ok0 hhiC h0]
    constructor
    · intro hhit; rw [hhit] at st2; simp only [↓reduceIte] at st2
      exact ⟨foundPc.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
        (st0.trans st1').trans st2, hsz2,
        by simp only [↓reduceIte]; exact h2Idx, hpres2⟩
    · intro hhitF; rw [hhitF] at st2
      simp only [Bool.false_eq_true, ↓reduceIte] at st2
      obtain ⟨st3, hpc4⟩ := sc_step_jult hwf hcode hs3 hpc3 (by omega) hsz hhi2
        (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
      have h2Lim : getSlotD hi2 sLim = getSlotD hiC sLim := hpres2 sLim hILim.symm ht0Lim
      rw [h2Idx, h2Lim] at st3
      refine ⟨if iC + 1 < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1,
        hi2, ?_, ((st0.trans st1').trans st2).trans st3, hsz2, h2Idx, h2Lim,
        hpres2 sBase hIBase.symm ht0Base, h2Tgt, hpres2⟩
      by_cases hlt : iC + 1 < getSlotD hiC sLim
      · simp [iC, hlt, UInt32.toNat_toUSize, hBackEq]
      · simp [iC, hlt, hpc4]

/-- Soundness of `checkScanU32ShlEqAt` + `execScanU32ShlEqHi` (`<= std3`). -/
public theorem checkScanU32ShlEqAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU32ShlEqAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkScanU32ShlEqAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · rename_i d1 hf1; simp only [Option.some.injEq] at hchk; subst d1
      exact checkScanU32ShlEqForm1_sound hwf hcode hsz hhi hns hbank hpc hf1 hexec
    · rename_i hnf1; clear hnf1
      split at hchk
      · rename_i d2 hf2; simp only [Option.some.injEq] at hchk; subst d2
        exact checkScanU32ShlEqForm2_sound hwf hcode hsz hhi hns hbank hpc hf2 hexec
      · rename_i hnf2; clear hnf2
        split at hchk
        · rename_i d3 hf3; simp only [Option.some.injEq] at hchk; subst d3
          exact checkScanU32AndNzAt_sound hwf hcode hsz hhi hns hbank hpc hf3 hexec
        · rename_i hnf3; clear hnf3
          exact checkScanU32NeSentAt_sound hwf hcode hsz hhi hns hbank hpc hchk hexec

/-! ## 5. Mode C (`u32_u32_count`) Soundness -/

public theorem checkIndU32U32CountAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32U32CountAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U32CountHi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndU32U32CountAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 4 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 4 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst4 : st + 4 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i t0 a0 b0 t1 sBase1 t0' t1' sBound hitPc sIdx sLim backPc1 hs0 hs1 hs2 hs3
    split at hchk <;> try cases hchk
    rename_i sOff1 hmO1
    split at hchk; rotate_left; cases hchk
    rename_i hHdrC
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrC
    rcases hHdrC with ⟨⟨⟨heq0, heq1⟩, hBk1⟩, hHitLe⟩; subst t0'; subst t1'
    split at hchk; rotate_left; cases hchk
    rename_i hHit6
    split at hchk <;> try cases hchk
    rename_i t2 a2 b2 t3 sBase2 t2' t4 t3' imm sh4 t5 sAcc5 maskAcc sAcc t4' t5' sAcc6
      sIdx2 sLim2 backPc2 hh0 hh1 hh2 hh3 hh4 hh5
    split at hchk <;> try cases hchk
    rename_i sOff2 hmO2
    split at hchk; rotate_left; cases hchk
    rename_i hcond
    simp only [Option.some.injEq] at hchk; subst hchk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, indSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨hBk2, hSLvSz⟩, hHLvSz⟩
    rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨heq2, heq3⟩, heq4⟩, heq5⟩, heqA5⟩, heqA6⟩, heqI2⟩, heqL2⟩
    subst t2'; subst t3'; subst t4'; subst t5'; subst sAcc5; subst sAcc6; subst sIdx2; subst sLim2
    rcases hBds with ⟨⟨hIdxLt, hLimLt, hB1Lt, hO1Lt, hBndLt, hB2Lt, hO2Lt, hAccLt⟩,
      ht0Lt, ht1Lt, ht2Lt, ht3Lt, ht4Lt, ht5Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨hILim, hIAcc⟩, hLimAcc⟩,
      ⟨hIB1, hIO1, hIBnd, hIB2, hIO2⟩⟩, ⟨hAB1, hAO1, hABnd, hAB2, hAO2⟩⟩, ht54⟩,
      ⟨ht0I, ht0L, ht0B1, ht0O1, ht0Bnd, ht0B2, ht0O2, ht0A⟩,
      ⟨ht1I, ht1L, ht1B1, ht1O1, ht1Bnd, ht1B2, ht1O2, ht1A⟩,
      ⟨ht2I, ht2L, ht2B1, ht2O1, ht2Bnd, ht2B2, ht2O2, ht2A⟩,
      ⟨ht3I, ht3L, ht3B1, ht3O1, ht3Bnd, ht3B2, ht3O2, ht3A⟩,
      ⟨ht4I, ht4L, ht4B1, ht4O1, ht4Bnd, ht4B2, ht4O2, ht4A⟩,
      ⟨ht5I, ht5L, ht5B1, ht5O1, ht5Bnd, ht5B2, ht5O2, ht5A⟩⟩
    rcases hDead with ⟨⟨ht0S, ht0H⟩, ⟨ht1S, ht1H⟩, ⟨ht2S, ht2H⟩, ⟨ht3S, ht3H⟩,
      ⟨ht4S, ht4H⟩, ⟨ht5S, ht5H⟩⟩
    have okIdx := indOk hns hIdxLt
    have okLim := indOk hns hLimLt
    have okB1 := indOk hns hB1Lt
    have okO1 := indOk hns hO1Lt
    have okBnd := indOk hns hBndLt
    have okB2 := indOk hns hB2Lt
    have okO2 := indOk hns hO2Lt
    have okAcc := indOk hns hAccLt
    unfold execIndU32U32CountHi at hexec; dsimp only at hexec
    simp only [hsz, okIdx, okLim, okB1, okO1, okBnd, okB2, okO2, okAcc, ↓reduceDIte] at hexec
    cases hcore : indU32U32CountCore (Frame.get hi sBase1 okB1 hhi) (Frame.get hi sOff1 okO1 hhi)
        (Frame.get hi sBound okBnd hhi) (Frame.get hi sBase2 okB2 hhi) (Frame.get hi sOff2 okO2 hhi)
        imm maskAcc (Frame.get hi sLim okLim hhi) mem hsz
        (Frame.get hi sIdx okIdx hhi) (Frame.get hi sAcc okAcc hhi) with
    | none => rw [hcore] at hexec; cases hexec
    | some res =>
      obtain ⟨lastHit, iF, accF⟩ := res
      rw [hcore] at hexec; simp only [KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl⟩ := hexec
      -- Induction on `n ≥ lim.toNat - i.toNat`
      have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase1 = getSlotD hi sBase1 →
          getSlotD hiC sOff1 = getSlotD hi sOff1 → getSlotD hiC sBound = getSlotD hi sBound →
          getSlotD hiC sBase2 = getSlotD hi sBase2 → getSlotD hiC sOff2 = getSlotD hi sOff2 →
          (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat ≤ n →
          ∀ (hitR : Bool) (iR accR : UInt64),
          indU32U32CountCore (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
            (getSlotD hi sBase2) (getSlotD hi sOff2) imm maskAcc (getSlotD hi sLim) mem hsz
            (getSlotD hiC sIdx) (getSlotD hiC sAcc) = some (hitR, iR, accR) →
          ∃ pcEnd hiEnd,
            pcEnd.toNat = fn.entry.toNat +
              (if hitR then hitPc.toNat - fn.entry.toNat + 6 else st + 4) ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sIdx = iR ∧ getSlotD hiEnd sAcc = accR ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
              s ≠ t4 → s ≠ t5 → getSlotD hiEnd s = getSlotD hiC s) := by
        intro n; refine Nat.strongRecOn n fun n ih => by
          intro pcC hiC hszC hpcC hLC hB1C hO1C hBndC hB2C hO2C hle hitR iR accR hrun
          have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
          conv at hrun => lhs; unfold indU32U32CountCore
          dsimp only at hrun; split at hrun; rotate_left; cases hrun; rename_i h1
          have ok0 := slotOk_of_lt hnsC ht0Lt; have okIC := slotOk_of_lt hnsC hIdxLt
          have okO1C := slotOk_of_lt hnsC hO1Lt
          have okA0 : Frame.SlotOk hiC a0 := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB0 : Frame.SlotOk hiC b0 := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hs0 hpcC (by omega) hsz hhiC ok0 okA0 okB0
          have hAdd0 : getSlotD hiC a0 + getSlotD hiC b0 = getSlotD hi sOff1 +
            getSlotD hiC sIdx := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [hO1C, UInt64.add_comm]
            · rw [hO1C]
          rw [hAdd0] at st0
          let hi1 := Frame.set hiC t0 (getSlotD hi sOff1 + getSlotD hiC sIdx) ok0 hhiC
          have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
          have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
          have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
          have ok1 := slotOk_of_lt hns1 ht1Lt
          have hB1_1 : getSlotD hi1 sBase1 = getSlotD hi sBase1 := by
            rw [getSlotD_set_ne ok0 hhiC ht0B1, hB1C]
          have hfit1 : (indU32Addr (getSlotD hi1 sBase1) (getSlotD hi1 t0)).toUSize.toNat + 3 <
              mem.size := by rw [hB1_1, getSlotD_set_same ok0 hhiC]; exact indAddr4Ok_lt hsz h1
          obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hs1 hpc1 (by omega) hsz hhi1 ok1
            (slotOk_of_lt hns1 hB1Lt) (slotOk_of_lt hns1 ht0Lt) hfit1
          let c := ld4 mem (indU32Addr (getSlotD hi sBase1)
            (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz
          have hld1Eq : ld4 mem (indU32Addr (getSlotD hi1 sBase1) (getSlotD hi1 t0)).toUSize
              hfit1 hsz = c := ld4_off_congr (by rw [hB1_1, getSlotD_set_same ok0 hhiC]) hfit1 _
          rw [hld1Eq] at st1
          let hi2 := Frame.set hi1 t1 c ok1 hhi1
          have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
          have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
          have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
          obtain ⟨st2, hpc3⟩ := ind_step_jult hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 ht1Lt) (slotOk_of_lt hns2 hBndLt)
          have h2_1 : getSlotD hi2 t1 = c := getSlotD_set_same ok1 hhi1
          have h2_Bnd : getSlotD hi2 sBound = getSlotD hi sBound := by
            rw [getSlotD_set_ne ok1 hhi1 ht1Bnd, getSlotD_set_ne ok0 hhiC ht0Bnd, hBndC]
          rw [h2_1, h2_Bnd] at st2
          have hpres2 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hi2 s = getSlotD hiC s :=
            fun s h0 h1' => by rw [getSlotD_set_ne ok1 hhi1 h1', getSlotD_set_ne ok0 hhiC h0]
          by_cases hcLt : c < getSlotD hi sBound
          · simp only [hcLt, ↓reduceIte] at st2
            have hcLt' : ld4 mem (indU32Addr (getSlotD hi sBase1)
                (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
                getSlotD hi sBound := hcLt
            simp only [hcLt', ↓reduceIte] at hrun
            by_cases h2 : indAddr4Ok mem.size.toUInt64
                (indU32Addr (getSlotD hi sBase2) (getSlotD hi sOff2 + c)) = true
            rotate_left
            · have h2' : ¬(indAddr4Ok mem.size.toUInt64 (indU32Addr (getSlotD hi sBase2)
                  (getSlotD hi sOff2 + ld4 mem (indU32Addr (getSlotD hi sBase1)
                    (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz)) =
                  true) := h2
              simp only [h2'] at hrun; cases hrun
            have h2' : indAddr4Ok mem.size.toUInt64 (indU32Addr (getSlotD hi sBase2)
                (getSlotD hi sOff2 + ld4 mem (indU32Addr (getSlotD hi sBase1)
                  (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz)) =
                true := h2
            simp only [h2', ↓reduceDIte] at hrun
            by_cases hnw : getSlotD hiC sIdx < 0xffffffffffffffff
            rotate_left
            · simp only [hnw, ↓reduceDIte] at hrun; cases hrun
            simp only [hnw, ↓reduceDIte] at hrun
            have hpcHit : hitPc.toUSize.toNat = fn.entry.toNat +
              (hitPc.toNat - fn.entry.toNat) := by
              rw [UInt32.toNat_toUSize]; omega
            have ok2_2 := slotOk_of_lt hns2 ht2Lt; have ok1_2 := slotOk_of_lt hns2 ht1Lt
            have okO2_2 := slotOk_of_lt hns2 hO2Lt
            have okA2 : Frame.SlotOk hi2 a2 := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
            have okB2 : Frame.SlotOk hi2 b2 := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
            obtain ⟨sth0, hpcH1⟩ := ind_step_addM hwf hcode hh0 hpcHit (by omega) hsz hhi2
              ok2_2 okA2 okB2
            have h2_O2 : getSlotD hi2 sOff2 = getSlotD hi sOff2 :=
              (hpres2 sOff2 ht0O2 ht1O2).trans hO2C
            have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = getSlotD hi sOff2 + c := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
              · rw [h2_1, h2_O2, UInt64.add_comm]
              · rw [h2_1, h2_O2]
            rw [hAdd2] at sth0
            let hi3 := Frame.set hi2 t2 (getSlotD hi sOff2 + c) ok2_2 hhi2
            have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
            have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
            have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
            have ok3_3 := slotOk_of_lt hns3 ht3Lt
            have h3_B2 : getSlotD hi3 sBase2 = getSlotD hi sBase2 := by
              rw [getSlotD_set_ne ok2_2 hhi2 ht2B2, hpres2 sBase2 ht0B2 ht1B2, hB2C]
            have hfit2 : (indU32Addr (getSlotD hi3 sBase2) (getSlotD hi3 t2)).toUSize.toNat + 3 <
                mem.size := by rw [h3_B2, getSlotD_set_same ok2_2 hhi2]; exact indAddr4Ok_lt hsz h2
            obtain ⟨sth1, hpcH2⟩ := ind_step_ld4x hwf hcode hh1 hpcH1 (by omega) hsz hhi3 ok3_3
              (slotOk_of_lt hns3 hB2Lt) (slotOk_of_lt hns3 ht2Lt) hfit2
            let w := ld4 mem (indU32Addr (getSlotD hi sBase2) (getSlotD hi sOff2 + c)).toUSize
              (indAddr4Ok_lt hsz h2) hsz
            rw [ld4_off_congr (by rw [h3_B2, getSlotD_set_same ok2_2 hhi2]) hfit2
              (indAddr4Ok_lt hsz h2)] at sth1
            let hi4 := Frame.set hi3 t3 w ok3_3 hhi3
            have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
            have hhi4 : hi4.size < USize.size := by rw [hsz4]; exact hhi
            have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
            have ok4_4 := slotOk_of_lt hns4 ht4Lt
            obtain ⟨sth2, hpcH3⟩ := ind_step_cmpI hwf hcode hh2 hpcH2 (by omega) hsz hhi4
              ok4_4 (slotOk_of_lt hns4 ht3Lt)
            rw [getSlotD_set_same ok3_3 hhi3, ind_vmEvalCmp_eq0] at sth2
            let cmpV := if w == imm then (1 : UInt64) else 0
            let hi5 := Frame.set hi4 t4 cmpV ok4_4 hhi4
            have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
            have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
            have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
            have ok5_5 := slotOk_of_lt hns5 ht5Lt
            obtain ⟨sth3, hpcH4⟩ := ind_step_addI hwf hcode hh3 hpcH3 (by omega) hsz hhi5
              ok5_5 (slotOk_of_lt hns5 hAccLt)
            have h5_Acc : getSlotD hi5 sAcc = getSlotD hiC sAcc := by
              rw [getSlotD_set_ne ok4_4 hhi4 ht4A, getSlotD_set_ne ok3_3 hhi3 ht3A,
                getSlotD_set_ne ok2_2 hhi2 ht2A, hpres2 sAcc ht0A ht1A]
            rw [h5_Acc] at sth3
            let hi6 := Frame.set hi5 t5 ((getSlotD hiC sAcc + 1) &&& maskAcc) ok5_5 hhi5
            have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
            have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
            have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
            have okAcc_6 := slotOk_of_lt hns6 hAccLt
            obtain ⟨sth4, hpcH5⟩ := ind_step_select hwf hcode hh4 hpcH4 (by omega) hsz hhi6
              okAcc_6 (slotOk_of_lt hns6 ht4Lt) (slotOk_of_lt hns6 ht5Lt) okAcc_6
            have h6_4 : getSlotD hi6 t4 = cmpV := by
              rw [getSlotD_set_ne ok5_5 hhi5 ht54.symm, getSlotD_set_same ok4_4 hhi4]
            have h6_Acc : getSlotD hi6 sAcc = getSlotD hiC sAcc := by
              rw [getSlotD_set_ne ok5_5 hhi5 ht5A, h5_Acc]
            have hSelV : (if getSlotD hi6 t4 != 0 then getSlotD hi6 t5 else getSlotD hi6 sAcc) =
                if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc := by
              rw [h6_4, getSlotD_set_same ok5_5 hhi5, h6_Acc]
              dsimp only [cmpV]; by_cases h : (w == imm) = true <;> simp [h]
            rw [hSelV] at sth4
            let acc1 := if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc
            let hi7 := Frame.set hi6 sAcc acc1 okAcc_6 hhi6
            have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
            have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
            have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
            have okIdx_7 := slotOk_of_lt hns7 hIdxLt
            obtain ⟨sth5, hpcH6⟩ := ind_step_incjlt hwf hcode hh5 hpcH5 (by omega) hsz hhi7
              okIdx_7 (slotOk_of_lt hns7 hLimLt) hILim
            have hpres7 : ∀ s : Slot, s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
                s ≠ t4 → s ≠ t5 → getSlotD hi7 s = getSlotD hiC s :=
              fun s hA h0 h1' h2' h3 h4 h5 => by
                rw [getSlotD_set_ne okAcc_6 hhi6 hA, getSlotD_set_ne ok5_5 hhi5 h5,
                  getSlotD_set_ne ok4_4 hhi4 h4, getSlotD_set_ne ok3_3 hhi3 h3,
                  getSlotD_set_ne ok2_2 hhi2 h2', hpres2 s h0 h1']
            have h7Idx := hpres7 sIdx hIAcc ht0I ht1I ht2I ht3I ht4I ht5I
            have h7Lim := (hpres7 sLim hLimAcc ht0L ht1L ht2L ht3L ht4L ht5L).trans hLC
            rw [h7Idx, h7Lim] at sth5
            let hi8 := Frame.set hi7 sIdx (getSlotD hiC sIdx + 1) okIdx_7 hhi7
            have hsz8 : hi8.size = hi.size := (Frame.set_size ..).trans hsz7
            have h8Idx : getSlotD hi8 sIdx = getSlotD hiC sIdx + 1 := getSlotD_set_same okIdx_7 hhi7
            have h8Acc : getSlotD hi8 sAcc = acc1 := by
              rw [getSlotD_set_ne okIdx_7 hhi7 hIAcc.symm, getSlotD_set_same okAcc_6 hhi6]
            have hpres8 : ∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
                s ≠ t4 → s ≠ t5 → getSlotD hi8 s = getSlotD hiC s :=
              fun s hI hA h0 h1' h2' h3 h4 h5 => by
                rw [getSlotD_set_ne okIdx_7 hhi7 hI, hpres7 s hA h0 h1' h2' h3 h4 h5]
            have hAllHit : LocalSteps P pcC hiC mem
                (if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc2.toUSize
                 else hitPc.toUSize + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem :=
              (((((((st0.trans st1).trans st2).trans sth0).trans sth1).trans sth2).trans
                sth3).trans sth4).trans sth5
            by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
            · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at hAllHit
              have hinc : (getSlotD hiC sIdx + 1).toNat = (getSlotD hiC sIdx).toNat + 1 := by
                have : (getSlotD hiC sIdx).toNat < 0xffffffffffffffff := hnw
                rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hltN : (getSlotD hiC sIdx + 1).toNat < (getSlotD hi sLim).toNat := hlt1
              obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hIE, hAE, hPE⟩ :=
                ih ((getSlotD hi sLim).toNat - (getSlotD hiC sIdx + 1).toNat) (by omega)
                  backPc2.toUSize hi8 hsz8 (by rw [UInt32.toNat_toUSize, hBk2])
                  ((hpres8 sLim hILim.symm hLimAcc ht0L ht1L ht2L ht3L ht4L ht5L).trans hLC)
                  ((hpres8 sBase1 hIB1 hAB1 ht0B1 ht1B1 ht2B1 ht3B1 ht4B1 ht5B1).trans hB1C)
                  ((hpres8 sOff1 hIO1 hAO1 ht0O1 ht1O1 ht2O1 ht3O1 ht4O1 ht5O1).trans hO1C)
                  ((hpres8 sBound hIBnd hABnd ht0Bnd ht1Bnd ht2Bnd ht3Bnd ht4Bnd ht5Bnd).trans
                    hBndC)
                  ((hpres8 sBase2 hIB2 hAB2 ht0B2 ht1B2 ht2B2 ht3B2 ht4B2 ht5B2).trans hB2C)
                  ((hpres8 sOff2 hIO2 hAO2 ht0O2 ht1O2 ht2O2 ht3O2 ht4O2 ht5O2).trans hO2C)
                  (by rw [h8Idx]; exact Nat.le_refl _) hitR iR accR (by rwa [h8Idx, h8Acc])
              exact ⟨pcE, hiE, hpcE, hAllHit.trans hstRest, hszE, hIE, hAE,
                fun s hI hA h0 h1' h2' h3 h4 h5 =>
                  (hPE s hI hA h0 h1' h2' h3 h4 h5).trans (hpres8 s hI hA h0 h1' h2' h3 h4 h5)⟩
            · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
              simp only [hlt1, ↓reduceIte] at hAllHit; obtain ⟨rfl, rfl, rfl⟩ := hrun
              exact ⟨hitPc.toUSize + 1 + 1 + 1 + 1 + 1 + 1, hi8, hpcH6, hAllHit, hsz8,
                h8Idx, h8Acc, hpres8⟩
          · simp only [hcLt, ↓reduceIte] at st2
            have hcLt' : ¬(ld4 mem (indU32Addr (getSlotD hi sBase1)
                (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
                getSlotD hi sBound) := hcLt
            simp only [hcLt', ↓reduceIte] at hrun
            by_cases hnw : getSlotD hiC sIdx < 0xffffffffffffffff
            rotate_left
            · simp only [hnw, ↓reduceDIte] at hrun; cases hrun
            simp only [hnw, ↓reduceDIte] at hrun
            have okIdx_2 := slotOk_of_lt hns2 hIdxLt
            obtain ⟨st3, hpc4⟩ := ind_step_incjlt hwf hcode hs3 hpc3 (by omega) hsz hhi2
              okIdx_2 (slotOk_of_lt hns2 hLimLt) hILim
            have h2Idx := hpres2 sIdx ht0I ht1I
            have h2Lim := (hpres2 sLim ht0L ht1L).trans hLC
            rw [h2Idx, h2Lim] at st3
            let hi3 := Frame.set hi2 sIdx (getSlotD hiC sIdx + 1) okIdx_2 hhi2
            have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
            have h3Idx : getSlotD hi3 sIdx = getSlotD hiC sIdx + 1 := getSlotD_set_same okIdx_2 hhi2
            have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hi3 s =
              getSlotD hiC s :=
              fun s hI h0 h1' => by rw [getSlotD_set_ne okIdx_2 hhi2 hI, hpres2 s h0 h1']
            have h3Acc : getSlotD hi3 sAcc = getSlotD hiC sAcc :=
              hpres3 sAcc hIAcc.symm ht0A ht1A
            by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
            · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at st3
              have hinc : (getSlotD hiC sIdx + 1).toNat = (getSlotD hiC sIdx).toNat + 1 := by
                have : (getSlotD hiC sIdx).toNat < 0xffffffffffffffff := hnw
                rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hltN : (getSlotD hiC sIdx + 1).toNat < (getSlotD hi sLim).toNat := hlt1
              obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hIE, hAE, hPE⟩ :=
                ih ((getSlotD hi sLim).toNat - (getSlotD hiC sIdx + 1).toNat) (by omega)
                  backPc1.toUSize hi3 hsz3 (by rw [UInt32.toNat_toUSize, hBk1])
                  ((hpres3 sLim hILim.symm ht0L ht1L).trans hLC)
                  ((hpres3 sBase1 hIB1 ht0B1 ht1B1).trans hB1C)
                  ((hpres3 sOff1 hIO1 ht0O1 ht1O1).trans hO1C)
                  ((hpres3 sBound hIBnd ht0Bnd ht1Bnd).trans hBndC)
                  ((hpres3 sBase2 hIB2 ht0B2 ht1B2).trans hB2C)
                  ((hpres3 sOff2 hIO2 ht0O2 ht1O2).trans hO2C)
                  (by rw [h3Idx]; exact Nat.le_refl _) hitR iR accR (by rwa [h3Idx, h3Acc])
              exact ⟨pcE, hiE, hpcE, (((st0.trans st1).trans st2).trans st3).trans hstRest,
                hszE, hIE, hAE, fun s hI hA h0 h1' h2' h3 h4 h5 =>
                  (hPE s hI hA h0 h1' h2' h3 h4 h5).trans (hpres3 s hI h0 h1')⟩
            · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
              simp only [hlt1, ↓reduceIte] at st3; obtain ⟨rfl, rfl, rfl⟩ := hrun
              exact ⟨pcC + 1 + 1 + 1 + 1, hi3, hpc4, ((st0.trans st1).trans st2).trans st3,
                hsz3, h3Idx, h3Acc, fun s hI _ h0 h1' _ _ _ _ => hpres3 s hI h0 h1'⟩
      have hcore' : indU32U32CountCore (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
          (getSlotD hi sBase2) (getSlotD hi sOff2) imm maskAcc (getSlotD hi sLim) mem hsz
          (getSlotD hi sIdx) (getSlotD hi sAcc) = some (lastHit, iF, accF) := by
        simpa [getSlotD_eq okB1 hhi, getSlotD_eq okO1 hhi, getSlotD_eq okBnd hhi,
          getSlotD_eq okB2 hhi, getSlotD_eq okO2 hhi, getSlotD_eq okLim hhi,
          getSlotD_eq okIdx hhi, getSlotD_eq okAcc hhi] using hcore
      obtain ⟨pcE, hiE, hpcE, hstE, hszE, hIE, hAE, hPE⟩ :=
        hloop ((getSlotD hi sLim).toNat - (getSlotD hi sIdx).toNat) pc hi rfl hpc
          rfl rfl rfl rfl rfl rfl (Nat.le_refl _) lastHit iF accF hcore'
      let r1 := indSetSz hi.size hhi hi rfl sIdx iF okIdx
      let r2 := indSetSz hi.size hhi r1.1 r1.2 sAcc accF okAcc
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD (by cases lastHit <;> assumption)
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s _ hlv => ?_⟩
      by_cases hA : s = sAcc
      · subst hA; rw [hAE]; dsimp only [r2, indSetSz]; exact (getSlotD_set_same _ _).symm
      · dsimp only [r2, indSetSz]; rw [getSlotD_set_ne _ _ hA]
        by_cases hI : s = sIdx
        · subst hI; rw [hIE]; exact (getSlotD_set_same okIdx hhi).symm
        · rw [getSlotD_set_ne okIdx hhi hI]
          have neD : ∀ t : Slot,
              ((liveIn.getD (st + 4) #[]).getD t.toNat false = false ∧
               (liveIn.getD (hitPc.toNat - fn.entry.toNat + 6) #[]).getD t.toNat false = false) →
              s ≠ t := fun t ⟨hS, hH⟩ heq => by
            subst heq; cases lastHit
            · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; rw [hS] at hlv; cases hlv
            · simp only [↓reduceIte] at hlv; rw [hH] at hlv; cases hlv
          exact hPE s hI hA (neD t0 ⟨ht0S, ht0H⟩) (neD t1 ⟨ht1S, ht1H⟩) (neD t2 ⟨ht2S, ht2H⟩)
            (neD t3 ⟨ht3S, ht3H⟩) (neD t4 ⟨ht4S, ht4H⟩) (neD t5 ⟨ht5S, ht5H⟩)


private theorem indWatchCountHiFast_props (sIdx sCnt : Slot) (hne : sIdx ≠ sCnt)
    (base maskBit maskCnt lim : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (hi : ByteArray) (hhi : hi.size < USize.size)
    (hsIdx : Frame.SlotOk hi sIdx) (hsCnt : Frame.SlotOk hi sCnt) (i cnt : UInt64) :
    let hi' := indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx
      hsCnt i cnt
    hi'.size = hi.size ∧
    ∀ s : Slot, s ≠ sIdx → s ≠ sCnt → getSlotD hi' s = getSlotD hi s := by
  unfold indWatchCountHiFast
  split
  · exact indWatchCountHiFast_props sIdx sCnt hne base maskBit maskCnt lim mem hsz hfit hi hhi
      hsIdx hsCnt _ _
  · have hsz1 := Frame.set_size hi sIdx i hsIdx hhi
    refine ⟨(Frame.set_size ..).trans hsz1, fun s h1 h2 => ?_⟩
    rw [getSlotD_set_ne _ (hsz1 ▸ hhi) h2, getSlotD_set_ne hsIdx hhi h1]
termination_by lim.toNat - i.toNat
decreasing_by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : i.toNat < lim.toNat := by assumption
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (i + 2).toNat = i.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  split <;> omega

private theorem indWatchCountHiFast_step (sIdx sCnt : Slot) (base maskBit maskCnt lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (hi : ByteArray) (hhi : hi.size < USize.size) (hsIdx : Frame.SlotOk hi sIdx)
    (hsCnt : Frame.SlotOk hi sCnt) (i cnt : UInt64) (hlt : i < lim) :
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i cnt =
      indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt
        (if (w &&& maskBit) != 0 then i + 1 else i + 2) ((cnt + 1) &&& maskCnt) := by
  dsimp only; conv => lhs; unfold indWatchCountHiFast
  simp only [hlt, ↓reduceDIte]

private theorem indWatchCountHiFast_done (sIdx sCnt : Slot) (base maskBit maskCnt lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (hi : ByteArray) (hhi : hi.size < USize.size) (hsIdx : Frame.SlotOk hi sIdx)
    (hsCnt : Frame.SlotOk hi sCnt) (i cnt : UInt64) (hnlt : ¬ i < lim) :
    have hsz1 : (Frame.set hi sIdx i hsIdx hhi).size = hi.size := Frame.set_size ..
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i cnt =
      Frame.set (Frame.set hi sIdx i hsIdx hhi) sCnt cnt
        (by unfold Frame.SlotOk; rw [hsz1]; exact hsCnt) (hsz1 ▸ hhi) := by
  unfold indWatchCountHiFast; simp only [hnlt, ↓reduceDIte]

public theorem checkIndWatchCountAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {wc : IndWatchCountDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndWatchCountAt fn slice liveIn st = some wc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + wc.headerOff)
    (hexec : execIndWatchCountHi wc hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode : IndCode P fn slice := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  rcases wc with ⟨sIdx, sLim, sBase, sCnt, maskBit, maskCnt, headerOff, exitOff⟩
  obtain ⟨t0, t1, t2, t3, t4, sh, backPc, hHdr, hEx, hst8, hBackEq, hExSz,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hBds, hDisj, hDead⟩ := checkIndWatchCountAt_spec hchk
  dsimp only at hHdr hEx hBds hDisj hDead hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
  subst headerOff; subst exitOff
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true, indSlotNotIn, Bool.not_eq_true'] at hBds hDisj hDead
  rcases hBds with ⟨hIdxLt, hLimLt, hBaseLt, hCntLt, ht0Lt, ht1Lt, ht2Lt, ht3Lt, ht4Lt⟩
  rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILim, hIBase⟩, hICnt⟩, hLimBase⟩, hLimCnt⟩, hBaseCnt⟩,
    ⟨ht0I, ht0L, ht0B, ht0C⟩⟩, ⟨ht1I, ht1L, ht1B, ht1C⟩⟩, ⟨ht2I, ht2L, ht2B, ht2C⟩⟩,
    ⟨ht3I, ht3L, ht3B, ht3C⟩⟩, ht32⟩, ht42⟩, ht43⟩, ht4L⟩, ht4B⟩, ht4C⟩
  rcases hDead with ⟨⟨⟨⟨ht0D, ht1D⟩, ht2D⟩, ht3D⟩, ht4D⟩
  unfold execIndWatchCountHi at hexec; dsimp only at hexec
  have okIdx := indOk hns hIdxLt; have okLim := indOk hns hLimLt
  have okBase := indOk hns hBaseLt; have okCnt := indOk hns hCntLt
  simp only [hsz, okIdx, okLim, okBase, okCnt, ↓reduceDIte] at hexec
  split at hexec; rotate_left; cases hexec; rename_i hrg
  simp only [KernelLinOut.ok.injEq] at hexec; rcases hexec with ⟨rfl, rfl, rfl⟩
  have hrgP : Frame.get hi sIdx okIdx hhi < Frame.get hi sLim okLim hhi ∧
      Frame.get hi sBase okBase hhi ≤ mem.size.toUInt64 ∧
      Frame.get hi sLim okLim hhi ≤
        ((mem.size.toUInt64 - Frame.get hi sBase okBase hhi) >>> 2) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg; exact ⟨hrg.1.1, hrg.1.2, hrg.2⟩
  let base := Frame.get hi sBase okBase hhi; let lim := Frame.get hi sLim okLim hhi
  have hfit : base.toNat + lim.toNat * 4 ≤ mem.size :=
    indWatchRange4_fit hsz (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hrgP.2.1, hrgP.2.2⟩)
  have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (i cnt : UInt64),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sIdx = i → getSlotD hiC sCnt = cnt →
      getSlotD hiC sLim = lim → getSlotD hiC sBase = base →
      i < lim → lim.toNat - i.toNat ≤ n →
      let hiOut := indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
        okIdx okCnt i cnt
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + (st + 8) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        getSlotD hiEnd sIdx = getSlotD hiOut sIdx ∧ getSlotD hiEnd sCnt = getSlotD hiOut sCnt ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sCnt → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 →
          getSlotD hiEnd s = getSlotD hiC s) := by
    intro n; induction n with
    | zero => intro _ _ i _ _ _ _ _ _ _ hlt hle; have : i.toNat < lim.toNat := hlt; omega
    | succ m ih =>
      intro pcC hiC i cnt hszC hpcC hIC hCC hLC hBC hltC hle
      have ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
      have hfitC : (indU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
          mem.size := by rw [hBC, hIC]; exact indWatchAddr4_ok hfit hsz hltC
      obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
        (indOk hnsC ht0Lt) (indOk hnsC hBaseLt) (indOk hnsC hIdxLt) hfitC
      let hi1 := Frame.set hiC t0 (ld4 mem (indU32Addr (getSlotD hiC sBase)
        (getSlotD hiC sIdx)).toUSize hfitC hsz) (indOk hnsC ht0Lt) hhiC
      have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
      have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
      obtain ⟨st1, hpc2⟩ := ind_step_andI hwf hcode hs1 hpc1 (by omega) hsz hhi1
        (indOk hns1 ht1Lt) (indOk hns1 ht0Lt)
      let hi2 := Frame.set hi1 t1 (getSlotD hi1 t0 &&& maskBit) (indOk hns1 ht1Lt) hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
      obtain ⟨st2, hpc3⟩ := ind_step_cmpI_ne0 hwf hcode hs2 hpc2 (by omega) hsz hhi2
        (indOk hns2 ht2Lt) (indOk hns2 ht1Lt)
      let hi3 := Frame.set hi2 t2 (if getSlotD hi2 t1 != 0 then 1 else 0) (indOk hns2 ht2Lt) hhi2
      have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
      have ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
      obtain ⟨st3, hpc4⟩ := ind_step_addI hwf hcode hs3 hpc3 (by omega) hsz hhi3
        (indOk hns3 ht3Lt) (indOk hns3 hIdxLt)
      let hi4 := Frame.set hi3 t3 ((getSlotD hi3 sIdx + 1) &&& 0xffffffffffffffff)
        (indOk hns3 ht3Lt) hhi3
      have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
      have ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
      obtain ⟨st4, hpc5⟩ := ind_step_addI hwf hcode hs4 hpc4 (by omega) hsz hhi4
        (indOk hns4 ht4Lt) (indOk hns4 hIdxLt)
      let hi5 := Frame.set hi4 t4 ((getSlotD hi4 sIdx + 2) &&& 0xffffffffffffffff)
        (indOk hns4 ht4Lt) hhi4
      have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
      have ⟨hhi5, hns5⟩ := indMeta hsz5 hhi hns
      obtain ⟨st5, hpc6⟩ := ind_step_select hwf hcode hs5 hpc5 (by omega) hsz hhi5
        (indOk hns5 hIdxLt) (indOk hns5 ht2Lt) (indOk hns5 ht3Lt) (indOk hns5 ht4Lt)
      let hi6 := Frame.set hi5 sIdx (if getSlotD hi5 t2 != 0 then getSlotD hi5 t3 else
        getSlotD hi5 t4) (indOk hns5 hIdxLt) hhi5
      have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
      have ⟨hhi6, hns6⟩ := indMeta hsz6 hhi hns
      obtain ⟨st6, hpc7⟩ := ind_step_addI hwf hcode hs6 hpc6 (by omega) hsz hhi6
        (indOk hns6 hCntLt) (indOk hns6 hCntLt)
      let hi7 := Frame.set hi6 sCnt ((getSlotD hi6 sCnt + 1) &&& maskCnt) (indOk hns6 hCntLt) hhi6
      have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
      have ⟨hhi7, hns7⟩ := indMeta hsz7 hhi hns
      obtain ⟨st7, hpc8⟩ := sc_step_jult hwf hcode hs7 hpc7 (by omega) hsz hhi7
        (indOk hns7 hIdxLt) (indOk hns7 hLimLt)
      let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hltC) hsz
      let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2
      let cnt' := (cnt + 1) &&& maskCnt
      have hwEq : ld4 mem (indU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize hfitC hsz =
          w := ld4_off_congr (by rw [hBC, hIC]) hfitC (indWatchAddr4_ok hfit hsz hltC)
      have h3Idx : getSlotD hi3 sIdx = i := by
        dsimp only [hi3, hi2, hi1]
        rw [getSlotD_set_ne (indOk hns2 ht2Lt) hhi2 ht2I,
          getSlotD_set_ne (indOk hns1 ht1Lt) hhi1 ht1I,
          getSlotD_set_ne (indOk hnsC ht0Lt) hhiC ht0I, hIC]
      have h4Idx : getSlotD hi4 sIdx = i := by
        dsimp only [hi4]; rw [getSlotD_set_ne (indOk hns3 ht3Lt) hhi3 ht3I, h3Idx]
      have h5t2 : (getSlotD hi5 t2 != 0) = ((w &&& maskBit) != 0) := by
        dsimp only [hi5, hi4, hi3, hi2, hi1]
        rw [getSlotD_set_ne (indOk hns4 ht4Lt) hhi4 ht42.symm,
          getSlotD_set_ne (indOk hns3 ht3Lt) hhi3 ht32.symm,
          getSlotD_set_same (indOk hns2 ht2Lt) hhi2,
          getSlotD_set_same (indOk hns1 ht1Lt) hhi1,
          getSlotD_set_same (indOk hnsC ht0Lt) hhiC, hwEq]
        by_cases hb : ((w &&& maskBit) != 0) = true <;> simp [hb]
      have h5t3 : getSlotD hi5 t3 = i + 1 := by
        dsimp only [hi5, hi4]
        rw [getSlotD_set_ne (indOk hns4 ht4Lt) hhi4 ht43.symm,
          getSlotD_set_same (indOk hns3 ht3Lt) hhi3, h3Idx, ind_u64_and_allOnes]
      have h5t4 : getSlotD hi5 t4 = i + 2 := by
        dsimp only [hi5]; rw [getSlotD_set_same (indOk hns4 ht4Lt) hhi4, h4Idx, ind_u64_and_allOnes]
      have h6Idx : getSlotD hi6 sIdx = i' := by
        dsimp only [hi6]; rw [getSlotD_set_same (indOk hns5 hIdxLt) hhi5, h5t2, h5t3, h5t4]
      have h6Cnt : getSlotD hi6 sCnt = cnt := by
        dsimp only [hi6, hi5, hi4, hi3, hi2, hi1]
        rw [getSlotD_set_ne (indOk hns5 hIdxLt) hhi5 hICnt.symm,
          getSlotD_set_ne (indOk hns4 ht4Lt) hhi4 ht4C.symm,
          getSlotD_set_ne (indOk hns3 ht3Lt) hhi3 ht3C,
          getSlotD_set_ne (indOk hns2 ht2Lt) hhi2 ht2C,
          getSlotD_set_ne (indOk hns1 ht1Lt) hhi1 ht1C,
          getSlotD_set_ne (indOk hnsC ht0Lt) hhiC ht0C, hCC]
      have h7Idx : getSlotD hi7 sIdx = i' := by
        dsimp only [hi7]; rw [getSlotD_set_ne (indOk hns6 hCntLt) hhi6 hICnt, h6Idx]
      have h7Cnt : getSlotD hi7 sCnt = cnt' := by
        dsimp only [hi7]; rw [getSlotD_set_same (indOk hns6 hCntLt) hhi6, h6Cnt]
      have h7Pres : ∀ s : Slot, s ≠ sIdx → s ≠ sCnt → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
          s ≠ t4 → getSlotD hi7 s = getSlotD hiC s := fun s hI hC h0 h1 h2 h3 h4 => by
        dsimp only [hi7, hi6, hi5, hi4, hi3, hi2, hi1]
        rw [getSlotD_set_ne (indOk hns6 hCntLt) hhi6 hC,
          getSlotD_set_ne (indOk hns5 hIdxLt) hhi5 hI,
          getSlotD_set_ne (indOk hns4 ht4Lt) hhi4 h4,
          getSlotD_set_ne (indOk hns3 ht3Lt) hhi3 h3,
          getSlotD_set_ne (indOk hns2 ht2Lt) hhi2 h2,
          getSlotD_set_ne (indOk hns1 ht1Lt) hhi1 h1,
          getSlotD_set_ne (indOk hnsC ht0Lt) hhiC h0]
      have h7Lim : getSlotD hi7 sLim = lim :=
        (h7Pres sLim hILim.symm hLimCnt ht0L ht1L ht2L ht3L ht4L.symm).trans hLC
      have h7Base : getSlotD hi7 sBase = base :=
        (h7Pres sBase hIBase.symm hBaseCnt ht0B ht1B ht2B ht3B ht4B.symm).trans hBC
      have hsteps1 := ((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
        st6).trans st7
      rw [h7Idx, h7Lim] at hsteps1
      have hUnf := indWatchCountHiFast_step sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
        okIdx okCnt i cnt hltC
      dsimp only at hUnf ⊢; rw [hUnf]
      by_cases hlt' : i' < lim
      · simp only [hlt', ↓reduceIte] at hsteps1
        have hdec : lim.toNat - i'.toNat ≤ m := by
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : i.toNat < lim.toNat := hltC
          have hlimB : lim.toNat * 4 ≤ mem.size := by omega
          have h1 : (i + 1).toNat = i.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have h2 : (i + 2).toNat = i.toNat + 2 := by
            rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp only [i']; split <;> omega
        obtain ⟨pcE, hiE, hpcE, hsteps2, hszE, hIE, hCE, hPE⟩ :=
          ih backPc.toUSize hi7 i' cnt' hsz7 (by rw [UInt32.toNat_toUSize]; exact hBackEq)
            h7Idx h7Cnt h7Lim h7Base hlt' hdec
        exact ⟨pcE, hiE, hpcE, hsteps1.trans hsteps2, hszE, hIE, hCE,
          fun s hI hC h0 h1 h2 h3 h4 => (hPE s hI hC h0 h1 h2 h3 h4).trans
            (h7Pres s hI hC h0 h1 h2 h3 h4)⟩
      · simp only [hlt', ↓reduceIte] at hsteps1
        have hszSet : (Frame.set hi sIdx i' okIdx hhi).size = hi.size := Frame.set_size ..
        have hEnd := indWatchCountHiFast_done sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
          okIdx okCnt i' cnt' hlt'
        dsimp only at hEnd; rw [hEnd]
        exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi7, hpc8, hsteps1, hsz7,
          by rw [h7Idx, getSlotD_set_ne _ (hszSet ▸ hhi) hICnt, getSlotD_set_same okIdx hhi],
          by rw [h7Cnt, getSlotD_set_same _ (hszSet ▸ hhi)], h7Pres⟩
  obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hIE, hCE, hPE⟩ :=
    hloop (lim.toNat - (Frame.get hi sIdx okIdx hhi).toNat) pc hi (Frame.get hi sIdx okIdx hhi)
      (Frame.get hi sCnt okCnt hhi) rfl hpc (getSlotD_eq okIdx hhi)
      (getSlotD_eq okCnt hhi) (getSlotD_eq okLim hhi) (getSlotD_eq okBase hhi)
      hrgP.1 (Nat.le_refl _)
  have ⟨hszOut, hOutPres⟩ := indWatchCountHiFast_props sIdx sCnt hICnt base maskBit maskCnt lim mem
    hsz hfit hi hhi okIdx okCnt (Frame.get hi sIdx okIdx hhi) (Frame.get hi sCnt okCnt hhi)
  refine ⟨rfl, pcE, hiE, hpcE, hsteps,
    sc_frameLiveAgree_of_getSlotD hExSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
      (hszOut.symm ▸ hns) (hszOut.symm ▸ hhi) fun s _ hlv => ?_⟩
  by_cases hI : s = sIdx; · subst hI; exact hIE
  by_cases hC : s = sCnt; · subst hC; exact hCE
  have h0 : s ≠ t0 := fun h => by subst h; rw [ht0D] at hlv; cases hlv
  have h1 : s ≠ t1 := fun h => by subst h; rw [ht1D] at hlv; cases hlv
  have h2 : s ≠ t2 := fun h => by subst h; rw [ht2D] at hlv; cases hlv
  have h3 : s ≠ t3 := fun h => by subst h; rw [ht3D] at hlv; cases hlv
  have h4 : s ≠ t4 := fun h => by
    subst h; rcases Bool.or_eq_true .. |>.mp ht4D with h4I | h4Dead
    · exact hI (beq_iff_eq.mp h4I)
    · rw [show (liveIn.getD (st + 8) #[]).getD s.toNat false = false by simpa using h4Dead] at hlv
      cases hlv
  exact (hPE s hI hC h0 h1 h2 h3 h4).trans (hOutPres s hI hC).symm

public theorem checkIndU32U32CountAt_watchCount_none {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc}
    (h : checkIndU32U32CountAt fn slice liveIn st = some d) : d.watchCount? = none := by
  unfold checkIndU32U32CountAt at h; dsimp only at h
  repeat (first | (split at h <;> try cases h) | (injection h with h; subst h; rfl) | rfl)


end LeanQbe.T.FastInterp
