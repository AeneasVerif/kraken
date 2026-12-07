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

import LeanQbe.T.OpsLemmas

/-!
# Soundness & Refinement Proofs for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLemmas`)

Re-exports `ScanKernelRefLemmas` (concrete `ByteArray` ↔ `Mem 64` refinement) and
`ScanKernelDecLemmas` (`checkScanU8DecAt_sound`, `scanU8Dec_concrete_equiv`), and proves
`checkScanU64AndNzAt_sound`, `checkScanU8WsAt_sound`, `scanU64_concrete_equiv`, and
`scanU8Ws_concrete_equiv` (`<= std3`, `0` sorry, `0` warnings).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 3. Bytecode Soundness for `scanU64AndNz` (`checkScanU64AndNzAt_sound`) -/

private structure ScanU64IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU64AndNzDesc) : Prop where
  sIdxNeVal : desc.sIdx ≠ desc.sVal
  sIdxLt : desc.sIdx.toNat < fn.numSlots.toNat
  sValLt : desc.sVal.toNat < fn.numSlots.toNat
  foundLiveSz : (liveIn.getD desc.foundOff #[]).size = fn.numSlots.toNat
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat
  iter : ∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    match AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
        0xffffffffffffffff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some w =>
      let v := w &&& AVM.frameGet s.frame desc.sMask
      if v != 0 then
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.foundOff ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx ∧
          AVM.frameGet s1.frame desc.sVal = v ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sVal.toNat →
            (liveIn.getD desc.foundOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0)
      else
        let i1 := stepScanIdx desc.idx32 (AVM.frameGet s.frame desc.sIdx)
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat +
            (if i1 < AVM.frameGet s.frame desc.sLim then desc.headerOff else desc.exitOff) ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sIdx = i1 ∧
          AVM.frameGet s1.frame desc.sVal = 0 ∧
          AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
          AVM.frameGet s1.frame desc.sBase = AVM.frameGet s.frame desc.sBase ∧
          AVM.frameGet s1.frame desc.sMask = AVM.frameGet s.frame desc.sMask ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sIdx.toNat → u ≠ desc.sVal.toNat →
            ((liveIn.getD desc.foundOff #[]).getD u false = true ∨
             (liveIn.getD desc.exitOff #[]).getD u false = true) →
            s1.frame.getD u 0 = s.frame.getD u 0)

private theorem sc_u64_mul8_eq_shl3 (x : UInt64) : x * (8 : UInt64) = x <<< (3 : UInt64) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftLeft_eq]
  rfl

private theorem scale_instr_eq {ins0 : Instr} {t0 sIdx0 : Slot}
    (hsc : (match ins0 with
      | .shlI t0 sIdx0 3 0xffffffffffffffff => some (t0, sIdx0)
      | .mulI t0 sIdx0 8 0xffffffffffffffff => some (t0, sIdx0)
      | _ => none) = some (t0, sIdx0)) :
    ins0 = .shlI t0 sIdx0 3 0xffffffffffffffff ∨ ins0 = .mulI t0 sIdx0 8 0xffffffffffffffff := by
  split at hsc <;> simp_all

private theorem br_instr_eq {ins4 : Instr} {c4 : Slot} {foundPc : UInt32}
    (hbr : (match ins4 with
      | .jnz c foundPc => some (c, foundPc)
      | .jneI c 0 foundPc => some (c, foundPc)
      | _ => none) = some (c4, foundPc)) :
    ins4 = .jnz c4 foundPc ∨ ins4 = .jneI c4 0 foundPc := by
  split at hbr <;> simp_all

private theorem checkScanU64AndNzAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc) :
    ScanU64IterContract P fn liveIn desc := by
  unfold checkScanU64AndNzAt at hchk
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
    rename_i ins0 t1 a1 b1 t2 t1' t3 a3 b3 ins4 sIdx5d sIdx5s maskIdx sIdx6 sLim backPc
      h0 h1 h2 h3 h4 h5 h6
    split at hchk <;> try cases hchk
    rename_i t0 sIdx0 c4 foundPc idx32 hsc hbr hidx32
    split at hchk <;> try cases hchk
    rename_i sBase sMask hmBase hmMask
    split at hchk
    · rename_i heLe
      split at hchk
      · rename_i hcond
        simp only [Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn,
          Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
        rcases hPcs with ⟨⟨⟨hFndLt, hBackPc⟩, hFndSz⟩, hExitSz⟩
        rcases hRegs with ⟨⟨⟨⟨heq5d, heq5s⟩, heq6⟩, heqt1'⟩, heqc4⟩
        subst sIdx5d; subst sIdx5s; subst sIdx6; subst t1'; subst c4
        rcases hBds with ⟨⟨⟨hIdxLt, ht3Lt⟩, hLimLt, hBaseLt, hMaskLt⟩, ht0Lt, ht1Lt, ht2Lt⟩
        rcases hDisj with ⟨⟨⟨⟨hILim, hIBase, hIMask⟩, ht3I⟩, ht3Lim, ht3Base, ht3Mask⟩,
          ⟨ht0I, ht0Lim, ht0Base, ht0Mask⟩,
          ⟨ht1I, ht1Lim, ht1Base, ht1Mask⟩,
          ⟨ht2I, ht2Lim, ht2Base, ht2Mask⟩⟩
        rcases hDead with ⟨ht0D, ht1D, ht2D⟩
        refine ⟨ht3I.symm, hIdxLt, ht3Lt, hFndSz, hExitSz, fun s hpc hlen => ?_⟩
        let offV := AVM.frameGet s.frame sIdx0 <<< 3
        let f1 := AVM.frameSet s.frame t0 offV
        let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
        have hs0 : AVM.step P s = .next s1 := by
          unfold AVM.step; rw [hpc, hcode st (by omega), h0]
          rcases scale_instr_eq hsc with rfl | rfl
          · dsimp only [Instr.sem, AVM.dstep]
            simp [u64_and_allOnes_eq, offV, f1, s1, hpc, Nat.add_assoc]
          · dsimp only [Instr.sem, AVM.dstep]
            simp [u64_and_allOnes_eq, sc_u64_mul8_eq_shl3, offV, f1, s1, hpc, Nat.add_assoc]
        let addrV := scanU64Addr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx0)
        let f2 := AVM.frameSet f1 t1 addrV
        let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
        have haddVal :
            (AVM.frameGet f1 a1 + AVM.frameGet f1 b1) &&& 0xffffffffffffffff = addrV := by
          rcases matchCommArg?_spec hmBase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [frameGet_frameSet_self _ (by rw [hlen]; exact ht0Lt),
              frameGet_set_ne _ ht0Base, u64_and_allOnes_eq, UInt64.add_comm]; rfl
          · rw [frameGet_frameSet_self _ (by rw [hlen]; exact ht0Lt),
              frameGet_set_ne _ ht0Base, u64_and_allOnes_eq]; rfl
        have hs1 : AVM.step P s1 = .next s2 := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]
          rw [haddVal, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
        have hf2Addr : AVM.frameGet f2 t1 = addrV :=
          frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht1Lt])
        cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
        | none =>
          refine ⟨2, fun r => ?_⟩
          rw [show 2 + 1 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
          dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs1]
          rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
          have htrap : AVM.step P s2 = .trap := by
            unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
            dsimp only [Instr.sem, AVM.dstep]; rw [hf2Addr, hld]
          rw [htrap]
        | some w =>
          let f3 := AVM.frameSet f2 t2 w
          let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
          have hs2 : AVM.step P s2 = .next s3 := by
            unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
            dsimp only [Instr.sem, AVM.dstep]
            rw [hf2Addr, hld,
              show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
          let v := w &&& AVM.frameGet s.frame sMask
          let f4 := AVM.frameSet f3 t3 v
          let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f4 }
          have hf3Mask : AVM.frameGet f3 sMask = AVM.frameGet s.frame sMask := by
            rw [frameGet_set_ne _ ht2Mask, frameGet_set_ne _ ht1Mask, frameGet_set_ne _ ht0Mask]
          have handVal : (AVM.frameGet f3 a3 &&& AVM.frameGet f3 b3) = v := by
            rcases matchCommArg?_spec hmMask with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt]), hf3Mask]
            · rw [frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt]), hf3Mask,
                UInt64.and_comm]
          have hs3 : AVM.step P s3 = .next s4 := by
            unfold AVM.step; dsimp only [s3]; rw [hcode (st + 3) (by omega), h3]
            dsimp only [Instr.sem, AVM.dstep]
            rw [handVal, show fn.entry.toNat + (st + 3) + 1 = fn.entry.toNat + (st + 4) by omega]
          have hf4v : AVM.frameGet f4 t3 = v :=
            frameGet_frameSet_self _ (by simp [f3, f2, f1, AVM.frameSet, hlen, ht3Lt])
          have hf4Idx : AVM.frameGet f4 sIdx0 = AVM.frameGet s.frame sIdx0 := by
            rw [frameGet_set_ne _ ht3I.symm, frameGet_set_ne _ ht2I.symm,
              frameGet_set_ne _ ht1I.symm, frameGet_set_ne _ ht0I.symm]
          have hpres4 : ∀ u, u ≠ t0.toNat → u ≠ t1.toNat → u ≠ t2.toNat → u ≠ t3.toNat →
              f4.getD u 0 = s.frame.getD u 0 := fun u hu0 hu1 hu2 hu3 => by
            simp only [f4, f3, f2, f1]
            rw [frameSet_getD_ne _ _ _ hu3, frameSet_getD_ne _ _ _ hu2,
              frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ hu0]
          have hrun4 : ∀ r, AVM.run P (4 + r) s = AVM.run P r s4 := fun r => by
            rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega,
              Nat.add_comm 1 (1 + (1 + (1 + r)))]
            dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
            dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
            dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs3]
          dsimp only
          by_cases hnz : (w &&& AVM.frameGet s.frame sMask != 0) = true
          · simp only [hnz, ↓reduceIte]
            let sFnd : AVM.State :=
              { s with pc := fn.entry.toNat + (foundPc.toNat - fn.entry.toNat), frame := f4 }
            have hs4 : AVM.step P s4 = .next sFnd := by
              unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
              rcases br_instr_eq hbr with rfl | rfl
              · dsimp only [Instr.sem, AVM.dstep]; rw [hf4v]
                simp [v, hnz, sFnd, Nat.add_sub_of_le heLe]
              · dsimp only [Instr.sem, AVM.dstep]; rw [hf4v]
                simp [v, hnz, sFnd, Nat.add_sub_of_le heLe]
            refine ⟨5, sFnd, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [sFnd, f4, f3, f2, f1, AVM.frameSet, hlen], hf4Idx, hf4v, ?_⟩
            · rw [show 5 + r = 4 + (1 + r) by omega, hrun4, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hs4]
            · intro u _ hu3 huLive
              have neOfT : ∀ t : Slot,
                  (t = t3 ∨
                    (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false ∧
                    (liveIn.getD (st + 7) #[]).getD t.toNat false = false) → u ≠ t.toNat := by
                intro t ht heq
                rcases ht with rfl | ⟨hd, _⟩
                · exact hu3 heq
                · rw [heq, hd] at huLive; cases huLive
              exact hpres4 u (neOfT t0 ht0D) (neOfT t1 ht1D) (neOfT t2 ht2D) hu3
          · have hnzF : (w &&& AVM.frameGet s.frame sMask != 0) = false := Bool.eq_false_iff.mpr hnz
            have hv0 : v = 0 := by simpa [v, bne_eq_false_iff_eq] using hnzF
            simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
            let s5 : AVM.State := { s with pc := fn.entry.toNat + (st + 5), frame := f4 }
            have hs4 : AVM.step P s4 = .next s5 := by
              unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
              rcases br_instr_eq hbr with rfl | rfl
              · dsimp only [Instr.sem, AVM.dstep]; rw [hf4v, hv0]
                simp [s5, show fn.entry.toNat + (st + 4) + 1 = fn.entry.toNat + (st + 5) by omega]
              · dsimp only [Instr.sem, AVM.dstep]; rw [hf4v, hv0]
                simp [s5, show fn.entry.toNat + (st + 4) + 1 = fn.entry.toNat + (st + 5) by omega]
            let i1 := stepScanIdx idx32 (AVM.frameGet s.frame sIdx0)
            have hmaskEq : (AVM.frameGet s.frame sIdx0 + 1) &&& maskIdx = i1 := by
              unfold i1 stepScanIdx
              by_cases hm32 : maskIdx == 0xffffffff
              · simp only [hm32, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
                simp only [beq_iff_eq] at hm32; subst hm32; simp
              · simp only [hm32, Bool.false_eq_true, ↓reduceIte] at hidx32
                by_cases hm64 : maskIdx == 0xffffffffffffffff
                · simp only [hm64, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
                  simp only [beq_iff_eq] at hm64; subst hm64; simp [u64_and_allOnes_eq]
                · simp [hm64] at hidx32
            let f5 := AVM.frameSet f4 sIdx0 i1
            let s6 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f5 }
            have hs5 : AVM.step P s5 = .next s6 := by
              unfold AVM.step; dsimp only [s5]; rw [hcode (st + 5) (by omega), h5]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf4Idx, hmaskEq]
              simp [f5, s6, show fn.entry.toNat + (st + 5) + 1 = fn.entry.toNat + (st + 6) by omega]
            have hf5Idx : AVM.frameGet f5 sIdx0 = i1 :=
              frameGet_frameSet_self _ (by simp [f4, f3, f2, f1, AVM.frameSet, hlen, hIdxLt])
            have hf5Lim : AVM.frameGet f5 sLim = AVM.frameGet s.frame sLim := by
              rw [frameGet_set_ne _ hILim]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Lim)
                (slot_toNat_ne_of_ne ht1Lim) (slot_toNat_ne_of_ne ht2Lim)
                (slot_toNat_ne_of_ne ht3Lim)
            let s7 : AVM.State :=
              { s with
                pc := fn.entry.toNat + (if i1 < AVM.frameGet s.frame sLim then st else st + 7)
                frame := f5 }
            have hs6 : AVM.step P s6 = .next s7 := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf5Idx, hf5Lim]
              by_cases hlt : i1 < AVM.frameGet s.frame sLim
              · simp [hlt, hBackPc, s7]
              · simp [hlt, s7,
                  show fn.entry.toNat + (st + 6) + 1 = fn.entry.toNat + (st + 7) by omega]
            refine ⟨7, s7, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [s7, f5, f4, f3, f2, f1, AVM.frameSet, hlen], hf5Idx, ?_, hf5Lim, ?_, ?_, ?_⟩
            · rw [show 7 + r = 4 + (1 + (1 + (1 + r))) by omega, hrun4,
                Nat.add_comm 1 (1 + (1 + r))]
              dsimp only [AVM.run]; rw [hs4, Nat.add_comm 1 (1 + r)]
              dsimp only [AVM.run]; rw [hs5, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs6]
            · rw [frameGet_set_ne _ ht3I, hf4v, hv0]
            · rw [frameGet_set_ne _ hIBase]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Base)
                (slot_toNat_ne_of_ne ht1Base) (slot_toNat_ne_of_ne ht2Base)
                (slot_toNat_ne_of_ne ht3Base)
            · rw [frameGet_set_ne _ hIMask]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Mask)
                (slot_toNat_ne_of_ne ht1Mask) (slot_toNat_ne_of_ne ht2Mask)
                (slot_toNat_ne_of_ne ht3Mask)
            · intro u _ huI huV huLive
              have neOfT : ∀ t : Slot,
                  (t = t3 ∨
                    (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false ∧
                    (liveIn.getD (st + 7) #[]).getD t.toNat false = false) → u ≠ t.toNat := by
                intro t ht heq
                rcases ht with rfl | ⟨hd1, hd2⟩
                · exact huV heq
                · rcases huLive with hl1 | hl2
                  · rw [heq, hd1] at hl1; cases hl1
                  · rw [heq, hd2] at hl2; cases hl2
              rw [frameSet_getD_ne _ _ _ huI]
              exact hpres4 u (neOfT t0 ht0D) (neOfT t1 ht1D) (neOfT t2 ht2D) huV
      · cases hchk
    · cases hchk

private theorem scanU64_tail_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU64AndNzDesc} (hc : ScanU64IterContract P fn liveIn desc)
    (hlim32 : desc.idx32 = true → ∀ s : AVM.State,
      AVM.frameGet s.frame desc.sLim ≤ 0xffffffff → True) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      (desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff) →
      AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim →
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat = n →
      match scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
          (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem n
          (AVM.frameGet s.frame desc.sIdx) with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (found, iFinal, vFinal) =>
        let exitOff := if found then desc.foundOff else desc.exitOff
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx iFinal) desc.sVal vFinal) s'.frame := by
  let _ := hlim32
  intro n
  induction n with
  | zero =>
    intro s _ _ _ hlt hdiff
    have : (AVM.frameGet s.frame desc.sIdx).toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt
    omega
  | succ m ih =>
    intro s hpc hlen hlimB hlt hdiff
    have h1 := hc.iter s hpc hlen
    unfold scanU64LoopMem64
    simp only [hlt, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
        0xffffffffffffffff with
    | none => simp only [hld] at h1 ⊢; exact h1
    | some w =>
      simp only [hld] at h1 ⊢
      by_cases hnz : (w &&& AVM.frameGet s.frame desc.sMask != 0) = true
      · simp only [hnz, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, hIdx1, hVal1, hLive1⟩ := h1
        refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.foundLiveSz, fun u huLt huLive => ?_⟩
        by_cases huV : u = desc.sVal.toNat
        · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
        · by_cases huI : u = desc.sIdx.toNat
          · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
              frameGet_set_ne _ hc.sIdxNeVal,
              frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
          · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
            exact (hLive1 u huLt huV huLive).symm
      · have hnzF : (w &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
          Bool.eq_false_iff.mpr hnz
        simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
        obtain ⟨hstepEq, hinc⟩ := stepScanIdx_eq_add1 (scanIdxNoWrap_of_lt hlimB hlt)
        rw [hstepEq] at hpc1 hIdx1 ⊢
        cases m with
        | zero =>
          have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) := by
            intro h; have : (AVM.frameGet s.frame desc.sIdx + 1).toNat <
              (AVM.frameGet s.frame desc.sLim).toNat := h; omega
          simp only [hnot, ↓reduceIte] at hpc1
          simp only [scanU64LoopMem64, Bool.false_eq_true, ↓reduceIte]
          refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
            by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun u huLt huLive => ?_⟩
          by_cases huV : u = desc.sVal.toNat
          · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
          · by_cases huI : u = desc.sIdx.toNat
            · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
                frameGet_set_ne _ hc.sIdxNeVal,
                frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
            · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
              exact (hLive1 u huLt huI huV (Or.inr huLive)).symm
        | succ m' =>
          have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim := by
            show (AVM.frameGet s.frame desc.sIdx + 1).toNat <
              (AVM.frameGet s.frame desc.sLim).toNat; omega
          simp only [hlt1, ↓reduceIte] at hpc1
          have hih := ih s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
            (by rw [hIdx1, hLim1]; exact hlt1) (by rw [hLim1, hIdx1, hinc]; omega)
          rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at hih
          cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
              (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem (m' + 1)
              (AVM.frameGet s.frame desc.sIdx + 1) with
          | none =>
            simp only [hloop] at hih ⊢
            obtain ⟨k2, hk2⟩ := hih
            refine ⟨k1 + k2, fun r => ?_⟩
            rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
          | some p2 =>
            obtain ⟨found, iFinal, vFinal⟩ := p2
            simp only [hloop] at hih ⊢
            obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
            refine ⟨k1 + k2, s', by omega, fun r => ?_, hpc2, hmem2,
              hstk2.trans hstk1, hrc2.trans hrc1,
              by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
            · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
            · have h2u := hag2.2.2.2 u huLt huLive
              by_cases huV : u = desc.sVal.toNat
              · rw [← h2u, list_getD_eq_frameGet _ desc.sVal huV,
                  list_getD_eq_frameGet _ desc.sVal huV,
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]),
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])]
              · by_cases huI : u = desc.sIdx.toNat
                · rw [← h2u, list_getD_eq_frameGet _ desc.sIdx huI,
                    list_getD_eq_frameGet _ desc.sIdx huI,
                    frameGet_set_ne _ hc.sIdxNeVal, frameGet_set_ne _ hc.sIdxNeVal,
                    frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                    frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt)]
                · rw [← h2u, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI,
                    frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
                  have hOr : (liveIn.getD desc.foundOff #[]).getD u false = true ∨
                      (liveIn.getD desc.exitOff #[]).getD u false = true := by
                    cases found
                    · exact Or.inr huLive
                    · exact Or.inl huLive
                  exact (hLive1 u huLt huI huV hOr).symm

/-- End-to-end bytecode soundness for `scanU64AndNz` (`checkScanU64AndNzAt_sound`, `<= std3`). -/
public theorem checkScanU64AndNzAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hnw : scanIdxNoWrap desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim)) :
    (execScanU64AVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU64AVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  have hc := checkScanU64AndNzAt_contract hcode hchk
  have hlimB : desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff := by
    intro h32; unfold scanIdxNoWrap at hnw; simp only [h32, ↓reduceIte] at hnw; exact hnw.2
  have h1 := hc.iter s hpc hlen
  unfold execScanU64AVM
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none =>
    simp only [hld] at h1 ⊢
    exact ⟨fun _ => h1, fun _ h => by cases h⟩
  | some w0 =>
    simp only [hld] at h1 ⊢
    by_cases hnz : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = true
    · simp only [hnz, ↓reduceIte, Option.some.injEq] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, _, hVal1, hLive1⟩ := h1
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      subst hsEq
      refine ⟨k1, s1, desc.foundOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
        by simp [AVM.frameSet, hlen], hlen1, hc.foundLiveSz, fun u huLt huLive => ?_⟩
      by_cases huV : u = desc.sVal.toNat
      · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
          frameGet_frameSet_self _ (by rw [hlen]; exact hc.sValLt), hVal1]
      · rw [frameSet_getD_ne _ _ _ huV]; exact (hLive1 u huLt huV huLive).symm
    · have hnzF : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
        Bool.eq_false_iff.mpr hnz
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
        hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
      obtain ⟨hstepEq, _⟩ := stepScanIdx_eq_add1 hnw
      rw [hstepEq] at hpc1 hIdx1 ⊢
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte] at hpc1 ⊢
        have htail := scanU64_tail_equiv hc (fun _ _ _ => trivial)
          ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
          s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
          (by rw [hIdx1, hLim1]; exact hlt1) rfl
        rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at htail
        cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
            (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) with
        | none =>
          simp only [hloop] at htail ⊢
          refine ⟨fun _ => ?_, fun _ h => by cases h⟩
          obtain ⟨k2, hk2⟩ := htail
          refine ⟨k1 + k2, fun r => ?_⟩
          rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
        | some p2 =>
          obtain ⟨found, iFinal, vFinal⟩ := p2
          simp only [hloop, Option.some.injEq] at htail ⊢
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
          subst hsEq
          obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := htail
          refine ⟨k1 + k2, s', if found then desc.foundOff else desc.exitOff,
            by omega, fun r => ?_, rfl, hpc2, hmem2,
            hstk2.trans hstk1, hrc2.trans hrc1,
            by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
          · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
          · have h2u := hag2.2.2.2 u huLt huLive
            by_cases huV : u = desc.sVal.toNat
            · rw [← h2u, list_getD_eq_frameGet _ desc.sVal huV,
                list_getD_eq_frameGet _ desc.sVal huV,
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]),
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])]
            · by_cases huI : u = desc.sIdx.toNat
              · rw [← h2u, list_getD_eq_frameGet _ desc.sIdx huI,
                  list_getD_eq_frameGet _ desc.sIdx huI,
                  frameGet_set_ne _ hc.sIdxNeVal, frameGet_set_ne _ hc.sIdxNeVal,
                  frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                  frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt)]
              · rw [← h2u, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI,
                  frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
                have hOr : (liveIn.getD desc.foundOff #[]).getD u false = true ∨
                    (liveIn.getD desc.exitOff #[]).getD u false = true := by
                  cases found
                  · exact Or.inr huLive
                  · exact Or.inl huLive
                exact (hLive1 u huLt huI huV hOr).symm
      · simp only [hlt1, ↓reduceIte, Option.some.injEq] at hpc1 ⊢
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq
        refine ⟨k1, s1, desc.exitOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun u huLt huLive => ?_⟩
        by_cases huV : u = desc.sVal.toNat
        · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
        · by_cases huI : u = desc.sIdx.toNat
          · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
              frameGet_set_ne _ hc.sIdxNeVal,
              frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
          · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
            exact (hLive1 u huLt huI huV (Or.inr huLive)).symm

/-! ## 4. Bytecode Soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`) -/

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

/-- End-to-end bytecode soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`, `<= std3`). -/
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


/-! ## 6. End-to-End Concrete `ByteArray` Equivalence Theorems -/

public theorem scanU64_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execScanU64AVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU64Bounds desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) mem = true) :
    ∃ k s' exitOff, 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU64Frame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hnw : scanIdxNoWrap desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkScanU64Bounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hbds
      exact (scanIdxNoWrapB_iff ..).mp hbds.1.1
    · simp [checkScanU64Bounds, hsz] at hbds
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  have hIdxLt : desc.sIdx.toNat < s.frame.length := by
    rw [hlen]; exact (checkScanU64AndNzAt_contract hcode hchk).sIdxLt
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU64AndNzAt_sound hwf hfn hslice hchk hpc hlen hnw).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU64Frame_refines_AVM href hIdxLt hexec hbds
  have hoffEq : nextOff = exitOff := by omega
  subst hoffEq
  obtain ⟨_, _, _, _, _, hmemE, hstkE, hrcE, _⟩ := scanU64AndNz_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, hmem'.trans hmemE,
    hstk'.trans hstkE, hrc'.trans hrcE, hag⟩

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
    unfold execScanU32OrEqHi at hexec; dsimp only at hexec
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
        simpa [checkScanU32OrEqBounds, hsz, getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi,
          getSlotD_eq hOkBase hhi, Bool.and_eq_true, and_assoc] using hBdsChk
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
            conv => lhs; unfold scanU32OrEqCore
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
                conv => lhs; unfold scanU32OrEqCore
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
  unfold execScanU32ShlEqHi at hexec; dsimp only at hexec
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, ↓reduceDIte] at hexec
  cases hrun : scanU32ShlEq idx32 false sh maskSh (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi)
      (Frame.get hi sTarget hOkTgt hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iFinal⟩ := res
    rw [hrun] at hexec; simp only [Option.some.injEq, Prod.mk.injEq] at hexec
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
        simpa [checkScanU32ShlEqBounds, hsz, hltD, Bool.and_eq_true] using hBdsChk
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
            conv => lhs; unfold scanU32ShlEqCore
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
            conv => lhs; unfold scanU32ShlEqCore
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
                  headerOff := st, foundOff := foundOff, exitOff := exitOff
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
  rename_i t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc hs0 hs1 hs2 hs3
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
  have h1Iter : ∀ (pcC : USize) (hiC : ByteArray)
      (hszC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
      (hnw : scanIdxNoWrap idx32 (getSlotD hiC sIdx) (getSlotD hiC sLim))
      (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 < mem.size),
      let iC := getSlotD hiC sIdx
      let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
      ((vC == getSlotD hiC sTarget) = true →
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + (foundPc.toNat - fn.entry.toNat) ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = iC ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s)) ∧
      ((vC == getSlotD hiC sTarget) = false →
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + (if iC + 1 < getSlotD hiC sLim then st else st +
          4) ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = iC + 1 ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
          getSlotD hiN sBase = getSlotD hiC sBase ∧ getSlotD hiN sTarget = getSlotD hiC sTarget ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s)) := by
    intro pcC hiC hszC hpcC hnw hfitC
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
        getSlotD_set_ne ok0 hhiC ht0I, fun s _ h0 => getSlotD_set_ne ok0 hhiC h0⟩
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
  have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
  have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
  have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
  have hOkTgt : sTarget.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hTgtLt
  unfold execScanU32ShlEqHi at hexec; dsimp only at hexec
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, ↓reduceDIte] at hexec
  cases hrun : scanU32ShlEq idx32 true 0 0xffffffff (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi)
      (Frame.get hi sTarget hOkTgt hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iFinal⟩ := res
    rw [hrun] at hexec; simp only [Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    unfold scanU32ShlEq at hrun
    split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    simp only [↓reduceDIte] at hrun
    have hBdsParts : scanIdxNoWrapB idx32 (getSlotD hi sIdx) (getSlotD hi sLim) = true ∧
        scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)) =
          true ∧
        scanRange4OkU64 mem.size.toUInt64 (getSlotD hi sIdx + 1) (getSlotD hi sLim)
          (getSlotD hi sBase) = true := by
      simpa [checkScanU32ShlEqBounds, hsz, getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi,
        getSlotD_eq hOkBase hhi, Bool.and_eq_true, and_assoc] using hBdsChk
    have hnw0 := (scanIdxNoWrapB_iff ..).mp hBdsParts.1
    have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := by
      intro h32; unfold scanIdxNoWrap at hnw0; simp only [h32, ↓reduceIte] at hnw0; exact hnw0.2
    have hfinish : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        pcEnd.toNat = fn.entry.toNat + (if found then foundPc.toNat - fn.entry.toNat else st + 4) →
        LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
        getSlotD hiEnd sIdx = iFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if found then foundPc.toNat - fn.entry.toNat else st +
            4) ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots
            (liveIn.getD (if found then foundPc.toNat - fn.entry.toNat else st + 4) #[])
            hiEnd (Frame.set hi sIdx iFinal hOkIdx hhi) := by
      intro pcEnd hiEnd hpcE hstE hszE hIE hPE
      have hszOut : (Frame.set hi sIdx iFinal hOkIdx hhi).size = hi.size := Frame.set_size ..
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
        exact hPE s hI h0
    have hfit0 : (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize.toNat + 3 <
        mem.size := scanAddr4OkU64_lt hsz hBdsParts.2.1
    have h0Iter := h1Iter pc hi rfl hpc hnw0 hfit0
    have hfit0' : (scanU32Addr (Frame.get hi sBase hOkBase hhi)
        (Frame.get hi sIdx hOkIdx hhi)).toUSize.toNat + 3 < mem.size := by
      rw [← getSlotD_eq hOkBase hhi, ← getSlotD_eq hOkIdx hhi]; exact hfit0
    have hld0Eq : ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize hfit0 hsz =
        ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz :=
      ld4_off_congr (by rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkIdx hhi]) hfit0 hfit0'
    rw [sc_shl0_u32_ld4] at hrun
    by_cases hhit0 : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
        hfit0 hsz == getSlotD hi sTarget) = true
    · have hhit0' : (ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz == Frame.get hi sTarget hOkTgt hhi) =
          true := by simpa [hld0Eq, getSlotD_eq hOkTgt hhi] using hhit0
      simp only [hhit0', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨pcN, hiN, hpcN, hst0, hszN, hIN, hPN⟩ := h0Iter.1 hhit0
      exact hfinish pcN hiN hpcN hst0 hszN (by rw [hIN, getSlotD_eq hOkIdx hhi]) hPN
    · have hhit0F : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
          hfit0 hsz == getSlotD hi sTarget) = false := Bool.eq_false_iff.mpr hhit0
      have hhit0F' : (ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz == Frame.get hi sTarget hOkTgt hhi) =
          false := by simpa [hld0Eq, getSlotD_eq hOkTgt hhi] using hhit0F
      simp only [hhit0F', Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨pc1, hi1, hpc1, hst0, hsz1, hI1, hL1, hB1, hT1, hP1⟩ := h0Iter.2 hhit0F
      by_cases hlt1 : Frame.get hi sIdx hOkIdx hhi + 1 < Frame.get hi sLim hOkLim hhi
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at hrun
        have hlt1' : getSlotD hi sIdx + 1 < getSlotD hi sLim := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        have hfitT : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size :=
          scanRange4OkU64_fit hsz hlt1' hBdsParts.2.2
        have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
            hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
            getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
            getSlotD hiC sTarget = getSlotD hi sTarget → getSlotD hiC sIdx < getSlotD hi sLim →
            (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat = n →
            let res := scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
              (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx)
            ∃ pcEnd hiEnd,
              pcEnd.toNat = fn.entry.toNat +
                (if res.1 then foundPc.toNat - fn.entry.toNat else st + 4) ∧
              LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
              getSlotD hiEnd sIdx = res.2 ∧
              (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiEnd s = getSlotD hiC s) := by
          intro n; induction n with
          | zero => intro _ _ _ _ _ _ _ hltC hdiff; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
          | succ m ih =>
            intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC hdiff
            have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
            have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
                mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfitT hsz hltC
            have hcIt := h1Iter pcC hiC hszC hpcC hnwC hfitC
            have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                hfitC hsz = ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
            have hUnf : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx) =
                if ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                    (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget
                then (true, getSlotD hiC sIdx)
                else scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                  (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx + 1) := by
              conv => lhs; unfold scanU32ShlEqCore
              simp only [hltC, ↓reduceDIte, sc_shl0_u32_ld4]
            dsimp only; rw [hUnf]
            by_cases hh : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget) = true
            · have hhC : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz == getSlotD hiC sTarget) = true := by simpa [hldEq, hTgtC] using hh
              simp only [hh, ↓reduceIte]; exact hcIt.1 hhC
            · have hhF : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                  (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget) = false :=
                Bool.eq_false_iff.mpr hh
              have hhCF : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz == getSlotD hiC sTarget) = false := by simpa [hldEq, hTgtC] using hhF
              simp only [hhF, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hBN, hTN, hPN⟩ := hcIt.2 hhCF
              have hinc := (stepScanIdx_eq_add1 hnwC).2
              have hltNat := UInt64.lt_iff_toNat_lt.mp hltC
              cases m with
              | zero =>
                have heqL : getSlotD hiC sIdx + 1 = getSlotD hi sLim :=
                  UInt64.toNat_inj.mp (by rw [hinc]; omega)
                have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
                  rw [hLimC, heqL]; exact UInt64.lt_irrefl _
                simp only [hnlt, ↓reduceIte] at hpcN
                have hDone : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                    (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx + 1) =
                    (false, getSlotD hiC sIdx + 1) := by
                  conv => lhs; unfold scanU32ShlEqCore
                  simp only [show ¬ (getSlotD hiC sIdx + 1 < getSlotD hi sLim) from by
                    rw [heqL]; exact UInt64.lt_irrefl _, ↓reduceDIte]
                rw [hDone]; exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hPN⟩
              | succ m' =>
                have hltN : getSlotD hiC sIdx + 1 < getSlotD hi sLim :=
                  UInt64.lt_iff_toNat_lt.mpr (by omega)
                have hltNC : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hltN
                simp only [hltNC, ↓reduceIte] at hpcN
                have hih := ih pcN hiN hszN hpcN (hLN.trans hLimC) (hBN.trans hBaseC)
                  (hTN.trans hTgtC) (hIN.symm ▸ hltN) (by rw [hIN, hinc]; omega)
                rw [hIN] at hih
                obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := hih
                exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE,
                  fun s hI h0 => (hPE s hI h0).trans (hPN s hI h0)⟩
        have hmain := hCore _ pc1 hi1 hsz1 hpc1 hL1 hB1 hT1 (hI1.symm ▸ hlt1') rfl
        have hresEq : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
            (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hi1 sIdx) = (found, iFinal) := by
          rw [hI1]
          simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
            getSlotD_eq hOkIdx hhi]
          exact hrun
        rw [hresEq] at hmain
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := hmain
        exact hfinish pcE hiE hpcE (hst0.trans hst2) hszE hIE
          (fun s hI h0 => (hPE s hI h0).trans (hP1 s hI h0))
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        have hlt1' : ¬ (getSlotD hi sIdx + 1 < getSlotD hi sLim) := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        exact hfinish pc1 hi1 hpc1 hst0 hsz1 (by rw [hI1, getSlotD_eq hOkIdx hhi]) hP1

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
    · rename_i d1 hf1; simp only [Option.some.injEq] at hchk; subst hchk
      exact checkScanU32ShlEqForm1_sound hwf hcode hsz hhi hns hbank hpc hf1 hexec
    · exact checkScanU32ShlEqForm2_sound hwf hcode hsz hhi hns hbank hpc hchk hexec

end LeanQbe.T.FastInterp
